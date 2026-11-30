import BadMiddleChain
import CalibratedEndpoint
import FixedLayerConnectivity
import PivotNeighbors
import FixedPivotSeparator

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {m p M K : ℕ} {V W : PairVerifier m} {I : Type*} [Fintype I]

private theorem fixed_middle_gap_constant
    (positive : 0 < m) (shape : 6*m+p+1 = 2*M)
    (F : I → PivotInput m p → Bool) (R : I → PivotInput m p → ℕ)
    (mass : I → ℝ)
    (saturated : ∀ T : BadMiddleTrack m p, (T.pairs (V:=V) (W:=W) positive shape).Saturation F R K mass)
    {sample : I} (live : 0 < mass sample) (i : Fin m) (b : Bool)
    {a c : Fin (M-1)} (adjacent : c.val = a.val+1)
    {k : ℕ} (lowLevel : rightLevel m a.val = k) (highLevel : leftLevel m c.val = k+1)
    (middle : 2*m < k ∧ k+1 < 4*m) (capacity : hammingWeight (fixedPairLower (p:=p) i b) ≤ k)
    {X Y : PivotInput m p} (fixedX : FixedDataPair i b X) (fixedY : FixedDataPair i b Y)
    (weightX : hammingWeight X = k ∨ hammingWeight X = k+1)
    (weightY : hammingWeight Y = k ∨ hammingWeight Y = k+1) : R sample X = R sample Y := by
  refine fixed_cube_adjacent_layers_constant (R sample)
    (A:=fixedPairLower i b) (B:=fixedPairUpper i b) capacity ?_
    ((fixedDataPair_iff_interval i b X).mp fixedX) weightX
    ((fixedDataPair_iff_interval i b Y).mp fixedY) weightY
  intro A B lower order upper atA atB
  have fixedA := (fixedDataPair_iff_interval i b A).mpr ⟨lower,order.trans upper⟩
  have fixedB := (fixedDataPair_iff_interval i b B).mpr ⟨lower.trans order,upper⟩
  obtain ⟨T,leftWord,rightWord⟩ := exists_bad_middle_track_through i b fixedA fixedB order
    (by omega) (by omega) (by omega)
  have atX : T.word k = A := by simpa only [atA] using leftWord
  have atY : T.word (k+1) = B := by simpa only [atB] using rightWord
  simpa only [BadMiddleTrack.pairs_right,BadMiddleTrack.pairs_left,lowLevel,highLevel,atX,atY]
    using ((saturated T).sample live).between_adjacent (i:=a) (j:=c) adjacent


/-- Two fixed words on a common track identify a class of total mass
(K/M). Every live member of this class gives an exact pivot separator. -/
theorem checkpoint_capacity_sample_from_track (K : ℕ) (large : 3 ≤ m) (shape : 6*m+p+1 = 2*M)
    (T : BadMiddleTrack m p) (i₀ i₁ : Fin m)
    (zero : ∀ w, w ≤ 6*m+p-2 → FixedDataPair i₀ false (T.word w))
    (one : ∀ w, 2 ≤ w → FixedDataPair i₁ true (T.word w))
    (F : I → PivotInput m p → Bool) (R : I → PivotInput m p → ℕ)
    (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (bounded : ∀ j X, R j X ≤ K)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (ε : ℝ) (bias : 1-2*ε = (K : ℝ)/(M : ℝ))
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W F mass X ≤ ε)
    (improved : checkpointPointError V W F mass (fun _ => false) ≤
      ε-(K : ℝ)/(M : ℝ)) :
    let q := (3*m+1)/2
    (∑ j, if R j (T.word (2*q-1)) < R j (T.word (2*q)) then mass j else 0) = (K : ℝ)/(M : ℝ) ∧
    (∀ j, 0 < mass j → R j (fun _ => true) = K) ∧
    ∀ j, 0 < mass j → R j (T.word (2*q-1)) < R j (T.word (2*q)) →
      SeparatesConflictFree V W (fun z => decide (R j (T.word (2*q-1)) < R j (pivotWord p z))) := by
  classical
  let q := (3*m+1)/2
  have qRange : m+2 ≤ q ∧ q < 2*m := by dsimp [q]; omega
  have positive : 0 < m := by omega
  have room : q < M-1 := by omega
  let prev : Fin (M-1) := ⟨q-2, by omega⟩
  let i : Fin (M-1) := ⟨q-1, by omega⟩
  let next : Fin (M-1) := ⟨q, room⟩
  have nonfirst : 0 < i.val := by dsimp [i]; omega
  have lowerStep : i.val = prev.val+1 := by dsimp [i,prev]; omega
  have upperStep : next.val = i.val+1 := by dsimp [next,i]; omega
  have lowerR : rightLevel m prev.val = 2*q-2 := by
    rw [rightLevel,ite_eq_right (by dsimp [prev]; omega),leftLevel,
      ite_eq_right (by dsimp [prev]; omega),ite_eq_left (by dsimp [prev]; omega)]
    dsimp [prev]
    omega
  have centerL : leftLevel m i.val = 2*q-1 := by
    rw [leftLevel,ite_eq_right (by dsimp [i]; omega),ite_eq_left (by dsimp [i]; omega)]
    dsimp [i]
    omega
  have centerR : rightLevel m i.val = 2*q := by
    rw [rightLevel,ite_eq_right (by dsimp [i]; omega),leftLevel,
      ite_eq_right (by dsimp [i]; omega),ite_eq_left (by dsimp [i]; omega)]
    dsimp [i]
    omega
  have upperL : leftLevel m next.val = 2*q+1 := by
    rw [leftLevel,ite_eq_right (by dsimp [next]; omega),ite_eq_left (by dsimp [next]; omega)]
  let C : CheckpointWitnessPairs p V W M := T.pairs positive shape
  have leftWord : C.left i = T.word (2*q-1) := by
    simp only [C,BadMiddleTrack.pairs_left,centerL]
  have rightWord : C.right i = T.word (2*q) := by
    simp only [C,BadMiddleTrack.pairs_right,centerR]
  have calibrate (U : BadMiddleTrack m p) := checkpoint_capacity_pair_mass K
    (U.pairs (V:=V) (W:=W) positive shape) (by omega) F R mono (fun j => drops j) bounded
    mass nonneg total ε bias error improved
  have saturated U := (calibrate U).1
  obtain ⟨sat,intact⟩ := calibrate T
  have around (j : I) (live : 0 < mass j) (z : Fin m → Bool) :
      R j (C.left i) ≤ R j (pivotWord p z) ∧ R j (pivotWord p z) ≤ R j (C.right i) := by
    have down := pivotBelow_weight p z i₀
    have up := pivotAbove_weight p z i₁
    have lowerLayers : hammingWeight (pivotBelow p z i₀) = 2*q-2 ∨
        hammingWeight (pivotBelow p z i₀) = (2*q-2)+1 := by dsimp [q]; omega
    have upperLayers : hammingWeight (pivotAbove p z i₁) = 2*q ∨
        hammingWeight (pivotAbove p z i₁) = 2*q+1 := by dsimp [q]; omega
    have fixedDown : FixedDataPair i₀ false (pivotBelow p z i₀) :=
      ⟨pivotBelow_dataPort p z i₀ 0,pivotBelow_dataPort p z i₀ 1⟩
    have fixedUp : FixedDataPair i₁ true (pivotAbove p z i₁) :=
      ⟨pivotAbove_dataPort p z i₁ 0,pivotAbove_dataPort p z i₁ 1⟩
    have sameLo : R j (pivotBelow p z i₀) = R j (T.word (2*q-1)) :=
      fixed_middle_gap_constant positive shape F R mass saturated live i₀ false lowerStep
        lowerR (centerL.trans (by omega)) (by omega)
        (by rw [fixedPairLower_weight]; simp) fixedDown (zero (2*q-1) (by omega)) lowerLayers
        (Or.inr (by rw [T.weight _ (by omega)]; omega))
    have sameHi : R j (pivotAbove p z i₁) = R j (T.word (2*q)) :=
      fixed_middle_gap_constant positive shape F R mass saturated live i₁ true upperStep
        centerR upperL (by omega) (by rw [fixedPairLower_weight]; change 2 ≤ 2*q; omega)
        fixedUp (one (2*q) (by omega)) upperLayers (Or.inl (T.weight _ (by omega)))
    rw [leftWord,rightWord]
    exact ⟨sameLo.symm.trans_le (mono j (pivotBelow_le_pivot p z i₀)),
      (mono j (pivot_le_pivotAbove p z i₁)).trans_eq sameHi⟩
  obtain ⟨positiveMean,negativeMean⟩ :=
    checkpoint_capacity_mean_bounds K positive shape F R mono (fun j => drops j) bounded
      mass nonneg total ε bias error improved
  change (∑ j, if R j (T.word (2*q-1)) < R j (T.word (2*q)) then mass j else 0) = (K : ℝ)/(M : ℝ) ∧ _
  rw [← leftWord,← rightWord]
  constructor
  · calc
      _ = intactSampleMass C F mass i := by
        unfold intactSampleMass
        apply Finset.sum_congr rfl
        intro j _
        by_cases live : 0 < mass j
        · have step := (sat.sample live).within_pair i
          change R j (C.right i) = R j (C.left i) +
            (if C.Intact (F j) i then 1 else 0) at step
          by_cases good : C.Intact (F j) i
          · have rises : R j (C.left i) < R j (C.right i) := by
              rw [step,ite_eq_left good]
              exact Nat.lt_succ_self _
            rw [ite_eq_left rises,ite_eq_left good]
          · have flat : ¬ R j (C.left i) < R j (C.right i) := by
              rw [step,ite_eq_right good,Nat.add_zero]
              exact lt_irrefl _
            rw [ite_eq_right flat,ite_eq_right good]
        · simp [(not_lt.mp live).antisymm (nonneg j)]
      _ = _ := by rw [intact i,ite_eq_right nonfirst.ne',add_zero]
  · refine ⟨fun j live => (sat.sample live).endpoint_ranks (by omega) |>.2,?_⟩
    intro j live crosses
    exact checkpoint_capacity_separator C i (by dsimp [i]; omega) F R mass sat intact
      nonfirst around positiveMean negativeMean live crosses

theorem checkpoint_central_sample_from_track (large : 3 ≤ m) (shape : 6*m+p+1 = 2*M)
    (T : BadMiddleTrack m p) (i₀ i₁ : Fin m)
    (zero : ∀ w, w ≤ 6*m+p-2 → FixedDataPair i₀ false (T.word w))
    (one : ∀ w, 2 ≤ w → FixedDataPair i₁ true (T.word w))
    (F : I → PivotInput m p → Bool) (R : I → PivotInput m p → ℕ)
    (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (bounded : ∀ j X, R j X ≤ 1)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W F mass X ≤ endpointRoundBoundaryError M)
    (improved : checkpointPointError V W F mass (fun _ => false) ≤
      endpointRoundBoundaryError M-1/(M : ℝ)) :
    let q := (3*m+1)/2
    (∑ j, if R j (T.word (2*q-1)) < R j (T.word (2*q)) then mass j else 0) = 1/(M : ℝ) ∧
    ∀ j, 0 < mass j → R j (T.word (2*q-1)) < R j (T.word (2*q)) →
      SeparatesConflictFree V W (fun z => decide (1 ≤ R j (pivotWord p z))) := by
  obtain ⟨frequency,_,correct⟩ := checkpoint_capacity_sample_from_track 1 large shape T i₀ i₁
    zero one F R mono (fun j => drops j) bounded mass nonneg total (endpointRoundBoundaryError M)
    (by simpa only [Nat.cast_one] using endpoint_boundary_bias (M:=M) (by omega)) error
    (by simpa only [Nat.cast_one] using improved)
  refine ⟨by simpa only [Nat.cast_one] using frequency,?_⟩
  intro j live cross
  have atZero : R j (T.word (2*((3*m+1)/2)-1)) = 0 := by
    have := bounded j (T.word (2*((3*m+1)/2)))
    omega
  simpa only [atZero,Nat.lt_iff_add_one_le,Nat.zero_add] using correct j live cross

/-- Under full endpoint improvement, the rise between two reference
words has mass K/M, where K is the available NOT input rank. Each passing
sample's rank threshold at the first word is an exact separator. -/
theorem checkpoint_capacity_circuit_samples (large : 3 ≤ m) (shape : 6*m+p+1 = 2*M)
    (T : BadMiddleTrack m p) (i₀ i₁ : Fin m)
    (zero : ∀ w, w ≤ 6*m+p-2 → FixedDataPair i₀ false (T.word w))
    (one : ∀ w, 2 ≤ w → FixedDataPair i₁ true (T.word w))
    {s t : ℕ} (D : I → Circuit) (fit : ∀ j, Admissible (6*m+p) s (D j))
    (limit : ∀ j, notCount (D j) ≤ t)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (ε : ℝ) (bias : 1-2*ε = ((2^t-1 : ℕ) : ℝ)/(M : ℝ))
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W (fun j X => (D j).eval (input X)) mass X ≤ ε)
    (improved : checkpointPointError (p:=p) V W (fun j X => (D j).eval (input X)) mass (fun _ => false) ≤
      ε-((2^t-1 : ℕ) : ℝ)/(M : ℝ)) :
    let q := (3*m+1)/2
    let R j := notTranscriptRank (6*m+p) (D j)
    (∑ j, if R j (T.word (2*q-1)) < R j (T.word (2*q)) then mass j else 0) =
        ((2^t-1 : ℕ) : ℝ)/(M : ℝ) ∧
    (∀ j, 0 < mass j → notCount (D j) = t) ∧
    ∀ j, 0 < mass j → R j (T.word (2*q-1)) < R j (T.word (2*q)) →
      let d z := decide (R j (T.word (2*q-1)) < R j (pivotWord p z))
      SeparatesConflictFree V W d ∧ Cb (Fin m) (fixedPivotSeparatorBudget m t s) d := by
  let q := (3*m+1)/2
  let R j := notTranscriptRank (6*m+p) (D j)
  have cap (j : I) (X : PivotInput m p) : R j X ≤ 2^t-1 := by
    have bound := (notTranscriptRank_lt (D j) X).trans_le (Nat.pow_le_pow_right (by decide) (limit j))
    change R j X < 2^t at bound
    omega
  obtain ⟨selection,top,separator⟩ := checkpoint_capacity_sample_from_track (2^t-1)
    large shape T i₀ i₁ zero one (fun j X => (D j).eval (input X)) R
    (fun j => (notTranscriptRank_order (D j) (fit j)).1)
    (fun j => (notTranscriptRank_order (D j) (fit j)).2) cap mass nonneg total ε bias error improved
  refine ⟨selection,?_,fun j live selected => ⟨separator j live selected,?_⟩⟩
  · intro j live
    apply le_antisymm (limit j)
    by_contra! short
    have small : 2^notCount (D j) < (2 : ℕ)^t := Nat.pow_lt_pow_right (by decide) short
    have cap' : R j (fun _ => true) < 2^notCount (D j) := notTranscriptRank_lt (D j) _
    rw [top j live] at cap'
    omega
  · let index := R j (T.word (2*q-1))
    have circuit := cb_pivotWord_comp (((rank_tests (D j) (fit j) index).1.mono
      (Nat.add_le_add_left (limit j) s)).toCb)
    simpa only [fixedPivotSeparatorBudget,rankThreshold,Nat.add_assoc,Nat.lt_iff_add_one_le,index,R,q]
      using circuit

/-- Testing the actual NOT input on the two fixed words succeeds with
probability exactly (1/M). The accepted sample's NOT input gives an
exact separator with size linear in the sample circuit and pivot encoding. -/
theorem checkpoint_central_circuit_samples (large : 3 ≤ m) (shape : 6*m+p+1 = 2*M)
    (T : BadMiddleTrack m p) (i₀ i₁ : Fin m)
    (zero : ∀ w, w ≤ 6*m+p-2 → FixedDataPair i₀ false (T.word w))
    (one : ∀ w, 2 ≤ w → FixedDataPair i₁ true (T.word w))
    {s : ℕ} (D : I → Circuit) (fit : ∀ j, Admissible (6*m+p) s (D j))
    (limit : ∀ j, notCount (D j) ≤ 1)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W (fun j X => (D j).eval (input X)) mass X ≤ endpointRoundBoundaryError M)
    (improved : checkpointPointError (p:=p) V W (fun j X => (D j).eval (input X)) mass (fun _ => false) ≤
      endpointRoundBoundaryError M-1/(M : ℝ)) :
    let q := (3*m+1)/2
    let R j := notTranscriptRank (6*m+p) (D j)
    (∑ j, if R j (T.word (2*q-1)) < R j (T.word (2*q)) then mass j else 0) = 1/(M : ℝ) ∧
    ∀ j, 0 < mass j → R j (T.word (2*q-1)) < R j (T.word (2*q)) →
      let d z := decide (1 ≤ R j (pivotWord p z))
      notCount (D j) = 1 ∧ SeparatesConflictFree V W d ∧ Cb (Fin m) (fixedPivotSeparatorBudget m 1 s) d := by
  let R j := notTranscriptRank (6*m+p) (D j)
  obtain ⟨frequency,counts,correct⟩ := checkpoint_capacity_circuit_samples large shape T i₀ i₁
    zero one D fit limit mass nonneg total (endpointRoundBoundaryError M)
    (by simpa using endpoint_boundary_bias (M:=M) (by omega)) error (by simpa using improved)
  refine ⟨by simpa using frequency,?_⟩
  intro j live cross
  change R j (T.word (2*((3*m+1)/2)-1)) < R j (T.word (2*((3*m+1)/2))) at cross
  have bound : R j (T.word (2*((3*m+1)/2))) < 2 := by
    have cap := notTranscriptRank_lt (D j) (T.word (2*((3*m+1)/2)))
    rw [counts j live] at cap
    exact cap
  have atZero : R j (T.word (2*((3*m+1)/2)-1)) = 0 := by omega
  have same := correct j live cross
  let sep z := decide (R j (T.word (2*((3*m+1)/2)-1)) < R j (pivotWord p z))
  change SeparatesConflictFree V W sep ∧ Cb (Fin m) (fixedPivotSeparatorBudget m 1 s) sep at same
  exact ⟨counts j live,by simpa only [sep,atZero,Nat.lt_iff_add_one_le,Nat.zero_add] using same⟩

/-- The endpoint approximation implies a linear-size pivot separator,
without a power-of-two assumption on the padding parameter. -/
theorem fixedPivot_of_endpointApproximation_linear (large : 3 ≤ m)
    (shape : 6*m+p+1 = 2*M) {s : ℕ}
    (approx : CheckpointEndpointApproximation p V W M s) :
    ∃ d, SeparatesConflictFree V W d ∧ Cb (Fin m) (fixedPivotSeparatorBudget m 1 s) d := by
  classical
  obtain ⟨support,F,mass,nonneg,total,compiled,error,improved⟩ := approx
  choose D fit limit correct using compiled
  have eq (X : PivotInput m p) :
      checkpointPointError V W (fun j X => (D j).eval (input X)) mass X =
      endpointError (pairParity p V W) F mass X := by
    unfold checkpointPointError endpointError
    simp_rw [correct]
  let i₀ : Fin m := ⟨0,by omega⟩
  let i₁ : Fin m := ⟨1,by omega⟩
  have different : i₀ ≠ i₁ := by
    intro same
    have values := congrArg Fin.val same
    exact Nat.zero_ne_one values
  obtain ⟨T,zero,one⟩ := exists_common_bad_middle_track (p:=p) (by omega) i₀ i₁ different
  obtain ⟨probability,good⟩ := checkpoint_central_circuit_samples large shape T i₀ i₁ zero one
    D fit limit mass nonneg total (fun X promised => (eq X).trans_le (error X promised))
    ((eq _).trans_le improved)
  let q := (3*m+1)/2
  let rises j := notTranscriptRank (6*m+p) (D j) (T.word (2*q-1)) <
    notTranscriptRank (6*m+p) (D j) (T.word (2*q))
  change (∑ j, if rises j then mass j else 0) = 1/(M : ℝ) at probability
  have has : ∃ j, 0 < mass j ∧ rises j := by
    by_contra absent
    have vanished : (∑ j, if rises j then mass j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases cross : rises j
      · rw [ite_eq_left cross]
        exact (not_lt.mp (fun live => absent ⟨j,live,cross⟩)).antisymm (nonneg j)
      · rw [ite_eq_right cross]
    have positiveM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    exact (ne_of_gt (one_div_pos.mpr positiveM)) (probability.symm.trans vanished)
  obtain ⟨j,live,cross⟩ := has
  exact ⟨_, (good j live cross).2⟩

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
