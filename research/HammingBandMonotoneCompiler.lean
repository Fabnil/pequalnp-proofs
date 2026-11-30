import HammingBandInterpolation
import HammingBandLiteralRails
import HammingBandGateBudget
import MonotoneThresholdComposition

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit GateOp)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open MinPlus (MonotoneDecides monotone_decides_count_ge monotone_decides_substitute
  monotone_decides_substitute_budget)
open scoped BigOperators

variable {n q d g a : ℕ}

/-- Size of an AND/OR circuit computing a Boolean function. -/
abbrev MonotoneComputes (a : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  MonotoneDecides a (fun X => f X = true)

theorem MonotoneComputes.mono {a b : ℕ} {f : (Fin n → Bool) → Bool}
    (compiled : MonotoneComputes a f) (budget : a ≤ b) : MonotoneComputes b f := by
  obtain ⟨C,fit,mono,sound⟩ := compiled
  exact ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans budget⟩,mono,sound⟩

theorem MonotoneComputes.congr {f h : (Fin n → Bool) → Bool}
    (compiled : MonotoneComputes a f) (equal : ∀ X, f X = h X) : MonotoneComputes a h := by
  obtain ⟨C,fit,mono,sound⟩ := compiled
  refine ⟨C,fit,mono,fun X => ?_⟩
  change C.eval (input X) = true ↔ h X = true
  rw [← equal X]
  exact sound X

private theorem monotone_raw (source : Bool ⊕ Fin n) :
    MonotoneComputes 0 (fun X => source.elim id X) := by
  let out := source.elim (fun b => n+b.toNat) Fin.val
  let C : Circuit := ⟨[],out⟩
  have live : out < n+2 := by
    cases source with
    | inl b => cases b <;> simp [out]
    | inr i =>
      change i.val < n+2
      have := i.isLt
      omega
  refine ⟨C,⟨by simp [C,FanInTwo],by simp [C,PEqualNP.MetaComplexity.NestedCover.ReadsBack],
    by simpa [C,Circuit.size] using live,by simp [C,Circuit.size]⟩,
    by simp [C,Monotone2],?_⟩
  intro X
  change (input X).getD out false = true ↔ source.elim id X = true
  cases source with
  | inl b =>
    change (input X).getD (n+b.toNat) false = true ↔ b = true
    rw [input,List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,Nat.add_sub_cancel_left]
    cases b <;> rfl
  | inr i =>
    change (input X).getD i.val false = true ↔ X i = true
    rw [input,List.getD_append _ _ _ _ (by simp)]
    simp

private def rankTest (q : ℕ) (X : Fin n → Bool) : Bool := decide (q ≤ hammingWeight X)

private theorem monotone_rankTest (q : ℕ) : MonotoneComputes (n*(n-1)) (rankTest (n:=n) q) := by
  obtain ⟨C, fit, mono, sound⟩ := monotone_decides_count_ge (fun i (X : Fin n → Bool) => X i)
    (fun i => monotone_raw (.inr i)) q
  refine ⟨C, by simpa only [Nat.mul_zero,Nat.zero_add] using fit, mono, fun X => (sound X).trans ?_⟩
  exact Iff.of_eq (decide_eq_true_eq (p := q ≤ hammingWeight X)).symm

private def guardCircuit : Circuit :=
  ⟨[⟨.and,[0,1]⟩,⟨.or,[2,3]⟩],4⟩

private theorem guardCircuit_mono : Monotone2 guardCircuit := by
  intro g mem
  have fromList : g = ⟨.and,[0,1]⟩ ∨ g = ⟨.or,[2,3]⟩ := by
    simpa [guardCircuit] using mem
  rcases fromList with rfl | rfl <;> simp

private theorem guard_value (x y z : Bool) : guardCircuit.eval [x,y,z] = (z || (x && y)) := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem add_rank_guards (q d : ℕ) (f sim : (Fin n → Bool) → Bool)
    (compiled : MonotoneComputes a sim) (correct : ∀ X, OnHammingBand q d X → sim X = f X) :
    MonotoneComputes (a+2*(n*(n-1))+2) (bandExtension q d f) := by
  let tests : Fin 3 → (Fin n → Bool) → Bool := ![sim,rankTest q,rankTest (q+d+1)]
  let cost : Fin 3 → ℕ := ![a,n*(n-1),n*(n-1)]
  have fits (i : Fin 3) : MonotoneComputes (cost i) (tests i) := by
    fin_cases i
    · exact compiled
    · exact monotone_rankTest q
    · exact monotone_rankTest (q+d+1)
  let source (i : Fin 3) : Bool ⊕ (Fin n ⊕ Fin 3) := .inr (.inr i)
  have built := monotone_decides_substitute_budget tests cost fits source guardCircuit guardCircuit_mono
  have total : (∑ i, cost i)+guardCircuit.size = a+2*(n*(n-1))+2 := by
    simp [Fin.sum_univ_three,cost,guardCircuit,Circuit.size,two_mul,add_assoc]
  rw [total] at built
  apply MonotoneComputes.congr built
  intro X
  have showInputs : (List.ofFn fun j => (source j).elim id (Sum.elim X (fun i => tests i X))) =
      [sim X,rankTest q X,rankTest (q+d+1) X] := by
    simp [source,tests,List.ofFn_succ]
  rw [showInputs,guard_value]
  by_cases low : hammingWeight X < q
  · have belowHigh : ¬ q+d+1 ≤ hammingWeight X := by omega
    simp [rankTest,bandExtension,low,not_le_of_gt low,belowHigh]
  · by_cases within : hammingWeight X ≤ q+d
    · have le := Nat.le_of_not_gt low
      have belowHigh : ¬ q+d+1 ≤ hammingWeight X := by omega
      simp [rankTest,bandExtension,low,le,belowHigh,within,correct X ⟨le,within⟩]
    · have ge : q+d+1 ≤ hammingWeight X := by omega
      simp [rankTest,bandExtension,low,within,ge]

private theorem compile_rails (f : (Fin n → Bool) → Bool) (compiled : Cb (Fin n) g f)
    (rails : (Fin n → Bool) → Fin n → Bool)
    (fits : ∀ i, MonotoneComputes a (fun X => rails X i))
    (promise : (Fin n → Bool) → Prop)
    (onPositive : ∀ X, promise X → f X = true → ∀ i, X i = false → rails X i = true)
    (onNegative : ∀ X, promise X → f X = false → ∀ i, X i = true → rails X i = false) :
    ∃ sim : (Fin n → Bool) → Bool, MonotoneComputes (n*a+2*(g+1)) sim ∧
      ∀ X, promise X → sim X = f X := by
  obtain ⟨C,mono,size,sound⟩ :=
    exists_literal_circuit_with_relaxed_rails compiled rails promise onPositive onNegative
  let source (i : Fin (n+n)) : Bool ⊕ (Fin n ⊕ Fin n) :=
    .inr (Fin.addCases Sum.inl Sum.inr i)
  have circuit := monotone_decides_substitute (fun i X => rails X i) fits source C mono
  let sim (X : Fin n → Bool) := C.eval (literalWord X (rails X))
  refine ⟨sim,?_,sound⟩
  have fits' : MonotoneComputes (n*a+C.size) sim := by
    apply MonotoneComputes.congr circuit
    intro X
    change C.eval (List.ofFn (fun j => (source j).elim id (Sum.elim X (rails X)))) = C.eval (literalWord X (rails X))
    congr 1
    apply congrArg List.ofFn
    funext i
    refine Fin.addCases (motive := fun j => (source j).elim id (Sum.elim X (rails X)) =
      Fin.addCases X (rails X) j) ?_ ?_ i
    all_goals intro j; simp only [source,Fin.addCases_left,Fin.addCases_right,Sum.elim_inr,Sum.elim_inl]
  exact fits'.mono (Nat.add_le_add_left size _)

private def baseRail (q : ℕ) (X : Fin n → Bool) (i : Fin n) : Bool :=
  rankTest q (fun j => if j=i then false else X j)

private theorem baseRail_mono (q : ℕ) (i : Fin n) :
    MonotoneComputes (n*(n-1)) (fun X => baseRail q X i) := by
  have someBit (j : Fin n) : MonotoneComputes 0 (fun X : Fin n → Bool => if j=i then false else X j) := by
    by_cases equal : j=i
    · simpa only [ite_eq_left equal,Sum.elim_inl,id_eq] using monotone_raw (.inl false : Bool ⊕ Fin n)
    · simpa only [ite_eq_right equal,Sum.elim_inr] using monotone_raw (.inr j)
  have built := monotone_decides_count_ge (fun j (X : Fin n → Bool) => if j=i then false else X j) someBit q
  simpa only [MonotoneComputes,baseRail,rankTest,decide_eq_true_eq,hammingWeight,Nat.mul_zero,Nat.zero_add] using built

private theorem baseRail_value (X : Fin n → Bool) (i : Fin n)
    (inside : OnHammingBand q 0 X) : baseRail q X i = !X i := by
  classical
  let S := Finset.univ.filter fun j => X j = true
  have weight : S.card = q := by
    change hammingWeight X = q
    obtain ⟨low, high⟩ := inside
    omega
  have masked : hammingWeight (fun j => if j=i then false else X j) = (S.erase i).card := by
    unfold hammingWeight
    congr 1
    ext j
    by_cases matchIndex : j=i
    · simp [S,matchIndex]
    · simp [S,matchIndex]
  rw [baseRail,rankTest,masked]
  cases bit : X i
  · have absent : i ∉ S := by simp [S,bit]
    rw [Finset.erase_eq_of_notMem absent,weight]
    simp
  · have present : i ∈ S := by simp [S,bit]
    have card := Finset.card_erase_add_one present
    have low : ¬ q ≤ (S.erase i).card := by omega
    simp [low]

private theorem cb_restrictBit {f : (Fin (n+1) → Bool) → Bool}
    (compiled : Cb (Fin (n+1)) g f) (i : Fin (n+1)) (b : Bool) :
    Cb (Fin n) (g+1) (restrictBit f i b) := by
  let wire : Fin (n+1) → Fin n ⊕ Unit := i.insertNth (.inr ()) Sum.inl
  have ports := Cmp.comp (Cmp.keep (Cb.const (ι:=Fin n) b)) (Cmp.wire wire)
  have built := Cb.comp ports compiled
  apply Cb.congr (Cb.mono built (by omega))
  intro X
  change f (fun j => (wire j).elim X (fun _ => b)) = f (insertBit i b X)
  congr 1
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · simp [wire,insertBit]
  · simp [wire,insertBit]

private theorem monotone_dropBit {f : (Fin n → Bool) → Bool}
    (compiled : MonotoneComputes a f) (i : Fin (n+1)) :
    MonotoneComputes a (fun X => f (dropBit i X)) := by
  obtain ⟨C,fit,mono,sound⟩ := compiled
  let source : Fin (n+2) → Bool ⊕ (Fin (n+1) ⊕ Fin 0) :=
    Fin.addCases (fun j => .inr (.inl (i.succAbove j))) (fun b => .inl (decide (b.val=1)))
  let empty (j : Fin 0) : (Fin (n+1) → Bool) → Bool := Fin.elim0 j
  have substituted := monotone_decides_substitute (a:=0) empty (fun j => Fin.elim0 j) source C mono
  have preserves (X : Fin (n+1) → Bool) :
      (List.ofFn fun j => (source j).elim id (Sum.elim X (fun k => empty k X))) = input (dropBit i X) := by
    have ports : (fun j => (source j).elim id (Sum.elim X (fun k => empty k X))) =
        Fin.addCases (dropBit i X) (fun b : Fin 2 => decide (b.val=1)) := by
      funext j
      refine Fin.addCases (motive := fun k => (source k).elim id (Sum.elim X (fun b => empty b X)) =
        Fin.addCases (dropBit i X) (fun b : Fin 2 => decide (b.val=1)) k) ?_ ?_ j
      · intro k
        simp only [source,Fin.addCases_left,Sum.elim_inr,Sum.elim_inl,dropBit_apply]
      · intro b
        simp only [source,Fin.addCases_right,Sum.elim_inl,id_eq]
    rw [ports,ofFn_addCases,input]
    rfl
  obtain ⟨D,fitD,monoD,meaning⟩ := substituted
  refine ⟨D,⟨fitD.1,fitD.2.1,fitD.2.2.1,?_⟩,monoD,?_⟩
  · exact fitD.2.2.2.trans (by simpa only [Nat.mul_zero,Nat.zero_add] using fit.2.2.2)
  · intro X
    refine (meaning X).trans ?_
    change C.eval (List.ofFn (fun j => (source j).elim id (Sum.elim X (fun k => empty k X)))) = true ↔ _
    rw [preserves X]
    exact sound (dropBit i X)

/-- Compile any circuit whose promise is a band of consecutive Hamming
weights, assuming the target function is nondecreasing on that band.
The circuit has the canonical values outside the band. -/
theorem monotone_compiles_hamming_band {f : (Fin n → Bool) → Bool}
    (room : q+d ≤ n) (compiled : Cb (Fin n) g f) (mono : HammingBandMonotone q d f) :
    MonotoneComputes (bandGateBudget n d g) (bandExtension q d f) := by
  induction d generalizing n g with
  | zero =>
    obtain ⟨sim,fit,correct⟩ := compile_rails f compiled (baseRail q) (baseRail_mono q) (OnHammingBand q 0)
      (fun X inside _ i bit => by rw [baseRail_value X i inside, bit]; rfl)
      (fun X inside _ i bit => by rw [baseRail_value X i inside, bit]; rfl)
    exact (add_rank_guards q 0 f sim fit correct).mono (bandGateBudget_base n g)
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      have room' : q+d ≤ n := by omega
      let rails (X : Fin (n+1) → Bool) (i : Fin (n+1)) :=
        bandExtension q d (restrictBit f i false) (dropBit i X)
      have all (i : Fin (n+1)) : MonotoneComputes (bandGateBudget n d (g+1)) (fun X => rails X i) := by
        exact monotone_dropBit
          (ih room' (cb_restrictBit compiled i false) (hammingBandMonotone_restrictBit mono i false)) i
      obtain ⟨sim,fit,correct⟩ := compile_rails f compiled rails all (OnHammingBand q (d+1))
        (fun _ inside yes i bit => zero_pin_true_of_true inside i bit yes)
        (fun _ inside no i bit => zero_pin_false_of_false mono inside i bit no)
      have guarded := add_rank_guards q (d+1) f sim fit correct
      exact guarded.mono (bandGateBudget_step n d g)

end PEqualNP.ResolutionCover.SliceComparator
