import LocalScoreWindow
import NearFischerSaturatedOrdinary
import TripleRankRound

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open scoped BigOperators

variable {N K t g : ℕ}

def overlapClockWeight (C : Finset (Fin N)) (X : Fin N → Bool) : ℕ :=
  (C.filter (fun i => X i = true)).card

def overlapClockScore (C : Finset (Fin N)) (S : (Fin N → Bool) → ℕ) (X : Fin N → Bool) : ℕ :=
  1+overlapClockWeight C X+S X

def overlapClockTarget (C : Finset (Fin N)) (S : (Fin N → Bool) → ℕ) (X : Fin N → Bool) : Bool :=
  decide (overlapClockScore C S X % 2 = 1)

theorem overlapClockWeight_mono (C : Finset (Fin N)) : Monotone (overlapClockWeight C) := by
  intro X Y ordered
  apply Finset.card_le_card
  intro i hit
  obtain ⟨present,selected⟩ := Finset.mem_filter.mp hit
  exact Finset.mem_filter.mpr ⟨present,Bool.le_iff_imp.mp (ordered i) selected⟩

theorem overlapClockWeight_le_weight (C : Finset (Fin N)) (X : Fin N → Bool) :
    overlapClockWeight C X ≤ hammingWeight X := by
  apply Finset.card_le_card
  intro i hit
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hit).2⟩

theorem overlapClockWeight_le_card (C : Finset (Fin N)) (X : Fin N → Bool) :
    overlapClockWeight C X ≤ C.card :=
  Finset.card_filter_le _ _

theorem weight_le_overlapClockWeight_add_complement (C : Finset (Fin N)) (X : Fin N → Bool) :
    hammingWeight X ≤ overlapClockWeight C X+(Finset.univ \ C).card := by
  let active := Finset.univ.filter (fun i : Fin N => X i = true)
  have inside : active.filter (· ∈ C) = C.filter (fun i => X i = true) := by
    ext i
    simp [active,and_comm]
  have outside : active.filter (· ∉ C) ⊆ Finset.univ \ C := by
    intro i hit
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hit).2⟩
  have split := Finset.card_filter_add_card_filter_not (s:=active) (· ∈ C)
  rw [inside] at split
  change active.card ≤ (C.filter (fun i => X i = true)).card+(Finset.univ \ C).card
  rw [← split]
  exact Nat.add_le_add_left (Finset.card_le_card outside) _

theorem overlapClockScore_mono (C : Finset (Fin N)) {S : (Fin N → Bool) → ℕ}
    (mono : Monotone S) : Monotone (overlapClockScore C S) := by
  intro X Y ordered
  exact Nat.add_le_add (Nat.add_le_add_left (overlapClockWeight_mono C ordered) 1) (mono ordered)

theorem overlapClockScore_window (C : Finset (Fin N)) (S : (Fin N → Bool) → ℕ)
    (shape : N+1 = 6*K) (clockCard : C.card = 6*K-5) (cap : ∀ X, S X ≤ 2) (X : Fin N → Bool) :
    hammingWeight X-3 ≤ overlapClockScore C S X ∧ overlapClockScore C S X ≤ hammingWeight X+3 := by
  have complement : (Finset.univ \ C).card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have low := weight_le_overlapClockWeight_add_complement C X
  rw [complement] at low
  have high := overlapClockWeight_le_weight C X
  have limited := cap X
  unfold overlapClockScore
  omega

theorem cb_overlapClockWeight_threshold (C : Finset (Fin N)) (k : ℕ) :
    Cb (Fin N) (1+hammingWeightThresholdBudget N) (fun X => decide (k ≤ overlapClockWeight C X)) := by
  let wire (i : Fin N) : Fin N ⊕ Unit := if i ∈ C then .inl i else .inr ()
  have seed : Cmp (Fin N) (Fin N ⊕ Unit) 1 (fun X => Sum.elim X (fun _ => false)) := by
    simpa only [Nat.zero_add,id_eq] using Cmp.pair (Cmp.wire (ι:=Fin N) id) (Cb.const (ι:=Fin N) false)
  have mask : Cmp (Fin N) (Fin N) 1 (fun X i => (wire i).elim X (fun _ => false)) := by
    simpa only [Nat.add_zero] using Cmp.comp seed (Cmp.wire wire)
  have result := Cb.comp mask (cb_hammingWeight_threshold N k)
  apply result.congr
  intro X
  have weight : hammingWeight (fun i => (wire i).elim X (fun _ => false)) = overlapClockWeight C X := by
    unfold hammingWeight overlapClockWeight
    congr 1
    ext i
    by_cases selected : i ∈ C <;> simp [wire,selected]
  simp only [weight]

def overlapClockThresholdBudget (N g : ℕ) : ℕ :=
  3*(g+(1+hammingWeightThresholdBudget N)+2)+1

theorem cb_overlapClockScore_threshold (C : Finset (Fin N)) (S : (Fin N → Bool) → ℕ)
    (cap : ∀ X, S X ≤ 2) (source : ∀ k, Cb (Fin N) g (fun X => decide (k ≤ S X))) (k : ℕ) :
    Cb (Fin N) (overlapClockThresholdBudget N g) (fun X => decide (k ≤ overlapClockScore C S X)) := by
  let term (i : Fin 3) (X : Fin N → Bool) : Bool :=
    decide (i.val ≤ S X) && decide (k-(1+i.val) ≤ overlapClockWeight C X)
  have each (i : Fin 3) : Cb (Fin N) (g+(1+hammingWeightThresholdBudget N)+1) (term i) :=
    (source i.val).and (cb_overlapClockWeight_threshold C (k-(1+i.val)))
  have combined := Cb.bigOr each
  rw [Fintype.card_fin] at combined
  apply Cb.congr combined
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,term,Bool.and_eq_true,overlapClockScore]
  constructor
  · rintro ⟨i,base,clock⟩
    apply decide_eq_true
    calc
      k ≤ (1+i.val)+overlapClockWeight C X := Nat.sub_le_iff_le_add'.mp clock
      _ = 1+overlapClockWeight C X+i.val := by omega
      _ ≤ _ := Nat.add_le_add_left base _
  · intro fits
    have compared : k ≤ 1+overlapClockWeight C X+S X := of_decide_eq_true fits
    refine ⟨⟨S X,Nat.lt_succ_of_le (cap X)⟩,le_rfl,?_⟩
    change k-(1+S X) ≤ overlapClockWeight C X
    apply Nat.sub_le_iff_le_add'.mpr
    calc
      k ≤ 1+overlapClockWeight C X+S X := compared
      _ = _ := by omega

def overlapClockTripleBudget (N K g : ℕ) : ℕ :=
  tripleRankRoundGateBudget K (bandGateBudget N 5 (overlapClockThresholdBudget N g))

theorem negation_compiles_overlapClockTriple (C : Finset (Fin N)) (S : (Fin N → Bool) → ℕ)
    (shape : N+1 = 6*K) (clockCard : C.card = 6*K-5) (limit : K+1 ≤ 2^t)
    (mono : Monotone S) (cap : ∀ X, S X ≤ 2)
    (source : ∀ k, Cb (Fin N) g (fun X => decide (k ≤ S X))) (j : Fin 3) :
    NegationComputes (overlapClockTripleBudget N K g) t (tripleRankRound (overlapClockScore C S) j) := by
  have range (X : Fin N → Bool) : overlapClockScore C S X ≤ 6*K-1 := by
    have clock := overlapClockWeight_le_card C X
    have upper := cap X
    unfold overlapClockScore
    omega
  have thresholds (k : ℕ) : MonotoneComputes (bandGateBudget N 5 (overlapClockThresholdBudget N g))
      (fun X => decide (k ≤ overlapClockScore C S X)) :=
    monotone_score_threshold_of_window_sharp (overlapClockScore C S) (overlapClockScore_mono C mono)
      (fun X => (overlapClockScore_window C S shape clockCard cap X).1)
      (fun X => (overlapClockScore_window C S shape clockCard cap X).2)
      k (cb_overlapClockScore_threshold C S cap source k)
  exact negation_compiles_tripleRankRound K t (by omega) limit _ range thresholds j

theorem overlapClockTriple_uniform_error (C : Finset (Fin N)) (S : (Fin N → Bool) → ℕ)
    (zero : S (fun _ => false) = 0) (X : Fin N → Bool) :
    (∑ j : Fin 3, if tripleRankRound (overlapClockScore C S) j X = overlapClockTarget C S X
        then 0 else (1/3 : ℝ)) =
      if overlapClockScore C S X = 1 then 0 else (1/3 : ℝ) := by
  let score := overlapClockScore C S
  have parity (Y : Fin N → Bool) : score Y % 2 = (overlapClockTarget C S Y).toNat := by
    change score Y % 2 = (decide (score Y % 2 = 1)).toNat
    rcases Nat.mod_two_eq_zero_or_one (score Y) with even | odd
    · simp [even]
    · simp [odd]
  have atZero : score (fun _ => false) = 1 := by simp [score,overlapClockScore,overlapClockWeight,zero]
  have bottomOdd : score (fun _ => false)%2 = 1 := by simp only [atZero]
  simpa only [atZero] using tripleRankRound_uniform_error score parity bottomOdd X

/-- Three equally weighted low-NOT circuits approximate the overlapped
clock score's parity, with exact agreement at the all-false word. -/
theorem overlapClock_triple_approximation (C : Finset (Fin N)) (S : (Fin N → Bool) → ℕ)
    (shape : N+1 = 6*K) (clockCard : C.card = 6*K-5) (limit : K+1 ≤ 2^t)
    (mono : Monotone S) (cap : ∀ X, S X ≤ 2) (zero : S (fun _ => false) = 0)
    (source : ∀ k, Cb (Fin N) g (fun X => decide (k ≤ S X))) :
    ∃ F : Fin 3 → (Fin N → Bool) → Bool,
      (∀ j, NegationComputes (overlapClockTripleBudget N K g) t (F j)) ∧
      (∀ X, (∑ j, if F j X = overlapClockTarget C S X then 0 else (1/3 : ℝ)) ≤ 1/3) ∧
      (∑ j, if F j (fun _ => false) = overlapClockTarget C S (fun _ => false) then 0 else (1/3 : ℝ)) = 0 := by
  refine ⟨tripleRankRound (overlapClockScore C S),
    negation_compiles_overlapClockTriple C S shape clockCard limit mono cap source,?_,?_⟩
  · intro X
    rw [overlapClockTriple_uniform_error C S zero]
    split <;> norm_num
  · rw [overlapClockTriple_uniform_error C S zero]
    simp [overlapClockScore,overlapClockWeight,zero]

end PEqualNP.ResolutionCover.SliceComparator
