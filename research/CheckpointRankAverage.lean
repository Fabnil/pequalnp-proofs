import LocalCheckpointExtraction
import Mathlib.Order.Interval.Finset.Nat

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

private theorem intact_drops_le_rank_gap {α : Type*} [Preorder α] {k : ℕ}
    (A B : α) (endpoints : A ≤ B) (left right : Fin k → α)
    (initial : ∀ i, A ≤ left i) (up : ∀ i, left i ≤ right i)
    (final : ∀ i, right i ≤ B) (ordered : ∀ ⦃i j⦄, i < j → right i ≤ left j)
    (F : α → Bool) (R : α → ℕ) (mono : Monotone R)
    (drops : ∀ ⦃X Y⦄, X ≤ Y → F X = true → F Y = false → R X < R Y) :
    (∑ i : Fin k, if F (left i) = true ∧ F (right i) = false then (1 : ℝ) else 0) ≤
      (R B : ℝ)-(R A : ℝ) := by
  classical
  let intact := (Finset.univ : Finset (Fin k)).filter
    (fun i => F (left i) = true ∧ F (right i) = false)
  have rise (i : Fin k) (mem : i ∈ intact) : R (left i) < R (right i) := by
    have good := (Finset.mem_filter.mp mem).2
    exact drops (up i) good.1 good.2
  have ranges : intact.image (R ∘ left) ⊆ Finset.Ico (R A) (R B) := by
    intro q mem
    obtain ⟨i, used, rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_Ico.mpr ⟨mono (initial i), (rise i used).trans_le (mono (final i))⟩
  have distinct : Set.InjOn (R ∘ left) (↑intact : Set (Fin k)) := by
    intro i hi j hj same
    change R (left i) = R (left j) at same
    rcases lt_trichotomy i j with earlier | together | later
    · exact False.elim (((rise i hi).trans_le (mono (ordered earlier))).ne same)
    · exact together
    · exact False.elim (((rise j hj).trans_le (mono (ordered later))).ne same.symm)
  have size : intact.card ≤ R B-R A := by
    rw [← Finset.card_image_of_injOn distinct, ← Nat.card_Ico]
    exact Finset.card_le_card ranges
  have sizeReal : (intact.card : ℝ) ≤ ((R B-R A : ℕ) : ℝ) := by exact_mod_cast size
  rw [Nat.cast_sub (mono endpoints)] at sizeReal
  rw [← Finset.sum_filter]
  simpa [intact] using sizeReal

/-- Averaging preserves the total rank increase from any sequence of
ordered, disjoint certified drops. Each endpoint may be erroneous. -/
theorem averaged_rank_gap_of_disjoint_drops {α I : Type*} [Preorder α] [Fintype I] {k : ℕ}
    (A B : α) (endpoints : A ≤ B) (left right : Fin k → α)
    (initial : ∀ i, A ≤ left i) (up : ∀ i, left i ≤ right i)
    (final : ∀ i, right i ≤ B) (ordered : ∀ ⦃i j⦄, i < j → right i ≤ left j)
    (F : I → α → Bool) (R : I → α → ℕ) (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (ε : ℝ)
    (leftError : ∀ i, (∑ j, if F j (left i) = true then 0 else mass j) ≤ ε)
    (rightError : ∀ i, (∑ j, if F j (right i) = false then 0 else mass j) ≤ ε) :
    (k : ℝ)*(1-2*ε) ≤ ∑ j, mass j*((R j B : ℝ)-(R j A : ℝ)) := by
  classical
  let intact (j : I) (i : Fin k) : Prop := F j (left i) = true ∧ F j (right i) = false
  have point (i : Fin k) : 1-2*ε ≤ ∑ j, if intact j i then mass j else 0 := by
    have union : (∑ j, mass j) ≤ (∑ j, if intact j i then mass j else 0) +
        (∑ j, if F j (left i) = true then 0 else mass j) +
        (∑ j, if F j (right i) = false then 0 else mass j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases yes : F j (left i) = true <;> by_cases no : F j (right i) = false <;>
        simp [intact, yes, no, nonneg j]
    linarith [leftError i, rightError i]
  calc
    _ = ∑ _i : Fin k, (1-2*ε) := by simp [nsmul_eq_mul, mul_sub]
    _ ≤ ∑ i : Fin k, ∑ j, if intact j i then mass j else 0 :=
      Finset.sum_le_sum fun i _ => point i
    _ = ∑ j, mass j*(∑ i : Fin k, if intact j i then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases good : intact j i <;> simp [good]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (intact_drops_le_rank_gap A B endpoints left right initial up final ordered
        (F j) (R j) (mono j) (drops j)) (nonneg j)

variable {n : ℕ} {f : (Fin n → Bool) → Bool} {A B : Fin n → Bool}

/-- Enumerate the vertices of a parity path by their absolute weight. -/
theorem ParityReach.exists_weightTrack (path : ParityReach f A B) (start : OnParity f A) :
    ∃ Q : ℕ → Fin n → Bool, Monotone Q ∧ Q (hammingWeight A) = A ∧
      Q (hammingWeight B) = B ∧ ∀ q, hammingWeight A ≤ q → q ≤ hammingWeight B →
        hammingWeight (Q q) = q ∧ OnParity f (Q q) := by
  induction path with
  | refl =>
    exact ⟨fun _ => A, fun _ _ _ => le_rfl, rfl, rfl,
      fun q lo hi => ⟨le_antisymm lo hi, start⟩⟩
  | @tail Y Z prior edge ih =>
    obtain ⟨Q, mono, atA, atY, tracks⟩ := ih
    let next (q : ℕ) := if q ≤ hammingWeight Y then Q q else Z
    have grows : Monotone next := by
      intro i j order
      by_cases before : j ≤ hammingWeight Y
      · simpa only [next, ite_eq_left (order.trans before), ite_eq_left before] using mono order
      · by_cases early : i ≤ hammingWeight Y
        · have last_le : Q (hammingWeight Y) ≤ Z := by rw [atY]; exact edge.1
          have bound : Q i ≤ Z := (mono early).trans last_le
          simpa only [next, ite_eq_left early, ite_eq_right before] using bound
        · simp [next, early, before]
    have bottom := hammingWeight_mono (ParityReach.le prior)
    have step := edge.2.1
    have later : ¬ hammingWeight Z ≤ hammingWeight Y := by omega
    refine ⟨next, grows, by simpa only [next, ite_eq_left bottom] using atA,
      by simp [next, later], ?_⟩
    intro q low high
    by_cases early : q ≤ hammingWeight Y
    · simpa only [next, ite_eq_left early] using tracks q low early
    · have last : q = hammingWeight Z := by omega
      have value : next q = Z := ite_eq_right early
      exact ⟨by rw [value, last], by simpa only [value] using edge.2.2.2⟩

theorem averaged_rank_gap_of_parityReach {I : Type*} [Fintype I] {k : ℕ}
    (path : ParityReach f A B) (start : OnParity f A)
    (even : hammingWeight A % 2 = 0) (length : hammingWeight A+2*k = hammingWeight B+1)
    (F : I → (Fin n → Bool) → Bool) (R : I → (Fin n → Bool) → ℕ)
    (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (error : ∀ X, A ≤ X → X ≤ B → OnParity f X →
      (∑ j, if F j X = f X then 0 else mass j) ≤ ε) :
    (k : ℝ)*(1-2*ε) ≤ ∑ j, mass j*((R j B : ℝ)-(R j A : ℝ)) := by
  obtain ⟨Q, order, atA, atB, tracks⟩ := path.exists_weightTrack start
  let l (i : Fin k) := hammingWeight A+2*i.val
  let u (i : Fin k) := l i+1
  have lRoom (i : Fin k) : l i ≤ hammingWeight B := by have := i.isLt; dsimp [l]; omega
  have uRoom (i : Fin k) : u i ≤ hammingWeight B := by have := i.isLt; dsimp [l, u]; omega
  have fromA (q : ℕ) (low : hammingWeight A ≤ q) : A ≤ Q q := by
    simpa only [atA] using order low
  have toB (q : ℕ) (high : q ≤ hammingWeight B) : Q q ≤ B := by
    simpa only [atB] using order high
  have lies (q : ℕ) (low : hammingWeight A ≤ q) (high : q ≤ hammingWeight B) :
      (∑ j, if F j (Q q) = decide (q % 2 = 0) then 0 else mass j) ≤ ε := by
    obtain ⟨weight, on⟩ := tracks q low high
    have bit : f (Q q) = decide (q % 2 = 0) := by simpa only [OnParity, weight] using on
    simpa only [bit] using error (Q q) (fromA q low) (toB q high) on
  apply averaged_rank_gap_of_disjoint_drops A B path.le (Q ∘ l) (Q ∘ u)
    (fun i => fromA _ (by dsimp [l]; omega)) (fun i => order (by dsimp [u]; omega))
    (fun i => toB _ (uRoom i)) (fun {i j} before => order (by
      change i.val < j.val at before
      dsimp [u, l]
      omega)) F R mono drops mass nonneg total ε
  · intro i
    have yes : l i % 2 = 0 := by dsimp [l]; omega
    simpa only [Function.comp_apply, yes, decide_true] using
      lies (l i) (by dsimp [l]; omega) (lRoom i)
  · intro i
    have no : u i % 2 ≠ 0 := by dsimp [u, l]; omega
    simpa only [Function.comp_apply, no, decide_false] using
      lies (u i) (by dsimp [u, l]; omega) (uRoom i)

namespace CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {m p r s t : ℕ} {I : Type*} [Fintype I] {V W : PairVerifier m}

noncomputable def expectedCheckpointRank (p : ℕ) (C : I → Circuit) (mass : I → ℝ)
    (z : Fin m → Bool) : ℝ :=
  ∑ j, mass j*(notTranscriptRank (6*m+p) (C j) (pivotWord p z) : ℝ)

private theorem center_even (positive : 0 < m) (center : 3*m+1 = 2^r) :
    2^r % 2 = 0 := by
  cases r with
  | zero => simp at center; omega
  | succ r => rw [pow_succ]; omega

private theorem prefixParity_promised {z : Fin m → Bool} (free : ConflictFree V W z)
    {X : Fin (6*m+p) → Bool} (order : X ≤ pivotWord p z)
    (parity : OnParity (pairParity p V W) X) : CheckpointPromise p V W X := by
  have width := hammingWeight_mono order
  rw [pivotWord_weight] at width
  by_cases atLower : hammingWeight X = 2*m
  · right
    have oneHot := pairParity_oneHot p V W parity (by omega) (by omega)
    have same := (decodeData_eq_of_le order oneHot (pivot_data_oneHot p z)).trans (decodeData_pivot p z)
    rwa [same]
  · exact Or.inl ⟨atLower, by omega⟩

private theorem suffixParity_promised {z : Fin m → Bool} (free : ConflictFree V W z)
    {X : Fin (6*m+p) → Bool} (order : pivotWord p z ≤ X)
    (parity : OnParity (pairParity p V W) X) : CheckpointPromise p V W X := by
  have width := hammingWeight_mono order
  rw [pivotWord_weight] at width
  by_cases atUpper : hammingWeight X = 4*m
  · right
    have oneHot := pairParity_oneHot p V W parity (by omega) (by omega)
    have same := (decodeData_eq_of_le order (pivot_data_oneHot p z) oneHot).symm.trans (decodeData_pivot p z)
    rwa [same]
  · exact Or.inl ⟨by omega, atUpper⟩

/-- A left witness forces a lower bound on mean pivot rank, even if the
samples have different numbers of NOT gates. -/
theorem expected_checkpoint_rank_ge_of_left (V W : PairVerifier m)
    (positive : 0 < m) (center : 3*m+1 = 2^r) (z : Fin m → Bool)
    (free : ConflictFree V W z) (hasLeft : ∃ u, V z u = true)
    (C : I → Circuit) (fit : ∀ j, Admissible (6*m+1) s (C j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (pointError : ∀ X, CheckpointPromise 1 V W X →
      (∑ j, if (C j).eval (input X) = pairParity 1 V W X then 0 else mass j) ≤ ε) :
    ((2^r/2 : ℕ) : ℝ)*(1-2*ε) ≤ expectedCheckpointRank 1 C mass z := by
  let R := fun j : I => notTranscriptRank (6*m+1) (C j)
  have even := center_even positive center
  have path := (pairParity_prefix_iff 1 V W z positive).mpr hasLeft
  have bottomWeight : hammingWeight (fun _ : Fin (6*m+1) => false) = 0 := by simp [hammingWeight]
  have counted := averaged_rank_gap_of_parityReach (k := 2^r/2) path
    (pairParity_bottom 1 V W positive) (by simp only [bottomWeight])
    (by rw [bottomWeight, pivotWord_weight]; omega) (fun j X => (C j).eval (input X)) R
    (fun j => (notTranscriptRank_order (C j) (fit j)).1)
    (fun j => (notTranscriptRank_order (C j) (fit j)).2) mass nonneg total ε
    (fun X _ upper parity => pointError X (prefixParity_promised free upper parity))
  apply counted.trans
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (nonneg j)

/-- A right witness forces a complementary upper bound on mean pivot rank
for any common NOT budget t. -/
theorem expected_checkpoint_rank_le_of_right (V W : PairVerifier m)
    (positive : 0 < m) (center : 3*m+1 = 2^r) (z : Fin m → Bool)
    (free : ConflictFree V W z) (hasRight : ∃ v, W z v = true)
    (C : I → Circuit) (fit : ∀ j, Admissible (6*m+1) s (C j)) (nots : ∀ j, notCount (C j) ≤ t)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (pointError : ∀ X, CheckpointPromise 1 V W X →
      (∑ j, if (C j).eval (input X) = pairParity 1 V W X then 0 else mass j) ≤ ε) :
    expectedCheckpointRank 1 C mass z ≤ ((2^t-1 : ℕ) : ℝ)-((2^r/2 : ℕ) : ℝ)*(1-2*ε) := by
  let R := fun j : I => notTranscriptRank (6*m+1) (C j)
  have even := center_even positive center
  have path := (pairParity_suffix_iff 1 V W z positive).mpr hasRight
  have topWeight : hammingWeight (fun _ : Fin (6*m+1) => true) = 6*m+1 := by simp [hammingWeight]
  obtain ⟨Y, weight, parity, head, tail⟩ := path.exists_at_weight (k := 3*m+1)
    (by rw [pivotWord_weight]; omega) (by rw [topWeight]; omega) (pairParity_pivot 1 V W z positive)
  have counted := averaged_rank_gap_of_parityReach (k := 2^r/2) tail parity
    (by rw [weight, center]; exact even) (by rw [weight, topWeight]; omega)
    (fun j X => (C j).eval (input X)) R
    (fun j => (notTranscriptRank_order (C j) (fit j)).1)
    (fun j => (notTranscriptRank_order (C j) (fit j)).2) mass nonneg total ε
    (fun X lower _ on => pointError X (suffixParity_promised free (head.le.trans lower) on))
  have capped : (∑ j, mass j*((R j (fun _ => true) : ℝ)-(R j Y : ℝ))) ≤
      ((2^t-1 : ℕ) : ℝ)-expectedCheckpointRank 1 C mass z := calc
    _ ≤ ∑ j, mass j*(((2^t-1 : ℕ) : ℝ)-(R j (pivotWord 1 z) : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      have high : R j (fun _ => true) < 2^t := (notTranscriptRank_lt (C j) _).trans_le
        (Nat.pow_le_pow_right (by decide) (nots j))
      have cap : (R j (fun _ => true) : ℝ) ≤ ((2^t-1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_pred_of_lt high
      have fromPivot : (R j (pivotWord 1 z) : ℝ) ≤ (R j Y : ℝ) := by
        exact_mod_cast (notTranscriptRank_order (C j) (fit j)).1 head.le
      exact mul_le_mul_of_nonneg_left (sub_le_sub cap fromPivot) (nonneg j)
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul,
        expectedCheckpointRank, R]
  linarith [counted.trans capped]

end CriticalPair
end PEqualNP.ResolutionCover.SliceComparator
