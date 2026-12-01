import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

namespace PEqualNP.CircuitLowerBounds.AffineRankBonferroni

open scoped BigOperators

/-- Inclusion–exclusion truncated after all intersections of order at most 'last'. -/
def alternatingChooseTail (count last : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (last + 1), (-1 : ℤ) ^ j * (count.choose j : ℤ)

private theorem alternatingChooseTail_zero (last : ℕ) :
    alternatingChooseTail 0 last = 1 := by
  unfold alternatingChooseTail
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ different
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero different
    simp
  · simp

theorem alternatingChooseTail_succ (count last : ℕ) :
    alternatingChooseTail (count + 1) last =
      (-1 : ℤ) ^ last * (count.choose last : ℤ) := by
  induction last with
  | zero => simp [alternatingChooseTail]
  | succ last previous =>
      unfold alternatingChooseTail at *
      rw [Finset.sum_range_succ, previous, Nat.choose_succ_succ]
      push_cast
      simp only [pow_succ]
      ring

/-- The next factorial moment bounds the pointwise truncation error for NOR. -/
theorem abs_nor_sub_alternatingChooseTail_le (count last : ℕ) :
    |(if count = 0 then (1 : ℤ) else 0) - alternatingChooseTail count last| ≤
      (count.choose (last + 1) : ℤ) := by
  cases count with
  | zero => simp [alternatingChooseTail_zero]
  | succ count =>
      rw [ite_eq_right (Nat.succ_ne_zero _), zero_sub, abs_neg,
        alternatingChooseTail_succ, abs_mul, abs_neg_one_pow, one_mul,
        abs_of_nonneg (Int.natCast_nonneg _), Nat.choose_succ_succ]
      push_cast
      exact le_add_of_nonneg_right (Int.natCast_nonneg _)

variable {X ι : Type*}

/-- The number of failed tests at one input. -/
def failureCount (tests : Finset ι) (fails : ι → X → Bool) (x : X) : ℕ :=
  (tests.filter fun i => fails i x = true).card

/-- An indicator that every test in a selected subset fails. -/
noncomputable def intersectionIndicator (fails : ι → X → Bool) (sub : Finset ι) (x : X) : ℝ :=
  open Classical in if ∀ i ∈ sub, fails i x = true then 1 else 0

theorem choose_failureCount_eq_sum (tests : Finset ι) (fails : ι → X → Bool) (x : X)
    (level : ℕ) :
    ((failureCount tests fails x).choose level : ℝ) =
      ∑ sub ∈ tests.powersetCard level, intersectionIndicator fails sub x := by
  classical
  have selected :
      (tests.powersetCard level).filter (fun sub => ∀ i ∈ sub, fails i x = true) =
        (tests.filter fun i => fails i x = true).powersetCard level := by
    ext sub
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
    constructor
    · rintro ⟨⟨contained, size⟩, failed⟩
      exact ⟨fun i member => ⟨contained member, failed i member⟩, size⟩
    · rintro ⟨contained, size⟩
      exact ⟨⟨fun i member => (contained member).1, size⟩,
        fun i member => (contained member).2⟩
  unfold intersectionIndicator failureCount
  rw [← Finset.sum_filter, selected]
  simp [Finset.card_powersetCard]

/-- The conjunction passes at an input exactly when no test fails. -/
noncomputable def passIndicator (tests : Finset ι) (fails : ι → X → Bool) (x : X) : ℝ :=
  if failureCount tests fails x = 0 then 1 else 0

private theorem abs_signed_factorial_le (inputs : Finset X) (tests : Finset ι)
    (fails : ι → X → Bool) (weight : X → ℝ) (discrepancy : ℝ)
    (bound : ∀ sub ⊆ tests,
      |∑ x ∈ inputs, weight x * intersectionIndicator fails sub x| ≤ discrepancy)
    (level : ℕ) :
    |∑ x ∈ inputs, weight x * ((failureCount tests fails x).choose level : ℝ)| ≤
      (tests.card.choose level : ℝ) * discrepancy := by
  simp_rw [choose_failureCount_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ sub ∈ tests.powersetCard level,
        |∑ x ∈ inputs, weight x * intersectionIndicator fails sub x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _sub ∈ tests.powersetCard level, discrepancy := by
      refine Finset.sum_le_sum fun sub membership => bound sub ?_
      exact (Finset.mem_powersetCard.mp membership).1
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

/-- The signed mass of the passing inputs is at most the next factorial moment
plus the total discrepancy bound for lower-order intersections. -/
theorem abs_signed_pass_le (inputs : Finset X) (tests : Finset ι)
    (fails : ι → X → Bool) (weight : X → ℝ) (discrepancy : ℝ)
    (bound : ∀ sub ⊆ tests,
      |∑ x ∈ inputs, weight x * intersectionIndicator fails sub x| ≤ discrepancy)
    (last : ℕ) :
    |∑ x ∈ inputs, weight x * passIndicator tests fails x| ≤
      (∑ level ∈ Finset.range (last + 1), (tests.card.choose level : ℝ)) * discrepancy +
      ∑ x ∈ inputs, |weight x| * ((failureCount tests fails x).choose (last + 1) : ℝ) := by
  let approx (x : X) := (alternatingChooseTail (failureCount tests fails x) last : ℝ)
  have approximation (x : X) :
      |passIndicator tests fails x - approx x| ≤
        ((failureCount tests fails x).choose (last + 1) : ℝ) := by
    unfold passIndicator approx
    have error := abs_nor_sub_alternatingChooseTail_le (failureCount tests fails x) last
    have errorReal := (Int.cast_le (R := ℝ)).mpr error
    push_cast at errorReal
    simpa only [apply_ite] using errorReal
  have expand :
      (∑ x ∈ inputs, weight x * approx x) =
        ∑ level ∈ Finset.range (last + 1), (-1 : ℝ) ^ level *
          (∑ x ∈ inputs, weight x * ((failureCount tests fails x).choose level : ℝ)) := by
    dsimp only [approx, alternatingChooseTail]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro level _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have boundSeries :
      |∑ x ∈ inputs, weight x * approx x| ≤
        (∑ level ∈ Finset.range (last + 1), (tests.card.choose level : ℝ)) * discrepancy := by
    rw [expand, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun level _ => ?_)
    rw [abs_mul, abs_neg_one_pow, one_mul]
    exact abs_signed_factorial_le inputs tests fails weight discrepancy bound level
  have boundError :
      |∑ x ∈ inputs, weight x * (passIndicator tests fails x - approx x)| ≤
        ∑ x ∈ inputs, |weight x| * ((failureCount tests fails x).choose (last + 1) : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (approximation x) (abs_nonneg _)
  have split :
      (∑ x ∈ inputs, weight x * passIndicator tests fails x) =
        (∑ x ∈ inputs, weight x * approx x) +
        (∑ x ∈ inputs, weight x * (passIndicator tests fails x - approx x)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add boundSeries boundError)

end PEqualNP.CircuitLowerBounds.AffineRankBonferroni
