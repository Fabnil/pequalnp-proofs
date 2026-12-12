import Mathlib

open Finset

namespace MaskedDifferences

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- XOR translation by the indicator vector of the finite set A. -/
def flip (A : Finset ι) (x : ι → Bool) : ι → Bool :=
  fun i ↦ if i ∈ A then !(x i) else x i

def mono (U : Finset ι) (x : ι → Bool) : R :=
  ∏ i ∈ U, if x i then 1 else 0

def eval (terms : Finset (Finset ι)) (c : Finset ι → R) (x : ι → Bool) : R :=
  ∑ U ∈ terms, c U * mono U x

def phase (S : Finset ι) (x : ι → Bool) : R :=
  ∏ i ∈ S, if x i then -1 else 1

/-- Mixed difference along S, evaluated at a Boolean basepoint x. -/
def mixed (S : Finset ι) (f : (ι → Bool) → R) (x : ι → Bool) : R :=
  ∑ T ∈ S.powerset, (∏ i ∈ S, if i ∈ T then (1 : R) else -1) * f (flip T x)

/-- The coefficient of the multilinear extension, via the mixed difference at zero. -/
def coeff (S : Finset ι) (f : (ι → Bool) → R) : R :=
  mixed S f (fun _ ↦ false)

def deltas : List (Finset ι) → ((ι → Bool) → R) → (ι → Bool) → R
  | [], f => f
  | A :: As, f => fun x ↦ deltas As f (flip A x) - deltas As f x

theorem mono_flip (U A : Finset ι) (x : ι → Bool) :
    mono (R := R) U (flip A x) =
      ∏ i ∈ U, if i ∈ A then 1 - (if x i then 1 else 0) else if x i then 1 else 0 := by
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ A <;> cases hx : x i <;> simp [flip, h, hx]

theorem flip_comm (A T : Finset ι) (x : ι → Bool) :
    flip A (flip T x) = flip T (flip A x) := by
  funext i
  by_cases h : i ∈ A <;> by_cases g : i ∈ T <;> simp [flip, h, g]

theorem phase_flip (S A : Finset ι) (x : ι → Bool) :
    phase (R := R) S (flip A x) = (-1 : R) ^ (A ∩ S).card * phase S x := by
  have h : (A ∩ S) = S.filter (· ∈ A) := by ext; simp [and_comm]
  unfold phase
  rw [h, ← prod_const, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases g : i ∈ A <;> cases hx : x i <;> simp [flip, g, hx]

theorem mixed_mono_self (S : Finset ι) (x : ι → Bool) :
    mixed S (mono (R := R) S) x = phase S x := by
  let T := S.filter (fun i ↦ x i = false)
  unfold mixed
  rw [sum_eq_single_of_mem T (mem_powerset.mpr (filter_subset _ _))]
  · have hm : mono (R := R) S (flip T x) = 1 := by
      apply prod_eq_one
      intro i hi
      cases hx : x i <;> simp [flip, T, hi, hx]
    rw [hm, mul_one]
    apply prod_congr rfl
    intro i hi
    cases hx : x i <;> simp [T, hi, hx]
  · intro U hU hne
    have h : ∃ i ∈ S, flip U x i = false := by
      by_contra! h
      apply hne
      ext i
      by_cases hi : i ∈ S
      · have hx := h i hi
        by_cases hu : i ∈ U <;> cases hg : x i <;> simp [flip, T, hi, hu, hg] at *
      · have hu : i ∉ U := fun hu ↦ hi (mem_powerset.mp hU hu)
        simp [T, hi, hu]
    obtain ⟨i, hi, hg⟩ := h
    rw [show mono (R := R) S (flip U x) = 0 from prod_eq_zero hi (by simp [hg]), mul_zero]

theorem mixed_mono_missing (S U : Finset ι) (x : ι → Bool) {i : ι}
    (hi : i ∈ S) (hu : i ∉ U) :
    mixed S (mono (R := R) U) x = 0 := by
  unfold mixed
  nth_rw 1 [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i S), ← sum_add_distrib]
  apply sum_eq_zero
  intro T hT
  have h : i ∉ T := notMem_of_mem_powerset_of_notMem hT (notMem_erase i S)
  have hm : mono (R := R) U (flip (insert i T) x) = mono U (flip T x) := by
    apply prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun he ↦ hu (he ▸ hj)
    simp [flip, hji]
  have hw : (∏ j ∈ S.erase i, if j ∈ insert i T then (1 : R) else -1) =
      ∏ j ∈ S.erase i, if j ∈ T then (1 : R) else -1 := by
    apply prod_congr rfl
    intro j hj
    simp [ne_of_mem_erase hj]
  rw [hm, ← prod_erase_mul S _ hi, ← prod_erase_mul S _ hi, hw]
  simp [h]

/-- It suffices for S to have no strict superset in the support.
The support need not contain S. -/
theorem mixed_eval_maximal (S : Finset ι) (terms : Finset (Finset ι)) (c : Finset ι → R)
    (maximal : ∀ U ∈ terms, S ⊆ U → U = S) (x : ι → Bool) :
    mixed S (eval terms c) x = phase S x * (if S ∈ terms then c S else 0) := by
  have swap : mixed S (eval terms c) x =
      ∑ U ∈ terms, c U * mixed S (mono U) x := by
    unfold mixed eval
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    apply sum_congr rfl
    intro T _
    exact mul_left_comm _ _ _
  have other : ∀ U ∈ terms, U ≠ S → c U * mixed S (mono U) x = 0 := by
    intro U hu hne
    obtain ⟨i, hi, hiu⟩ := not_subset.mp (show ¬S ⊆ U from fun h ↦ hne (maximal U hu h))
    rw [mixed_mono_missing S U x hi hiu, mul_zero]
  rw [swap]
  by_cases hs : S ∈ terms
  · rw [sum_eq_single_of_mem S hs other, mixed_mono_self, ite_eq_left hs, mul_comm]
  · rw [ite_eq_right hs, mul_zero]
    exact sum_eq_zero fun U hu ↦ other U hu (fun he ↦ hs (he ▸ hu))

theorem mixed_eval_top (S : Finset ι) (terms : Finset (Finset ι)) (c : Finset ι → R)
    (degree : ∀ U ∈ terms, U.card ≤ S.card) (x : ι → Bool) :
    mixed S (eval terms c) x = phase S x * (if S ∈ terms then c S else 0) :=
  mixed_eval_maximal S terms c
    (fun U hu h ↦ (eq_of_subset_of_card_le h (degree U hu)).symm) x

theorem mixed_shift (S A : Finset ι) (f : (ι → Bool) → R) (x : ι → Bool) :
    mixed S (fun y ↦ f (flip A y)) x = mixed S f (flip A x) := by
  unfold mixed
  apply sum_congr rfl
  intro T _
  simp only [flip_comm A T]

theorem coeff_eval (S : Finset ι) (terms : Finset (Finset ι)) (c : Finset ι → R)
    (degree : ∀ U ∈ terms, U.card ≤ S.card) :
    coeff S (eval terms c) = if S ∈ terms then c S else 0 := by
  rw [coeff, mixed_eval_top S terms c degree]
  simp [phase]

theorem coeff_shift (S A : Finset ι) (terms : Finset (Finset ι)) (c : Finset ι → R)
    (degree : ∀ U ∈ terms, U.card ≤ S.card) :
    coeff S (fun x ↦ eval terms c (flip A x)) =
      (-1 : R) ^ (A ∩ S).card * coeff S (eval terms c) := by
  rw [coeff, mixed_shift, mixed_eval_top S terms c degree, phase_flip,
    coeff_eval S terms c degree]
  simp [phase]

theorem mixed_step (S A : Finset ι) (f : (ι → Bool) → R) (x : ι → Bool) :
    mixed S (fun y ↦ f (flip A y) - f y) x = mixed S f (flip A x) - mixed S f x := by
  rw [← mixed_shift S A f]
  simp only [mixed, mul_sub, sum_sub_distrib]

/-- A difference is translated value minus original value. No distinctness
or independence assumption on the masks is required. -/
theorem mixed_deltas (S : Finset ι) (f : (ι → Bool) → R) (b : R)
    (top : ∀ y, mixed S f y = phase S y * b)
    (As : List (Finset ι)) (x : ι → Bool) :
    mixed S (deltas As f) x =
      if ∀ A ∈ As, Odd (A ∩ S).card then
        (-2 : R) ^ As.length * (phase S x * b) else 0 := by
  induction As generalizing x with
  | nil => simp [deltas, top]
  | cons A As ih =>
    rw [deltas, mixed_step, ih, ih, phase_flip]
    by_cases h : Odd (A ∩ S).card
    · rw [h.neg_one_pow]
      simp [h, pow_succ]
      split <;> ring
    · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]
      simp [h]

theorem coeff_deltas (S : Finset ι) (terms : Finset (Finset ι)) (c : Finset ι → R)
    (degree : ∀ U ∈ terms, U.card ≤ S.card) (As : List (Finset ι)) :
    coeff S (deltas As (eval terms c)) =
      if ∀ A ∈ As, Odd (A ∩ S).card then
        (-2 : R) ^ As.length * coeff S (eval terms c) else 0 := by
  rw [coeff, mixed_deltas S _ _ (mixed_eval_top S terms c degree), coeff_eval S terms c degree]
  simp [phase]

end MaskedDifferences
