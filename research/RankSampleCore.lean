import Mathlib

namespace RankSampleCore

/-- Pair scores of clipped windows are bounded on both sides whenever their
common intersection has large width. The anchor is the initial state interval. -/
theorem window_scores_iff {I : Type*} (base : I) (lo hi : I → ℤ)
    (N H : ℤ) (loBase : lo base = 0) (hiBase : hi base = N)
    (width : ∀ i, hi i - lo i ≤ N) :
    (∀ i j, lo i + (N - H) ≤ hi j) ↔
      ∀ i j, -2 * H ≤ N + lo i - hi j ∧ N + lo i - hi j ≤ H := by
  constructor
  · intro overlap i j
    have upperLo (k : I) : lo k ≤ H := by
      have h := overlap k base
      omega
    have lowerHi (k : I) : N - H ≤ hi k := by
      have h := overlap base k
      omega
    have wi := width i
    have wj := width j
    have hi := lowerHi i
    have hj := upperLo j
    have h := overlap i j
    omega
  · intro scores i j
    have h := (scores i j).2
    omega

/-- A bounded second moment of the granular coefficients limits their support. -/
theorem granular_support_bound {I : Type*} (S : Finset I) (a : I → ℤ) (K : ℤ)
    (budget : ∑ i ∈ S, (a i)^2 ≤ K) :
    ((S.filter fun i => a i ≠ 0).card : ℤ) ≤ K := by
  classical
  calc
    ((S.filter fun i => a i ≠ 0).card : ℤ)
        = ∑ _i ∈ S.filter (fun i => a i ≠ 0), (1 : ℤ) := by simp
    _ ≤ ∑ i ∈ S.filter (fun i => a i ≠ 0), (a i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have nz := (Finset.mem_filter.mp hi).2
      have pos : 0 < (a i)^2 := sq_pos_of_ne_zero nz
      omega
    _ ≤ ∑ i ∈ S, (a i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => sq_nonneg (a i))
    _ ≤ K := budget

/-- Testing the Boolean points of weight at most d determines a multilinear
polynomial of degree at most d. The coefficient basis is the monomial basis. -/
theorem zero_coefficients_of_low_weight_tests {I R : Type*} [AddCommMonoid R]
    (a : Finset I → R) (d : ℕ)
    (degree : ∀ A : Finset I, d < A.card → a A = 0)
    (tests : ∀ A : Finset I, A.card ≤ d → ∑ B ∈ A.powerset, a B = 0) :
    ∀ A : Finset I, a A = 0 := by
  classical
  have coeff (k : ℕ) : ∀ A : Finset I, A.card = k → a A = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro A size
      by_cases large : d < A.card
      · exact degree A large
      have eq : (∑ B ∈ A.powerset, a B) = a A := by
        refine Finset.sum_eq_single A ?_ (by simp)
        intro B member diff
        have strict : B ⊂ A := (Finset.ssubset_iff_subset_ne).2
          ⟨Finset.mem_powerset.mp member, diff⟩
        exact ih B.card (size ▸ Finset.card_lt_card strict) B rfl
      exact eq.symm.trans (tests A (Nat.le_of_not_gt large))
  intro A
  exact coeff A.card A rfl

open MvPolynomial

private theorem monomial_value {I : Type*} [DecidableEq I] (A : Finset I) (m : I →₀ ℕ) :
    (∏ i ∈ m.support, (if i ∈ A then (1 : ℤ) else 0)^m i) =
      if m.support ⊆ A then 1 else 0 := by
  split_ifs with inside
  · apply Finset.prod_eq_one
    intro i hi
    simp [inside hi]
  · obtain ⟨i, hi, outside⟩ := Finset.not_subset.mp inside
    apply Finset.prod_eq_zero hi
    have ne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    simp [outside, ne]

theorem zero_eval_of_low_weight_tests {I : Type*} [DecidableEq I]
    (p : MvPolynomial I ℤ) (d : ℕ) (degree : p.totalDegree ≤ d)
    (tested : ∀ A : Finset I, A.card ≤ d →
      eval (fun i => if i ∈ A then 1 else 0) p = 0) :
    ∀ A : Finset I, eval (fun i => if i ∈ A then 1 else 0) p = 0 := by
  classical
  let collapsed (B : Finset I) :=
    ∑ m ∈ p.support, if m.support = B then p.coeff m else 0
  have degree' (B : Finset I) (large : d < B.card) : collapsed B = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have cardBound : m.support.card ≤ m.sum (fun _ e => e) := by
      calc
        m.support.card = ∑ _i ∈ m.support, (1 : ℕ) := by simp
        _ ≤ m.sum (fun _ e => e) := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have h := (cardBound.trans (le_totalDegree hm)).trans degree
    have diff : m.support ≠ B := fun eq => by rw [eq] at h; omega
    simp [diff]
  have representation (A : Finset I) :
      eval (fun i => if i ∈ A then 1 else 0) p = ∑ B ∈ A.powerset, collapsed B := by
    simp only [eval_eq, monomial_value, collapsed]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases inside : m.support ⊆ A
    · rw [ite_eq_left inside, mul_one]
      symm
      calc
        (∑ B ∈ A.powerset, if m.support = B then p.coeff m else 0) =
            (if m.support = m.support then p.coeff m else 0) := by
          refine Finset.sum_eq_single m.support ?_ ?_
          · intro B _ different
            simp [Ne.symm different]
          · intro absent
            exact (absent (Finset.mem_powerset.mpr inside)).elim
        _ = p.coeff m := by simp
    · rw [ite_eq_right inside, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro B hb
      have diff : m.support ≠ B := fun eq => inside (eq ▸ Finset.mem_powerset.mp hb)
      simp [diff]
  have zero := zero_coefficients_of_low_weight_tests collapsed d degree'
    (fun A hA => (representation A).symm.trans (tested A hA))
  intro A
  rw [representation A]
  simp [zero]

/-- A finite value-set promise is determined by small Hamming weight tests. -/
theorem finite_range_of_low_weight_tests {I : Type*} [DecidableEq I]
    (p : MvPolynomial I ℤ) (values : Finset ℤ)
    (tested : ∀ A : Finset I, A.card ≤ p.totalDegree * values.card →
      eval (fun i => if i ∈ A then 1 else 0) p ∈ values) :
    ∀ A : Finset I, eval (fun i => if i ∈ A then 1 else 0) p ∈ values := by
  classical
  let q := ∏ a ∈ values, (p - C a)
  have degreeQ : q.totalDegree ≤ p.totalDegree * values.card := by
    calc
      q.totalDegree ≤ ∑ a ∈ values, (p - C a).totalDegree :=
        totalDegree_finsetProd values (fun a : ℤ => p - C a)
      _ ≤ ∑ _a ∈ values, p.totalDegree := by
        apply Finset.sum_le_sum
        intro a _
        exact totalDegree_sub_C_le p a
      _ = p.totalDegree * values.card := by simp [Nat.mul_comm]
  have evaluates (A : Finset I) :
      eval (fun i => if i ∈ A then 1 else 0) q =
        ∏ a ∈ values, (eval (fun i => if i ∈ A then 1 else 0) p - a) := by
    simp [q]
  have zero := zero_eval_of_low_weight_tests q _ degreeQ (fun A small => by
    rw [evaluates A]
    exact Finset.prod_eq_zero (i := eval (fun i => if i ∈ A then 1 else 0) p)
      (tested A small) (sub_self _))
  intro A
  have h := (evaluates A).symm.trans (zero A)
  obtain ⟨a, member, diff⟩ := Finset.prod_eq_zero_iff.mp h
  rwa [sub_eq_zero.mp diff]

end RankSampleCore
