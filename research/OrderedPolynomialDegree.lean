import Mathlib

namespace PEqualNP.Research.OrderedPolynomialDegree

open Finset Polynomial
open scoped BigOperators

private def positiveStep (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if f i < f (i + 1) then 1 else 0

private def badStep (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if f (i + 1) = f i + 1 then 0 else 1

private theorem card_image_prefix (f : ℕ → ℕ) (n : ℕ)
    (mono : ∀ i j, i ≤ j → j ≤ n → f i ≤ f j) :
    ((range (n + 1)).image f).card = 1 + ∑ i ∈ range n, positiveStep f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun i j hij hj => mono i j hij (by omega))
    rw [range_add_one (n := n + 1), image_insert, sum_range_succ]
    by_cases h : f n < f (n + 1)
    · have hnew : f (n + 1) ∉ (range (n + 1)).image f := by
        intro hmem
        obtain ⟨i, hi, hfi⟩ := mem_image.mp hmem
        have hi' : i ≤ n := by have := mem_range.mp hi; omega
        have := mono i n hi' (by omega)
        omega
      rw [card_insert_of_notMem hnew, hprev]
      simp [positiveStep, h, Nat.add_assoc]
    · have hs : f (n + 1) = f n := by have := mono n (n + 1) (by omega) (by omega); omega
      have hm : f (n + 1) ∈ (range (n + 1)).image f := by
        exact mem_image.mpr ⟨n, mem_range.mpr (by omega), hs.symm⟩
      rw [insert_eq_of_mem hm, hprev]
      simp [positiveStep, h]

private theorem sum_slopes (f : ℕ → ℕ) (n : ℕ)
    (mono : ∀ i j, i ≤ j → j ≤ n → f i ≤ f j) :
    (∑ i ∈ range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih (fun i j hij hj => mono i j hij (by omega))]
    have h0 := mono 0 n (by omega) (by omega)
    have hn := mono n (n + 1) (by omega) (by omega)
    omega

/-- At most twice the rank defect adjacent edges have image length other than one. -/
theorem card_nonunit_steps_le (f : ℕ → ℕ) (n : ℕ)
    (mono : ∀ i j, i ≤ j → j ≤ n → f i ≤ f j)
    (bound : ∀ i ≤ n, f i ≤ n) :
    ((range n).filter fun i => f (i + 1) ≠ f i + 1).card ≤
      2 * (n + 1 - ((range (n + 1)).image f).card) := by
  classical
  have hp (i : ℕ) (hi : i ∈ range n) :
      badStep f i + 2 * positiveStep f i ≤ 1 + (f (i + 1) - f i) := by
    have hn : i + 1 ≤ n := by have := mem_range.mp hi; omega
    have hs := mono i (i + 1) (by omega) hn
    unfold badStep positiveStep
    split <;> split <;> omega
  have hsum := sum_le_sum hp
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_slopes f n mono] at hsum
  have hb : (∑ i ∈ range n, badStep f i) =
      ((range n).filter fun i => f (i + 1) ≠ f i + 1).card := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases h : f (i + 1) = f i + 1 <;> simp [badStep, h]
  rw [hb] at hsum
  have hsum' :
      ((range n).filter fun i => f (i + 1) ≠ f i + 1).card +
        2 * (∑ i ∈ range n, positiveStep f i) ≤ n + (f n - f 0) := by
    simpa using hsum
  have hc := card_image_prefix f n mono
  have hn := bound n (le_refl n)
  omega

private theorem exists_nonunit_step (f : ℕ → ℕ) (n : ℕ)
    (bound : ∀ i ≤ n, f i ≤ n) (nonid : ∃ i ≤ n, f i ≠ i) :
    ∃ i < n, f (i + 1) ≠ f i + 1 := by
  by_contra! hall
  have formula (i : ℕ) (hi : i ≤ n) : f i = f 0 + i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hstep := hall i (by omega)
      rw [hstep, ih (by omega)]
      omega
  obtain ⟨i, hi, hne⟩ := nonid
  have hn := bound n (le_refl n)
  have hf0 := formula n (le_refl n)
  have hfi := formula i hi
  omega

section Polynomial

variable {K : Type*} [Field K]

private noncomputable def forwardUnitDifference (p : K[X]) : K[X] :=
  p.comp (X + C 1) - p - C 1

private theorem difference_degree_le (p : K[X]) :
    (forwardUnitDifference p).natDegree ≤ p.natDegree := by
  have hc : (p.comp (X + C 1 : K[X])).natDegree ≤ p.natDegree := by
    have h := natDegree_comp_le (p := p) (q := (X + C 1 : K[X]))
    rw [natDegree_X_add_C, mul_one] at h
    exact h
  unfold forwardUnitDifference
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le hc le_rfl)) (by simp))

private theorem difference_degree_lt (p : K[X]) (hp : 0 < p.natDegree)
    (hne : forwardUnitDifference p ≠ 0) :
    (forwardUnitDifference p).natDegree < p.natDegree := by
  have hcoeff : (forwardUnitDifference p).coeff p.natDegree = 0 := by
    have hc : (p.comp (X + C 1 : K[X])).coeff p.natDegree = p.leadingCoeff := by
      have h := coeff_comp_degree_mul_degree (p := p) (q := (X + C 1 : K[X]))
        (by rw [natDegree_X_add_C]; decide)
      rw [natDegree_X_add_C, leadingCoeff_X_add_C, one_pow, mul_one, mul_one] at h
      exact h
    simp only [forwardUnitDifference, coeff_sub, hc, coeff_natDegree,
      coeff_C, Nat.ne_of_gt hp, ite_false, sub_self]
  have hle := difference_degree_le p
  by_contra! hn
  have he : (forwardUnitDifference p).natDegree = p.natDegree := le_antisymm hle hn
  have hh := coeff_natDegree (p := forwardUnitDifference p)
  rw [he, hcoeff] at hh
  exact hne (leadingCoeff_eq_zero.mp hh.symm)

private theorem eval_difference (p : K[X]) (i : ℕ) :
    (forwardUnitDifference p).eval (i : K) =
      p.eval ((i + 1 : ℕ) : K) - p.eval (i : K) - 1 := by
  simp [forwardUnitDifference, eval_comp]

/-- Numerical state interpolation of a nonidentity ordered self-map needs
degree at least its width minus twice its absolute rank defect.
The cast hypothesis holds in characteristic zero and characteristic greater than the width. -/
theorem degree_ge_width_sub_twice_defect (f : ℕ → ℕ) (n H : ℕ) (p : K[X])
    (mono : ∀ i j, i ≤ j → j ≤ n → f i ≤ f j)
    (bound : ∀ i ≤ n, f i ≤ n)
    (nonid : ∃ i ≤ n, f i ≠ i)
    (cast_inj : ∀ i j : ℕ, i ≤ n + 1 → j ≤ n + 1 → (i : K) = (j : K) → i = j)
    (rep : ∀ i ≤ n, p.eval (i : K) = (f i : K))
    (defect : n + 1 - ((range (n + 1)).image f).card ≤ H) :
    n + 1 - 2 * H ≤ p.natDegree := by
  classical
  obtain ⟨i, hi, hbad⟩ := exists_nonunit_step f n bound nonid
  have hne : forwardUnitDifference p ≠ 0 := by
    intro hz
    have he := eval_difference p i
    rw [hz, eval_zero, rep (i + 1) (by omega), rep i (by omega)] at he
    apply hbad
    apply cast_inj (f (i + 1)) (f i + 1)
    · have := bound (i + 1) (by omega); omega
    · have := bound i (by omega); omega
    · push_cast
      linear_combination -he
  let good := (range n).filter fun i => f (i + 1) = f i + 1
  have hroots : (good.image (fun i : ℕ => (i : K))).val ⊆ (forwardUnitDifference p).roots := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_val.mp hx)
    have hjn := mem_range.mp (mem_filter.mp hj).1
    have hg := (mem_filter.mp hj).2
    apply (mem_roots hne).mpr
    rw [IsRoot.def, eval_difference, rep (j + 1) (by omega), rep j (by omega), hg]
    push_cast
    ring
  have hgood : good.card ≤ (forwardUnitDifference p).natDegree := by
    rw [← card_image_of_injOn (s := good) (f := fun i : ℕ => (i : K))]
    · exact card_le_degree_of_subset_roots hroots
    · intro a ha b hb hab
      have ha' := mem_range.mp (mem_filter.mp (show a ∈ good from ha)).1
      have hb' := mem_range.mp (mem_filter.mp (show b ∈ good from hb)).1
      exact cast_inj a b (by omega) (by omega) hab
  have hbadcount := card_nonunit_steps_le f n mono bound
  have hbalance : good.card + ((range n).filter fun i => f (i + 1) ≠ f i + 1).card = n := by
    unfold good
    simpa using card_filter_add_card_filter_not (s := range n) (fun i => f (i + 1) = f i + 1)
  by_cases hp : 0 < p.natDegree
  · have hstrict := difference_degree_lt p hp hne
    omega
  · have hp0 : p.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hp0] at rep
    have hconst (j : ℕ) (hj : j ≤ n) : f j = f 0 := by
      apply cast_inj (f j) (f 0)
      · have := bound j hj; omega
      · have := bound 0 (by omega); omega
      · have hleft : p.coeff 0 = (f j : K) := by simpa using rep j hj
        have hright : p.coeff 0 = (f 0 : K) := by simpa using rep 0 (by omega)
        exact hleft.symm.trans hright
    have hpositive (j : ℕ) (hj : j ∈ range n) : positiveStep f j = 0 := by
      have hjn := mem_range.mp hj
      simp [positiveStep, hconst j (by omega), hconst (j + 1) (by omega)]
    have hrank := card_image_prefix f n mono
    have hs : (∑ j ∈ range n, positiveStep f j) = 0 := sum_eq_zero hpositive
    rw [hs] at hrank
    omega

end Polynomial

end PEqualNP.Research.OrderedPolynomialDegree

#print axioms PEqualNP.Research.OrderedPolynomialDegree.card_nonunit_steps_le
#print axioms PEqualNP.Research.OrderedPolynomialDegree.degree_ge_width_sub_twice_defect
