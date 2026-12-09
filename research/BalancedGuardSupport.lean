import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace PEqualNP.Research.BalancedGuardSupport

open scoped BigOperators

/-- A zero signed sum forces unit absolute weight on the positive support away from the pivot. -/
theorem one_le_support_weight {A : Type*} [DecidableEq A] (s : Finset A) (x₀ : A)
    (p w : A → ℝ) (mem : x₀ ∈ s) (positive : 0 < p x₀) (unitWeight : |w x₀| = 1)
    (nonnegative : ∀ x ∈ s, 0 ≤ p x) (maximum : ∀ x ∈ s, p x ≤ p x₀)
    (cancel : ∑ x ∈ s, p x * w x = 0) :
    1 ≤ ∑ x ∈ (s.erase x₀).filter (fun x => 0 < p x), |w x| := by
  have rest := Finset.sum_erase_add s (fun x => p x * w x) mem
  rw [cancel] at rest
  have restValue : (∑ x ∈ s.erase x₀, p x * w x) = -(p x₀ * w x₀) := by
    linarith only [rest]
  have restMagnitude : |∑ x ∈ s.erase x₀, p x * w x| = p x₀ := by
    rw [restValue, abs_neg, abs_mul, abs_of_pos positive, unitWeight, mul_one]
  have bound : p x₀ ≤ p x₀ * ∑ x ∈ (s.erase x₀).filter (fun x => 0 < p x), |w x| := by
    calc
      p x₀ = |∑ x ∈ s.erase x₀, p x * w x| := restMagnitude.symm
      _ ≤ ∑ x ∈ s.erase x₀, |p x * w x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x hx
        have inS := (Finset.mem_erase.mp hx).2
        rw [abs_mul, abs_of_nonneg (nonnegative x inS)]
        split_ifs with hp
        · exact mul_le_mul_of_nonneg_right (maximum x inS) (abs_nonneg _)
        · rw [le_antisymm (le_of_not_gt hp) (nonnegative x inS), zero_mul, mul_zero]
  exact (mul_le_mul_iff_of_pos_left positive).mp (by simpa only [mul_one] using bound)

variable {I : Type*} [DecidableEq I]

/-- A cube point is the set of coordinates whose value is one. -/
def sign (x : Finset I) : ℝ := (-1 : ℝ) ^ x.card

def monomial (s x : Finset I) : ℝ := if s ⊆ x then 1 else 0

def SupportedOn (s : Finset I) (f : Finset I → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, i ∈ x ↔ i ∈ y) → f x = f y

private def toggle (i : I) (x : Finset I) : Finset I :=
  if i ∈ x then x.erase i else insert i x

private theorem toggle_involutive (i : I) : Function.Involutive (toggle i) := by
  intro x
  by_cases hx : i ∈ x
  · simp [toggle, hx, Finset.insert_erase hx]
  · simp [toggle, hx, Finset.erase_insert hx]

private theorem sign_toggle (i : I) (x : Finset I) : sign (toggle i x) = -sign x := by
  by_cases hx : i ∈ x
  · simp only [toggle, ite_eq_left hx, sign]
    have hc : x.card = (x.erase i).card + 1 := by
      rw [Finset.card_erase_of_mem hx]
      have hp := Finset.card_pos.mpr (show x.Nonempty from ⟨i, hx⟩)
      omega
    rw [hc, pow_succ]
    ring
  · simp [toggle, hx, sign, Finset.card_insert_of_notMem hx, pow_succ]

private theorem mem_toggle_of_ne {i j : I} (diff : j ≠ i) (x : Finset I) :
    j ∈ toggle i x ↔ j ∈ x := by
  by_cases hx : i ∈ x <;> simp [toggle, hx, diff]

theorem monomial_supported (s : Finset I) : SupportedOn s (monomial s) := by
  intro x y agree
  have subset : s ⊆ x ↔ s ⊆ y :=
    ⟨fun h _ hi => (agree _ hi).mp (h hi), fun h _ hi => (agree _ hi).mpr (h hi)⟩
  simp [monomial, subset]

variable [Fintype I]

/-- Pairing cube points across an unused coordinate cancels their signed sum. -/
theorem alternating_sum_zero_of_small_support (s : Finset I) (f : Finset I → ℝ)
    (size : s.card < Fintype.card I) (depends : SupportedOn s f) :
    ∑ x : Finset I, sign x * f x = 0 := by
  obtain ⟨i, outside⟩ : ∃ i, i ∉ s := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h, Finset.card_univ] at size
    exact lt_irrefl _ size
  have fixed (x : Finset I) : f (toggle i x) = f x := by
    apply depends
    intro j hj
    apply mem_toggle_of_ne
    intro he
    subst j
    exact outside hj
  let e : Finset I ≃ Finset I := (toggle_involutive i).toPerm (toggle i)
  have rearranged := e.sum_comp (fun x => sign x * f x)
  change (∑ x : Finset I, sign (toggle i x) * f (toggle i x)) = _ at rearranged
  simp_rw [sign_toggle, fixed, neg_mul, Finset.sum_neg_distrib] at rearranged
  linarith only [rearranged]

/-- Each term of the product omits a coordinate when the total size bound is strict. -/
theorem alternating_sum_mul_expansions_zero {A B : Type*}
    (P : Finset A) (W : Finset B) (p w : Finset I → ℝ)
    (pTerm : A → Finset I → ℝ) (wTerm : B → Finset I → ℝ)
    (pSupport : A → Finset I) (wSupport : B → Finset I)
    (pExpansion : ∀ x, p x = ∑ i ∈ P, pTerm i x)
    (wExpansion : ∀ x, w x = ∑ j ∈ W, wTerm j x)
    (pLocal : ∀ i ∈ P, SupportedOn (pSupport i) (pTerm i))
    (wLocal : ∀ j ∈ W, SupportedOn (wSupport j) (wTerm j))
    (degree : ∀ i ∈ P, ∀ j ∈ W, (pSupport i).card + (wSupport j).card < Fintype.card I) :
    ∑ x : Finset I, sign x * (p x * w x) = 0 := by
  calc
    _ = ∑ x : Finset I, ∑ i ∈ P, ∑ j ∈ W, sign x * (pTerm i x * wTerm j x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pExpansion x, wExpansion x, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i ∈ P, ∑ j ∈ W, ∑ x : Finset I, sign x * (pTerm i x * wTerm j x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      apply alternating_sum_zero_of_small_support (pSupport i ∪ wSupport j)
      · exact (Finset.card_union_le _ _).trans_lt (degree i hi j hj)
      · intro x y agree
        have h₁ := pLocal i hi x y (fun z hz => agree z (Finset.mem_union_left _ hz))
        have h₂ := wLocal j hj x y (fun z hz => agree z (Finset.mem_union_right _ hz))
        change pTerm i x * wTerm j x = pTerm i y * wTerm j y
        rw [h₁, h₂]

/-- In particular, any explicit multilinear expansion of degree below the cube dimension cancels. -/
theorem alternating_sum_multilinear_zero {A : Type*} (terms : Finset A) (f : Finset I → ℝ)
    (coeff : A → ℝ) (support : A → Finset I)
    (expansion : ∀ x, f x = ∑ i ∈ terms, coeff i * monomial (support i) x)
    (degree : ∀ i ∈ terms, (support i).card < Fintype.card I) :
    ∑ x : Finset I, sign x * f x = 0 := by
  simp_rw [expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  apply alternating_sum_zero_of_small_support (support i) _ (degree i hi)
  intro x y agree
  exact congrArg (fun t => coeff i * t) (monomial_supported (support i) x y agree)

/-- The signed polynomial before taking absolute values in the sampler law. -/
noncomputable def centeredPower (degree : ℕ) (x : Finset I) : ℝ :=
  (1 - 2 * (x.card : ℝ) / (Fintype.card I : ℝ)) ^ degree

private noncomputable def centeredAtom (x : Finset I) : Option I → ℝ
  | none => 1
  | some i => -(2 / (Fintype.card I : ℝ)) * (if i ∈ x then 1 else 0)

private theorem sum_centeredAtom (x : Finset I) :
    ∑ i : Option I, centeredAtom x i = 1 - 2 * (x.card : ℝ) / (Fintype.card I : ℝ) := by
  have weight : (∑ i : I, if i ∈ x then (1 : ℝ) else 0) = x.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  rw [Fintype.sum_option]
  change 1 + ∑ i : I, -(2 / (Fintype.card I : ℝ)) * (if i ∈ x then 1 else 0) = _
  rw [← Finset.mul_sum, weight]
  ring

private def wordSupport {k : ℕ} (word : Fin k → Option I) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∃ j, word j = some i

private theorem wordSupport_card {k : ℕ} (word : Fin k → Option I) :
    (wordSupport word).card ≤ k := by
  classical
  have sub : (wordSupport word).image some ⊆ Finset.univ.image word := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  calc
    (wordSupport word).card = ((wordSupport word).image some).card :=
      (Finset.card_image_of_injective _ (Option.some_injective I)).symm
    _ ≤ (Finset.univ.image word).card := Finset.card_le_card sub
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

private theorem centered_word_supported {k : ℕ} (word : Fin k → Option I) :
    SupportedOn (wordSupport word) (fun x => ∏ j, centeredAtom x (word j)) := by
  classical
  intro x y agree
  apply Finset.prod_congr rfl
  intro j _
  cases hw : word j with
  | none => simp [centeredAtom]
  | some i =>
      have hi : i ∈ wordSupport word := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hw⟩
      simp [centeredAtom, agree i hi]

/-- The centered weight bound for a degree-at-most-`b-c` guard on a `b`-dimensional cube. -/
theorem centered_guard_support_weight {A : Type*} (c : ℕ) (terms : Finset A)
    (p : Finset I → ℝ) (coeff : A → ℝ) (support : A → Finset I)
    (cPositive : 0 < c) (cBound : c ≤ Fintype.card I)
    (expansion : ∀ x, p x = ∑ i ∈ terms, coeff i * monomial (support i) x)
    (degree : ∀ i ∈ terms, (support i).card ≤ Fintype.card I - c)
    (positive : 0 < p ∅) (nonnegative : ∀ x, 0 ≤ p x) (maximum : ∀ x, p x ≤ p ∅) :
    1 ≤ ∑ x ∈ (Finset.univ.erase ∅).filter (fun x => 0 < p x), |centeredPower (c - 1) x| := by
  classical
  have cancel := alternating_sum_mul_expansions_zero terms
    (Finset.univ : Finset (Fin (c - 1) → Option I)) p (centeredPower (c - 1))
    (fun i x => coeff i * monomial (support i) x)
    (fun word x => ∏ j, centeredAtom x (word j)) support wordSupport expansion
    (fun x => by rw [centeredPower, ← sum_centeredAtom x, Fintype.sum_pow])
    (fun i _ x y agree => congrArg (fun z => coeff i * z) (monomial_supported (support i) x y agree))
    (fun word _ => centered_word_supported word)
    (fun i hi word _ => by have := degree i hi; have := wordSupport_card word; omega)
  have cancel' : ∑ x : Finset I, p x * (sign x * centeredPower (c - 1) x) = 0 := by
    simpa only [mul_comm (p _), mul_assoc] using cancel
  have bound := one_le_support_weight (Finset.univ : Finset (Finset I)) ∅ p
    (fun x => sign x * centeredPower (c - 1) x) (Finset.mem_univ _) positive
    (by simp [sign, centeredPower]) (fun x _ => nonnegative x) (fun x _ => maximum x) cancel'
  simpa only [abs_mul, sign, abs_pow, abs_neg, abs_one, one_pow, one_mul] using bound

/-- The same bound for the normalized law on nonzero cube patterns. -/
theorem normalized_centered_guard_support_mass {A : Type*} (c : ℕ) (terms : Finset A)
    (p : Finset I → ℝ) (coeff : A → ℝ) (support : A → Finset I)
    (cPositive : 0 < c) (cBound : c ≤ Fintype.card I)
    (expansion : ∀ x, p x = ∑ i ∈ terms, coeff i * monomial (support i) x)
    (degree : ∀ i ∈ terms, (support i).card ≤ Fintype.card I - c)
    (positive : 0 < p ∅) (nonnegative : ∀ x, 0 ≤ p x) (maximum : ∀ x, p x ≤ p ∅) :
    let Z := ∑ x ∈ Finset.univ.erase (∅ : Finset I), |centeredPower (c - 1) x|
    0 < Z ∧ 1 / Z ≤
      (∑ x ∈ (Finset.univ.erase ∅).filter (fun x => 0 < p x), |centeredPower (c - 1) x|) / Z := by
  let U : Finset (Finset I) := Finset.univ.erase ∅
  let w : Finset I → ℝ := fun x => |centeredPower (c - 1) x|
  have bound := centered_guard_support_weight c terms p coeff support cPositive cBound
    expansion degree positive nonnegative maximum
  have normBound : (∑ x ∈ U.filter (fun x => 0 < p x), w x) ≤ ∑ x ∈ U, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => abs_nonneg _)
  have normPos : 0 < ∑ x ∈ U, w x := zero_lt_one.trans_le (bound.trans normBound)
  exact ⟨normPos, div_le_div_of_nonneg_right bound normPos.le⟩

end PEqualNP.Research.BalancedGuardSupport

#print axioms PEqualNP.Research.BalancedGuardSupport.one_le_support_weight
#print axioms PEqualNP.Research.BalancedGuardSupport.alternating_sum_multilinear_zero
#print axioms PEqualNP.Research.BalancedGuardSupport.alternating_sum_mul_expansions_zero
#print axioms PEqualNP.Research.BalancedGuardSupport.centered_guard_support_weight
#print axioms PEqualNP.Research.BalancedGuardSupport.normalized_centered_guard_support_mass
