import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace PEqualNP.Research.SmallSupportInterpolation

open scoped BigOperators

variable {I R : Type*} [AddCommMonoid R]

/-- At the Boolean point with support `T`, exactly the monomials indexed by subsets of `T`
evaluate to one. -/
def eval (coeff : Finset I → R) (T : Finset I) : R :=
  ∑ S ∈ T.powerset, coeff S

/-- A multilinear polynomial of degree at most `k` is determined by its evaluations on
points of Hamming weight at most `k`. -/
theorem coefficients_zero_of_small_support_zero (k : ℕ) (coeff : Finset I → R)
    (degree : ∀ S, k < S.card → coeff S = 0)
    (small : ∀ T, T.card ≤ k → eval coeff T = 0) :
    ∀ S, coeff S = 0 := by
  intro T
  refine T.strongInductionOn ?_
  intro S ih
  by_cases hS : S.card ≤ k
  · have isolated : eval coeff S = coeff S := by
      unfold eval
      apply Finset.sum_eq_single_of_mem S (Finset.mem_powerset_self S)
      intro U hU different
      exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hU, different⟩)
    exact isolated.symm.trans (small S hS)
  · exact degree S (lt_of_not_ge hS)

theorem eval_zero_of_small_support_zero (k : ℕ) (coeff : Finset I → R)
    (degree : ∀ S, k < S.card → coeff S = 0)
    (small : ∀ T, T.card ≤ k → eval coeff T = 0) :
    ∀ T, eval coeff T = 0 := by
  intro T
  unfold eval
  simp [coefficients_zero_of_small_support_zero k coeff degree small]

section LocalTerms

variable {G : Type*} [AddCommGroup G] [DecidableEq I]

private noncomputable def interpolationCoeff (f : Finset I → G) (S : Finset I) : G := by
  classical
  exact S.strongInductionOn (fun S ih =>
    f S - ∑ T ∈ S.powerset.erase S, if ht : T ⊂ S then ih T ht else 0)

private theorem interpolationCoeff_eq (f : Finset I → G) (S : Finset I) :
    interpolationCoeff f S = f S - ∑ T ∈ S.powerset.erase S, interpolationCoeff f T := by
  classical
  conv_lhs => rw [interpolationCoeff, Finset.strongInductionOn_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro T ht
  have h := Finset.mem_erase.mp ht
  rw [dite_eq_left (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp h.2, h.1⟩)]
  rfl

private theorem eval_interpolationCoeff (f : Finset I → G) (S : Finset I) :
    eval (interpolationCoeff f) S = f S := by
  classical
  unfold eval
  rw [← Finset.sum_erase_add S.powerset (interpolationCoeff f) (Finset.mem_powerset_self S),
    interpolationCoeff_eq f S]
  abel

private theorem eval_restrict_coeff (f : Finset I → G) (S T : Finset I) :
    eval (fun U => if U ⊆ S then interpolationCoeff f U else 0) T = f (T ∩ S) := by
  classical
  have filtered : (T.powerset.filter fun U => U ⊆ S) = (T ∩ S).powerset := by
    ext U
    simp [Finset.subset_inter_iff]
  unfold eval
  rw [← Finset.sum_filter, filtered]
  exact eval_interpolationCoeff f (T ∩ S)

/-- A sum of terms, each using at most `k` Boolean coordinates, has a multilinear expansion
of degree at most `k`. The coordinates can be the toggles of disjoint swaps. -/
theorem local_terms_degree_bound {A : Type*} (k : ℕ) (terms : Finset A)
    (support : A → Finset I) (term : A → Finset I → G)
    (size : ∀ i ∈ terms, (support i).card ≤ k)
    (depends : ∀ i ∈ terms, ∀ T, term i T = term i (T ∩ support i)) :
    ∃ coeff : Finset I → G, (∀ U, k < U.card → coeff U = 0) ∧
      ∀ T, eval coeff T = ∑ i ∈ terms, term i T := by
  classical
  refine ⟨fun U => ∑ i ∈ terms,
    if U ⊆ support i then interpolationCoeff (term i) U else 0, ?_, ?_⟩
  · intro U hU
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (fun hsub =>
      (not_le_of_gt hU) ((Finset.card_le_card hsub).trans (size i hi)))
  · intro T
    unfold eval
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    exact (eval_restrict_coeff (term i) (support i) T).trans (depends i hi T).symm

/-- The radius-`k` evaluations also detect identically zero sums of local terms. -/
theorem local_terms_zero_of_small_support_zero {A : Type*} (k : ℕ) (terms : Finset A)
    (support : A → Finset I) (term : A → Finset I → G)
    (size : ∀ i ∈ terms, (support i).card ≤ k)
    (depends : ∀ i ∈ terms, ∀ T, term i T = term i (T ∩ support i))
    (small : ∀ T, T.card ≤ k → ∑ i ∈ terms, term i T = 0) :
    ∀ T, ∑ i ∈ terms, term i T = 0 := by
  obtain ⟨coeff, degree, expansion⟩ := local_terms_degree_bound k terms support term size depends
  intro T
  exact (expansion T).symm.trans (eval_zero_of_small_support_zero k coeff degree
    (fun T hT => (expansion T).trans (small T hT)) T)

end LocalTerms

section Substitution

variable {J G : Type*} [Fintype I] [DecidableEq I] [CommRing G]

private noncomputable def owners (owner : J → Option I) (S : Finset J) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∃ j ∈ S, owner j = some i

private theorem owners_card_le (owner : J → Option I) (S : Finset J) :
    (owners owner S).card ≤ S.card := by
  classical
  have subset : (owners owner S).image some ⊆ S.image owner := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j, hj, ho⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_image.mpr ⟨j, hj, ho⟩
  rw [← Finset.card_image_of_injective (owners owner S) (Option.some_injective I)]
  exact (Finset.card_le_card subset).trans Finset.card_image_le

/-- Substituting a fixed value or a function of one Boolean toggle for each raw coordinate
preserves the multilinear degree. Two positions in a disjoint swap use the same toggle. -/
theorem single_toggle_substitution_degree_bound {A : Type*} (k : ℕ) (terms : Finset A)
    (rawSupport : A → Finset J) (rawCoeff : A → G)
    (owner : J → Option I) (value : J → Bool → G)
    (size : ∀ a ∈ terms, (rawSupport a).card ≤ k) :
    ∃ coeff : Finset I → G, (∀ U, k < U.card → coeff U = 0) ∧
      ∀ T, eval coeff T = ∑ a ∈ terms, rawCoeff a *
        ∏ j ∈ rawSupport a, value j ((owner j).elim false (fun i => decide (i ∈ T))) := by
  apply local_terms_degree_bound k terms (fun a => owners owner (rawSupport a))
  · intro a ha
    exact (owners_card_le owner (rawSupport a)).trans (size a ha)
  · intro a _ T
    apply congrArg (fun y => rawCoeff a * y)
    apply Finset.prod_congr rfl
    intro j hj
    cases ho : owner j with
    | none => simp
    | some i =>
        classical
        have hmem : i ∈ owners owner (rawSupport a) := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, ho⟩
        simp [hmem]

end Substitution

end PEqualNP.Research.SmallSupportInterpolation

#print axioms PEqualNP.Research.SmallSupportInterpolation.coefficients_zero_of_small_support_zero
#print axioms PEqualNP.Research.SmallSupportInterpolation.eval_zero_of_small_support_zero
#print axioms PEqualNP.Research.SmallSupportInterpolation.local_terms_degree_bound
#print axioms PEqualNP.Research.SmallSupportInterpolation.local_terms_zero_of_small_support_zero
#print axioms PEqualNP.Research.SmallSupportInterpolation.single_toggle_substitution_degree_bound
