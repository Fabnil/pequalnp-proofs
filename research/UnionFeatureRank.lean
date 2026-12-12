import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.UnionFeatureRank

/-- Boolean-cube evaluation of squarefree coefficients is a sum over subsets. -/
theorem coefficient_zero_of_small_evaluations {α R : Type*} [AddCommMonoid R]
    (coeff : Finset α → R) (k : ℕ)
    (vanishes : ∀ S : Finset α, S.card ≤ k → (∑ T ∈ S.powerset, coeff T) = 0) :
    ∀ S : Finset α, S.card ≤ k → coeff S = 0 := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro small
    have sumZero := vanishes S small
    rw [Finset.sum_eq_single S] at sumZero
    · exact sumZero
    · intro T mem different
      have sub := Finset.mem_powerset.mp mem
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨sub, different⟩)
        ((Finset.card_le_card sub).trans small)
    · simp

theorem evaluation_zero_of_small_evaluations {α R : Type*} [AddCommMonoid R]
    (coeff : Finset α → R) (k : ℕ)
    (vanishes : ∀ S : Finset α, S.card ≤ k → (∑ T ∈ S.powerset, coeff T) = 0)
    (degree : ∀ S : Finset α, k < S.card → coeff S = 0) :
    ∀ S : Finset α, (∑ T ∈ S.powerset, coeff T) = 0 := by
  classical
  intro S
  apply Finset.sum_eq_zero
  intro T _
  by_cases small : T.card ≤ k
  · exact coefficient_zero_of_small_evaluations coeff k vanishes T small
  · exact degree T (Nat.lt_of_not_ge small)

/-- Multiplying separation tests for the components gives a separation test
for the union. -/
theorem product_separator {α ι R : Type*} [Fintype ι] [CommSemiring R] [NoZeroDivisors R]
    [Nontrivial R] (pieces : ι → Set α) (x : α)
    (tests : ∀ i, ∃ f : α → R, (∀ y ∈ pieces i, f y = 0) ∧ f x ≠ 0) :
    ∃ f : α → R, (∀ y ∈ ⋃ i, pieces i, f y = 0) ∧ f x ≠ 0 := by
  classical
  choose f hf hne using tests
  refine ⟨fun y => ∏ i, f i y, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hf i y hi)
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact hne i

section FeatureSpace

variable {α 𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

def hull (feature : α → E) (s : Set α) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (feature '' s)

def Separates (feature : α → E) (s : Set α) : Prop :=
  ∀ x ∉ s, ∃ f : E →ₗ[𝕜] 𝕜, (∀ y ∈ s, f (feature y) = 0) ∧ f (feature x) ≠ 0

/-- A feature map whose linear tests separate outsiders recovers the set
from its span. -/
theorem preimage_hull (feature : α → E) (s : Set α)
    (separates : Separates (𝕜 := 𝕜) feature s) :
    feature ⁻¹' (hull (𝕜 := 𝕜) feature s : Set E) = s := by
  ext x
  constructor
  · intro mem
    by_contra outsider
    obtain ⟨f, hzero, hnonzero⟩ := separates x outsider
    have intoKer : hull (𝕜 := 𝕜) feature s ≤ LinearMap.ker f :=
      Submodule.span_le.mpr (by
        rintro _ ⟨y, hy, rfl⟩
        exact LinearMap.mem_ker.mpr (hzero y hy))
    exact hnonzero (LinearMap.mem_ker.mp (intoKer mem))
  · intro mem
    exact Submodule.subset_span ⟨x, mem, rfl⟩

/-- Strict inclusion then strictly increases feature rank. -/
theorem strict_feature_rank [FiniteDimensional 𝕜 E] (feature : α → E)
    (s t : Set α) (strict : s ⊂ t)
    (separates : Separates (𝕜 := 𝕜) feature s) :
    Module.finrank 𝕜 (hull (𝕜 := 𝕜) feature s) <
      Module.finrank 𝕜 (hull (𝕜 := 𝕜) feature t) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono strict.1)) ?_
  intro equal
  apply strict.2
  intro x mem
  rw [← preimage_hull feature s separates]
  have mapped : feature x ∈ hull (𝕜 := 𝕜) feature t :=
    Submodule.subset_span ⟨x, mem, rfl⟩
  exact equal ▸ mapped

end FeatureSpace

end PEqualNP.Research.UnionFeatureRank

#print axioms PEqualNP.Research.UnionFeatureRank.evaluation_zero_of_small_evaluations
#print axioms PEqualNP.Research.UnionFeatureRank.product_separator
#print axioms PEqualNP.Research.UnionFeatureRank.preimage_hull
#print axioms PEqualNP.Research.UnionFeatureRank.strict_feature_rank
