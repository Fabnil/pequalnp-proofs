import Mathlib

namespace PEqualNP.Research.ActivitySupportRestriction

def dependsOn {α β γ : Type*} (f : (α → β) → γ) (support : Finset α) : Prop :=
  ∀ x y, (∀ i ∈ support, x i = y i) → f x = f y

def reads {α β γ : Type*} (f : (α → β) → γ) (i : α) : Prop :=
  ∃ x y, (∀ a ≠ i, x a = y a) ∧ f x ≠ f y

def pin {α β : Type*} [DecidableEq α] (fixed : Finset α) (values x : α → β) : α → β :=
  fun i => if i ∈ fixed then values i else x i

def specialize {α β γ : Type*} [DecidableEq α] (f : (α → β) → γ)
    (fixed : Finset α) (values : α → β) : (α → β) → γ :=
  fun x => f (pin fixed values x)

theorem outsidePivotVisibleOnSomeChild {α β γ : Type*} [DecidableEq α]
    {f : (α → β) → γ} {core : Finset α} {i : α}
    (outside : i ∉ core) (pivot : reads f i) :
    ∃ values, reads (specialize f core values) i := by
  obtain ⟨x, y, agree, differing⟩ := pivot
  refine ⟨x, x, y, agree, ?_⟩
  have pinX : pin core x x = x := by
    funext a
    simp [pin]
  have pinY : pin core x y = y := by
    funext a
    by_cases member : a ∈ core
    · have different : a ≠ i := by
        intro equal
        exact outside (equal ▸ member)
      simp [pin, member, agree a different]
    · simp [pin, member]
  simpa [specialize, pinX, pinY] using differing

private theorem specializeDependsOnDiff {α β γ : Type*} [DecidableEq α]
    {f : (α → β) → γ} {original fixed : Finset α} (supported : dependsOn f original)
    (values : α → β) : dependsOn (specialize f fixed values) (original \ fixed) := by
  intro x y agree
  apply supported
  intro i member
  by_cases pinned : i ∈ fixed
  · simp [pin, pinned]
  · simpa [pin, pinned] using agree i (Finset.mem_sdiff.mpr ⟨member, pinned⟩)

/-- One seed branch exposes the full support of functions disjoint from the seed.
Every assignment to the larger core then removes a variable of any other surviving function. -/
theorem everyCoreChildHasSmallerSupport {α β γ : Type*} [DecidableEq α]
    {f : (α → β) → γ} {seed core original : Finset α} {bound : ℕ}
    {retaining : α → β} (seedInCore : seed ⊆ core)
    (originalSupport : dependsOn f original) (size : original.card ≤ bound) (positive : 0 < bound)
    (seenOnSeedBranch : dependsOn (specialize f seed retaining) core)
    (values : α → β) :
    ∃ remaining : Finset α, remaining ⊆ original \ core ∧ remaining.card ≤ bound - 1 ∧
      dependsOn (specialize f core values) remaining := by
  by_cases supportedOnCore : dependsOn f core
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    simpa using specializeDependsOnDiff (fixed := core) supportedOnCore values
  · have meetsSeed : ∃ i ∈ original, i ∈ seed := by
      by_contra! missesSeed
      apply supportedOnCore
      intro x y agree
      have preserves (z : α → β) : f (pin seed retaining z) = f z := by
        apply originalSupport
        intro i member
        simp [pin, missesSeed i member]
      have specializeAgrees := seenOnSeedBranch x y agree
      simpa [specialize, preserves] using specializeAgrees
    obtain ⟨i, iOriginal, iSeed⟩ := meetsSeed
    have strict : original \ core ⊂ original := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro equal
      have inDiff : i ∈ original \ core := equal.symm ▸ iOriginal
      exact (Finset.mem_sdiff.mp inDiff).2 (seedInCore iSeed)
    have cardStrict := Finset.card_lt_card strict
    exact ⟨original \ core, Finset.Subset.rfl, by omega, specializeDependsOnDiff originalSupport values⟩

end PEqualNP.Research.ActivitySupportRestriction

#print axioms PEqualNP.Research.ActivitySupportRestriction.outsidePivotVisibleOnSomeChild
#print axioms PEqualNP.Research.ActivitySupportRestriction.everyCoreChildHasSmallerSupport
