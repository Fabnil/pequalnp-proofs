import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.AncestorCoordinateSpan

abbrev Word (I : Type*) := I → ZMod 2

section Coordinates

variable {I R : Type*} [Fintype I] [DecidableEq I]

/-- Common kernel of the supplied binary checks. -/
def code (checks : R → Word I) : Submodule (ZMod 2) (Word I) :=
  ⨅ r, LinearMap.ker (dotProductEquiv (ZMod 2) I (checks r))

theorem mem_code (checks : R → Word I) (u : Word I) :
    u ∈ code checks ↔ ∀ r, dotProduct (checks r) u = 0 := by
  simp only [code, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

def truncate (subtree : Finset I) (u : Word I) : Word I :=
  fun i => if i ∈ subtree then u i else 0

/-- A check meeting the subtree only uses coordinates in it or in its boundary. -/
def LocalChecks (checks : R → Word I) (subtree ancestors : Finset I) : Prop :=
  ∀ r, (∃ i ∈ subtree, checks r i ≠ 0) → ∀ i, checks r i ≠ 0 → i ∈ subtree ∨ i ∈ ancestors

theorem truncate_mem_code (checks : R → Word I) (subtree ancestors : Finset I)
    (separated : LocalChecks checks subtree ancestors) {u : Word I} (valid : u ∈ code checks)
    (zeroBoundary : ∀ i ∈ ancestors, u i = 0) : truncate subtree u ∈ code checks := by
  apply (mem_code _ _).mpr
  intro r
  by_cases touches : ∃ i ∈ subtree, checks r i ≠ 0
  · have sumEq : dotProduct (checks r) (truncate subtree u) = dotProduct (checks r) u := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases inside : i ∈ subtree
      · simp [truncate, inside]
      · by_cases absent : checks r i = 0
        · simp [absent]
        · have onBoundary := (separated r touches i absent).resolve_left inside
          simp [truncate, inside, zeroBoundary i onBoundary]
    exact sumEq.trans ((mem_code _ _).mp valid r)
  · apply Finset.sum_eq_zero
    intro i _
    by_cases inside : i ∈ subtree
    · have zeroCheck : checks r i = 0 := by
        by_contra nonzero
        exact touches ⟨i, inside, nonzero⟩
      simp [zeroCheck]
    · simp [truncate, inside]

def coordinate (C : Submodule (ZMod 2) (Word I)) (i : I) : Module.Dual (ZMod 2) C :=
  (LinearMap.proj i).comp C.subtype

omit [Fintype I] [DecidableEq I] in
@[simp] theorem coordinate_apply (C : Submodule (ZMod 2) (Word I)) (i : I) (u : C) :
    coordinate C i u = (u : Word I) i := rfl

omit [Fintype I] [DecidableEq I] in
theorem vanishes_of_span (C : Submodule (ZMod 2) (Word I)) (indices : Finset I) (v : I)
    (dependent : coordinate C v ∈ Submodule.span (ZMod 2) (coordinate C '' (indices : Set I)))
    (u : C) (vanishes : ∀ i ∈ indices, (u : Word I) i = 0) : (u : Word I) v = 0 := by
  let ev := Module.Dual.eval (ZMod 2) C u
  have inKernel : Submodule.span (ZMod 2) (coordinate C '' (indices : Set I)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact LinearMap.mem_ker.mpr (vanishes i hi)
  exact LinearMap.mem_ker.mp (inKernel dependent)

omit [Fintype I] in
/-- A linear functional vanishing on the kernel of a coordinate restriction
factors through that restriction, so it is a linear combination of its coordinates. -/
theorem exists_coefficients_of_vanishing (C : Submodule (ZMod 2) (Word I)) (indices : Finset I) (v : I)
    (zero : ∀ u : C, (∀ i ∈ indices, (u : Word I) i = 0) → (u : Word I) v = 0) :
    ∃ coefficient : Word ↥indices,
      coordinate C v = ∑ i : ↥indices, coefficient i • coordinate C i := by
  let restrict : C →ₗ[ZMod 2] Word ↥indices := {
    toFun := fun u i => (u : Word I) i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have annihilates : coordinate C v ∈ (LinearMap.ker restrict).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro u inKernel
    refine zero u fun i hi => ?_
    exact congrFun (LinearMap.mem_ker.mp inKernel) ⟨i, hi⟩
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at annihilates
  obtain ⟨f, factors⟩ := LinearMap.mem_range.mp annihilates
  obtain ⟨coefficient, identifies⟩ := (dotProductEquiv (ZMod 2) ↥indices).surjective f
  refine ⟨coefficient, ?_⟩
  apply LinearMap.ext
  intro u
  have evaluation := DFunLike.congr_fun factors u
  rw [← identifies] at evaluation
  change dotProduct coefficient (restrict u) = (u : Word I) v at evaluation
  simpa [dotProduct, restrict, LinearMap.sum_apply] using evaluation.symm

/-- Cutting off the subtree leaves an independent obstruction only if one of
its strict ancestors detects it. In particular, a nonpivot's readout uses only
ancestor coordinates. -/
theorem exists_ancestor_coefficients (checks : R → Word I) (subtree ancestors earlier : Finset I)
    (v : I) (inside : v ∈ subtree) (earlierOutside : ∀ i ∈ earlier, i ∉ subtree)
    (separated : LocalChecks checks subtree ancestors)
    (dependent : coordinate (code checks) v ∈
      Submodule.span (ZMod 2) (coordinate (code checks) '' (earlier : Set I))) :
    ∃ coefficient : Word ↥ancestors,
      coordinate (code checks) v = ∑ i : ↥ancestors, coefficient i • coordinate (code checks) i := by
  apply exists_coefficients_of_vanishing
  intro u boundaryZero
  let trimmed : code checks := ⟨truncate subtree u,
    truncate_mem_code checks subtree ancestors separated u.property boundaryZero⟩
  have earlierZero (i : I) (hi : i ∈ earlier) : (trimmed : Word I) i = 0 := by
    simp [trimmed, truncate, earlierOutside i hi]
  have atTarget := vanishes_of_span (code checks) earlier v dependent trimmed earlierZero
  simpa [trimmed, truncate, inside] using atTarget

theorem coordinate_mem_span_ancestors (checks : R → Word I) (subtree ancestors earlier : Finset I)
    (v : I) (inside : v ∈ subtree) (earlierOutside : ∀ i ∈ earlier, i ∉ subtree)
    (separated : LocalChecks checks subtree ancestors)
    (dependent : coordinate (code checks) v ∈
      Submodule.span (ZMod 2) (coordinate (code checks) '' (earlier : Set I))) :
    coordinate (code checks) v ∈
      Submodule.span (ZMod 2) (coordinate (code checks) '' (ancestors : Set I)) := by
  obtain ⟨coefficient, expression⟩ := exists_ancestor_coefficients checks subtree ancestors earlier
    v inside earlierOutside separated dependent
  rw [expression]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨i, i.property, rfl⟩

end Coordinates

section PivotClosure

variable {I M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

/-- Ancestor substitutions preserve the ancestor set. Hence coordinate forms
lie in the span of the pivot forms among their ancestors or at the vertex. -/
theorem mem_span_pivot_ancestors (observe : I → M) (height : I → ℕ) (ancestors : I → Finset I)
    (pivot : I → Prop) (older : ∀ {i v}, i ∈ ancestors v → height i < height v)
    (transitive : ∀ {j i v}, j ∈ ancestors i → i ∈ ancestors v → j ∈ ancestors v)
    (dependent : ∀ v, ¬ pivot v → observe v ∈
      Submodule.span (ZMod 2) (observe '' (ancestors v : Set I))) (v : I) :
    observe v ∈ Submodule.span (ZMod 2) (observe '' {i | pivot i ∧ (i = v ∨ i ∈ ancestors v)}) := by
  classical
  refine (measure height).wf.induction (C := fun j => observe j ∈ Submodule.span (ZMod 2)
    (observe '' {i | pivot i ∧ (i = j ∨ i ∈ ancestors j)})) v ?_
  intro w ih
  by_cases isPivot : pivot w
  · exact Submodule.subset_span ⟨w, ⟨isPivot, Or.inl rfl⟩, rfl⟩
  · refine (Submodule.span_le.mpr ?_) (dependent w isPivot)
    rintro _ ⟨i, earlier, rfl⟩
    have fits : observe '' {j | pivot j ∧ (j = i ∨ j ∈ ancestors i)} ⊆
        observe '' {j | pivot j ∧ (j = w ∨ j ∈ ancestors w)} := by
      rintro _ ⟨j, ⟨yes, location⟩, rfl⟩
      rcases location with same | ancestor
      · exact ⟨j, ⟨yes, Or.inr (same.symm ▸ earlier)⟩, rfl⟩
      · exact ⟨j, ⟨yes, Or.inr (transitive ancestor earlier)⟩, rfl⟩
    exact (Submodule.span_mono fits) (ih i (older earlier))

variable [DecidableEq I]

noncomputable def pivotSources (ancestors : I → Finset I) (pivot : I → Prop) (v : I) : Finset I := by
  classical
  exact (insert v (ancestors v)).filter pivot

@[simp] theorem mem_pivotSources (ancestors : I → Finset I) (pivot : I → Prop) (v i : I) :
    i ∈ pivotSources ancestors pivot v ↔ pivot i ∧ (i = v ∨ i ∈ ancestors v) := by
  classical
  simp [pivotSources, and_comm]

theorem pivotSources_card_le (ancestors : I → Finset I) (pivot : I → Prop) (v : I) :
    (pivotSources ancestors pivot v).card ≤ (ancestors v).card + 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_insert_le _ _)

/-- The coordinate expansion has at most one possible tap per vertex of its
root-to-vertex chain. -/
theorem exists_pivot_ancestor_coefficients (observe : I → M) (height : I → ℕ) (ancestors : I → Finset I)
    (pivot : I → Prop) (older : ∀ {i v}, i ∈ ancestors v → height i < height v)
    (transitive : ∀ {j i v}, j ∈ ancestors i → i ∈ ancestors v → j ∈ ancestors v)
    (dependent : ∀ v, ¬ pivot v → observe v ∈
      Submodule.span (ZMod 2) (observe '' (ancestors v : Set I))) (v : I) :
    ∃ coefficient : Word ↥(pivotSources ancestors pivot v),
      observe v = ∑ i : ↥(pivotSources ancestors pivot v), coefficient i • observe i := by
  classical
  have generators : Set.range (fun i : ↥(pivotSources ancestors pivot v) => observe i) =
      observe '' {i | pivot i ∧ (i = v ∨ i ∈ ancestors v)} := by
    ext value
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (mem_pivotSources ancestors pivot v i).mp i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, (mem_pivotSources ancestors pivot v i).mpr hi⟩, rfl⟩
  have span := mem_span_pivot_ancestors observe height ancestors pivot older transitive dependent v
  rw [← generators] at span
  obtain ⟨coefficient, express⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp span
  exact ⟨coefficient, express.symm⟩

end PivotClosure

end PEqualNP.ResolutionCover.SliceComparator.AncestorCoordinateSpan
