import Mathlib

namespace PEqualNP.Research.OrderedModuleColor

variable {Vertex Color : Type*} (edge : Vertex → Vertex → Prop)

def outsideEq (part : Set Vertex) (a b : Vertex) : Prop :=
  ∀ w ∉ part, edge a w ↔ edge b w

theorem outsideEq_symm {part : Set Vertex} {a b : Vertex}
    (same : outsideEq edge part a b) : outsideEq edge part b a :=
  fun w outside => (same w outside).symm

theorem outsideEq_trans {part : Set Vertex} {a b c : Vertex}
    (ab : outsideEq edge part a b) (bc : outsideEq edge part b c) :
    outsideEq edge part a c :=
  fun w outside => (ab w outside).trans (bc w outside)

theorem outsideEq_mono {part whole : Set Vertex} {a b : Vertex}
    (sub : part ⊆ whole) (same : outsideEq edge part a b) : outsideEq edge whole a b :=
  fun w outside => same w (fun inside => outside (sub inside))

/-- Edges between two disjoint parts depend only on their exterior classes. -/
theorem cross_edge_iff (symm : ∀ ⦃u v⦄, edge u v → edge v u) {left right : Set Vertex}
    (apart : Disjoint left right) {u a v b : Vertex} (ain : a ∈ left) (vin : v ∈ right)
    (ua : outsideEq edge left u a) (vb : outsideEq edge right v b) :
    edge u v ↔ edge a b := by
  have aOutside : a ∉ right := fun ha => Set.disjoint_left.mp apart ain ha
  have vOutside : v ∉ left := fun hv => Set.disjoint_left.mp apart hv vin
  calc
    edge u v ↔ edge a v := ua v vOutside
    _ ↔ edge v a := ⟨fun h => symm h, fun h => symm h⟩
    _ ↔ edge b a := vb a aOutside
    _ ↔ edge a b := ⟨fun h => symm h, fun h => symm h⟩

def colorSet (part : Set Vertex) (rep : Vertex) (color : Vertex → Color) : Set Color :=
  {c | ∃ u ∈ part, outsideEq edge part u rep ∧ color u = c}

def properOn (part : Set Vertex) (color : Vertex → Color) : Prop :=
  ∀ u ∈ part, ∀ v ∈ part, edge u v → color u ≠ color v

def covers (part reps : Set Vertex) : Prop :=
  reps ⊆ part ∧ ∀ u ∈ part, ∃ a ∈ reps, outsideEq edge part u a

/-- The interface color sets give an exact join test in both directions. -/
theorem properOn_union_iff (symm : ∀ ⦃u v⦄, edge u v → edge v u)
    {left right leftReps rightReps : Set Vertex}
    (apart : Disjoint left right) (lc : covers edge left leftReps) (rc : covers edge right rightReps)
    (color : Vertex → Color) :
    properOn edge (left ∪ right) color ↔
      properOn edge left color ∧ properOn edge right color ∧
      ∀ a ∈ leftReps, ∀ b ∈ rightReps, edge a b →
        Disjoint (colorSet edge left a color) (colorSet edge right b color) := by
  constructor
  · intro proper
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv e
      exact proper u (Or.inl hu) v (Or.inl hv) e
    · intro u hu v hv e
      exact proper u (Or.inr hu) v (Or.inr hv) e
    · intro a ha b hb e
      apply Set.disjoint_left.mpr
      intro c cLeft cRight
      obtain ⟨u, hu, ua, cu⟩ := cLeft
      obtain ⟨v, hv, vb, cv⟩ := cRight
      have uv := (cross_edge_iff edge symm apart (lc.1 ha) hv ua vb).mpr e
      exact (proper u (Or.inl hu) v (Or.inr hv) uv) (cu.trans cv.symm)
  · rintro ⟨properLeft, properRight, cross⟩
    have across : ∀ u ∈ left, ∀ v ∈ right, edge u v → color u ≠ color v := by
      intro u hu v hv uv equal
      obtain ⟨a, ha, ua⟩ := lc.2 u hu
      obtain ⟨b, hb, vb⟩ := rc.2 v hv
      have ab := (cross_edge_iff edge symm apart (lc.1 ha) hv ua vb).mp uv
      exact Set.disjoint_left.mp (cross a ha b hb ab)
        ⟨u, hu, ua, rfl⟩ ⟨v, hv, vb, equal.symm⟩
    intro u hu v hv e
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact properLeft u hu v hv e
    · exact across u hu v hv e
    · exact (across v hv u hu (symm e)).symm
    · exact properRight u hu v hv e

/-- A parent's color set is the union of the child-class color sets coarsened into it. -/
theorem mem_colorSet_union_iff {left right leftReps rightReps : Set Vertex}
    (lc : covers edge left leftReps) (rc : covers edge right rightReps)
    (color : Vertex → Color) {p : Vertex} {c : Color} :
    c ∈ colorSet edge (left ∪ right) p color ↔
      (∃ a ∈ leftReps, outsideEq edge (left ∪ right) a p ∧ c ∈ colorSet edge left a color) ∨
      (∃ b ∈ rightReps, outsideEq edge (left ∪ right) b p ∧ c ∈ colorSet edge right b color) := by
  have leftSub : left ⊆ left ∪ right := fun _ hu => Or.inl hu
  have rightSub : right ⊆ left ∪ right := fun _ hv => Or.inr hv
  constructor
  · rintro ⟨u, inUnion, up, col⟩
    rcases inUnion with hu | hu
    · obtain ⟨a, ha, ua⟩ := lc.2 u hu
      have ap := outsideEq_trans edge (outsideEq_mono edge leftSub (outsideEq_symm edge ua)) up
      exact Or.inl ⟨a, ha, ap, u, hu, ua, col⟩
    · obtain ⟨b, hb, ub⟩ := rc.2 u hu
      have bp := outsideEq_trans edge (outsideEq_mono edge rightSub (outsideEq_symm edge ub)) up
      exact Or.inr ⟨b, hb, bp, u, hu, ub, col⟩
  · rintro (⟨a, _, ap, u, hu, ua, col⟩ | ⟨b, _, bp, u, hu, ub, col⟩)
    · exact ⟨u, Or.inl hu, outsideEq_trans edge (outsideEq_mono edge leftSub ua) ap, col⟩
    · exact ⟨u, Or.inr hu, outsideEq_trans edge (outsideEq_mono edge rightSub ub) bp, col⟩

end PEqualNP.Research.OrderedModuleColor

#print axioms PEqualNP.Research.OrderedModuleColor.outsideEq_mono
#print axioms PEqualNP.Research.OrderedModuleColor.cross_edge_iff
#print axioms PEqualNP.Research.OrderedModuleColor.properOn_union_iff
#print axioms PEqualNP.Research.OrderedModuleColor.mem_colorSet_union_iff
