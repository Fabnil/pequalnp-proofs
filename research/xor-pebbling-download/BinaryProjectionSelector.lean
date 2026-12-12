import Mathlib

namespace BinaryProjectionSelector

/-- For a 2-CNF reoriented to have the all-zero model, full projection to
the public coordinates has a lift by constants and copies of public bits.
A negative unit is represented by a conflict from a variable to itself. -/
theorem lift_with_copies {I V : Type*} (visible : I → V)
    (edge conflict : V → V → Prop)
    (full : ∀ p : I → Bool, ∃ q : V → Bool,
      (∀ i, q (visible i) = p i) ∧
      (∀ u v, edge u v → q u = true → q v = true) ∧
      (∀ u v, conflict u v → q u = true → q v = false)) :
    ∃ lift : (I → Bool) → V → Bool,
      (∀ p, (∀ i, lift p (visible i) = p i) ∧
        (∀ u v, edge u v → lift p u = true → lift p v = true) ∧
        (∀ u v, conflict u v → lift p u = true → lift p v = false)) ∧
      ∀ v, (∃ b, ∀ p, lift p v = b) ∨ ∃ i, ∀ p, lift p v = p i := by
  classical
  let Path := Relation.ReflTransGen edge
  have propagate (q : V → Bool) (hEdge : ∀ u v, edge u v → q u = true → q v = true)
      {u v : V} (path : Path u v) (start : q u = true) : q v = true := by
    induction path with
    | refl => exact start
    | tail _ step ih => exact hEdge _ _ step ih
  have public_path {i j : I} (path : Path (visible i) (visible j)) : i = j := by
    by_contra hne
    obtain ⟨q, pins, implies, _⟩ := full (fun k => decide (i = k))
    have start : q (visible i) = true := by simp [pins]
    have finish := propagate q implies path start
    simp [pins, hne] at finish
  let active (v : V) := ∃ i, Path (visible i) v
  let reachesPublic (v : V) := ∃ i, Path v (visible i)
  have unique_target {v : V} (current : active v) {i j : I}
      (toI : Path v (visible i)) (toJ : Path v (visible j)) : i = j := by
    obtain ⟨k, fromPublic⟩ := current
    exact (public_path (fromPublic.trans toI)).symm.trans (public_path (fromPublic.trans toJ))
  obtain ⟨all, allPins, allEdges, allConflicts⟩ := full (fun _ => true)
  have all_active {v : V} (hv : active v) : all v = true := by
    obtain ⟨i, path⟩ := hv
    exact propagate all allEdges path (allPins i)
  let lift (p : I → Bool) (v : V) : Bool :=
    if active v then
      if h : reachesPublic v then p h.choose else true
    else false
  have true_active {p : I → Bool} {v : V} (hv : lift p v = true) : active v := by
    by_contra inactive
    simp [lift, inactive] at hv
  refine ⟨lift, fun p => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    have path : Path (visible i) (visible i) := Relation.ReflTransGen.refl
    have reached : active (visible i) := ⟨i, path⟩
    have back : reachesPublic (visible i) := ⟨i, path⟩
    have equal : back.choose = i := unique_target reached back.choose_spec path
    simp [lift, reached, back, equal]
  · intro u v step hu
    have reached := true_active hu
    have nextReached : active v := ⟨reached.choose, reached.choose_spec.tail step⟩
    by_cases back : reachesPublic v
    · have prevBack : reachesPublic u := ⟨back.choose, Relation.ReflTransGen.head step back.choose_spec⟩
      have equal : prevBack.choose = back.choose :=
        unique_target reached prevBack.choose_spec (Relation.ReflTransGen.head step back.choose_spec)
      simpa [lift, nextReached, back] using (show p back.choose = true by
        simpa [lift, reached, prevBack, equal] using hu)
    · simp [lift, nextReached, back]
  · intro u v forbidden hu
    by_cases reached : active v
    · have hv := allConflicts u v forbidden (all_active (true_active hu))
      simp [all_active reached] at hv
    · simp [lift, reached]
  · intro v
    by_cases reached : active v
    · by_cases back : reachesPublic v
      · exact Or.inr ⟨back.choose, fun p => by simp [lift, reached, back]⟩
      · exact Or.inl ⟨true, fun p => by simp [lift, reached, back]⟩
    · exact Or.inl ⟨false, fun p => by simp [lift, reached]⟩

end BinaryProjectionSelector

#print axioms BinaryProjectionSelector.lift_with_copies
