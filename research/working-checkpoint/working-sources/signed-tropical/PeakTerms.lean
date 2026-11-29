import RealCircuit

namespace PEqualNP.SignedTropical.Circuit

variable {v s : ℕ}

/-- A Boolean input or the equality test at a maximum gate. -/
abbrev Atom (v s : ℕ) := Fin v ⊕ Fin s

noncomputable def topBit (C : Circuit v s) (g : Fin s) (x : Fin v → Bool) : Bool := by
  classical
  exact decide (C.Top x g)

@[simp] theorem topBit_true (C : Circuit v s) (g : Fin s) (x : Fin v → Bool) :
    C.topBit g x = true ↔ C.Top x g := by
  classical
  simp [topBit]

noncomputable def atomValue (C : Circuit v s) (a : Atom v s) (x : Fin v → Bool) : Bool :=
  a.elim (fun i => x i) (fun g => C.topBit g x)

/-- Flatten a conjunction up to its input variables and maximum gates.
The finite set makes duplicate reads free at this step. -/
def peakTerm (C : Circuit v s) (g : Fin s) : Finset (Atom v s) :=
  match C.gates g with
  | .input i => {Sum.inl i}
  | .constant _ => ∅
  | .maximum _ _ => {Sum.inr g}
  | .add l r => C.peakTerm (child g l) ∪ C.peakTerm (child g r)
  | .scale _ _ z => C.peakTerm (child g z)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem peakTerm_spec (C : Circuit v s) (g : Fin s) (x : Fin v → Bool) :
    (∀ a ∈ C.peakTerm g, C.atomValue a x = true) ↔ C.Top x g := by
  rw [peakTerm]
  cases op : C.gates g with
  | input i => rw [top_iff C x g, op]; simp [atomValue]
  | constant c => rw [top_iff C x g, op]; simp
  | maximum l r => simp [atomValue]
  | add l r =>
    rw [top_iff C x g, op]
    change (∀ a ∈ C.peakTerm (child g l) ∪ C.peakTerm (child g r), C.atomValue a x = true) ↔
      C.Top x (child g l) ∧ C.Top x (child g r)
    rw [← peakTerm_spec C (child g l) x, ← peakTerm_spec C (child g r) x]
    simp only [Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
    · rintro ⟨hl, hr⟩ a (ha | ha)
      · exact hl a ha
      · exact hr a ha
  | scale c positive z =>
    rw [top_iff C x g, op]
    exact peakTerm_spec C (child g z) x
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem peakTerm_maximum_before (C : Circuit v s) (g : Fin s) (i : Fin s)
    (member : Sum.inr i ∈ C.peakTerm g) : i ∈ C.maximumGates ∧ i.val ≤ g.val := by
  rw [peakTerm] at member
  cases op : C.gates g with
  | input j => simp [op] at member
  | constant c => simp [op] at member
  | maximum l r =>
    have same : i = g := by simpa [op] using member
    subst i
    exact ⟨(C.mem_maximumGates g).mpr (by simp [isMaximum, op]), le_rfl⟩
  | add l r =>
    rw [op] at member
    rcases Finset.mem_union.mp member with left | right
    · obtain ⟨maximum, earlier⟩ := peakTerm_maximum_before C (child g l) i left
      exact ⟨maximum, earlier.trans (child_lt g l).le⟩
    · obtain ⟨maximum, earlier⟩ := peakTerm_maximum_before C (child g r) i right
      exact ⟨maximum, earlier.trans (child_lt g r).le⟩
  | scale c positive z =>
    rw [op] at member
    obtain ⟨maximum, earlier⟩ := peakTerm_maximum_before C (child g z) i member
    exact ⟨maximum, earlier.trans (child_lt g z).le⟩
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem peakTerm_card_le (C : Circuit v s) (g : Fin s) : (C.peakTerm g).card ≤ v + C.maxCount := by
  have sub : C.peakTerm g ⊆ (Finset.univ : Finset (Fin v)).disjSum C.maximumGates := by
    intro atom member
    cases atom with
    | inl i => exact Finset.mem_disjSum.mpr (Or.inl ⟨i, Finset.mem_univ _, rfl⟩)
    | inr j =>
      exact Finset.mem_disjSum.mpr (Or.inr ⟨j, (C.peakTerm_maximum_before g j member).1, rfl⟩)
  simpa [Finset.card_disjSum, maxCount] using Finset.card_le_card sub

end PEqualNP.SignedTropical.Circuit
