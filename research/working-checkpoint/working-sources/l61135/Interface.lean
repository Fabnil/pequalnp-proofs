namespace PEqualNP.Outside.L_meta_61135

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open Core

def Admissible (v g : Nat) (C : Circuit) : Prop :=
  FanInTwo C ∧ ReadsBack (v+2) C ∧ C.output < v+2+C.size ∧ C.size ≤ g

def BitCircuit {v : Nat} (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C, Admissible v g C ∧ ∃ tap : Fin v → Fin (v+2+C.size),
    ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i

noncomputable def WireList {v m : Nat} (C : Circuit) (tap : Trip v m → Fin (v+2+C.size))
    (X : Fin v → Bool) : Finset (Trip v m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun t => (C.wires (Compiler.input X)).getD (tap t).val false = true)

theorem mem_wireList {v m : Nat} {C : Circuit} {tap : Trip v m → Fin (v+2+C.size)}
    {X : Fin v → Bool} {t : Trip v m} :
    t ∈ WireList C tap X ↔ (C.wires (Compiler.input X)).getD (tap t).val false = true := by
  unfold WireList
  simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_univ, true_and]

def ListCircuit {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C, Admissible v g C ∧ ∃ tap : Trip v m → Fin (v+2+C.size),
    ∀ X, RawSolves U L X (f X) (WireList C tap X)

-- The straight-slot decoder also appears in antunishdPursuit’s hand-back.
theorem lists_to_bits {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat}
    (h : ListCircuit U L f g) : BitCircuit f g := by
  obtain ⟨C, legal, tap, hw⟩ := h
  refine ⟨C,legal,fun i => tap (cyc i (0 : Fin (m+1)) true), ?_⟩
  intro X i
  have sol := (raw_iff U L X (f X) _).1 (hw X)
  have cs := cycles sol.1.2 sol.2 (by
    intro t ht
    rcases mem_board.mp (sol.1.1 ht) with hc | ⟨j,z,y,_,he⟩ | ⟨h,j,a,y,_,he⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨j,z,y,he⟩)
    · exact Or.inr (Or.inr ⟨h,j,a,y,he⟩))
  have selected : f X i = true ↔ cyc i (0 : Fin (m+1)) true ∈ WireList C tap X := by
    constructor
    · intro hi
      simpa only [hi] using cs i 0
    · intro ht
      apply (sol.2 i).2
      exact ⟨_,ht,(cyc_coords i (0 : Fin (m+1)) true).1,by
        rw [(cyc_coords i (0 : Fin (m+1)) true).2.2]; rfl⟩
  exact Bool.eq_iff_iff.mpr (mem_wireList.symm.trans selected.symm)

end PEqualNP.Outside.L_meta_61135
