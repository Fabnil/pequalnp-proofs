namespace PEqualNP.Outside.L_meta_61135

open PEqualNP.CircuitLowerBounds
open Core

theorem bits_to_lists {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat} (hv : 0 < v)
    (hs : ∀ X, Sat U L X (f X)) (h : BitCircuit f g) :
    ListCircuit U L f (g+32*(D v m+1)) := by
  classical
  obtain ⟨C,ok,tap,he⟩ := h
  have seeded := Inputs.seed ok tap he
  obtain ⟨cost,hcost,gs,hgs,back,fan,signals⟩ := (Plan.full f hv hs).run seeded le_rfl
  let C' : Circuit := ⟨gs,0⟩
  have hsize : C'.size = C.size + cost := hgs
  have ad : Admissible v (g+32*(D v m+1)) C' := by
    have hg := ok.2.2.2
    refine ⟨fan,back,?_,?_⟩
    · change 0 < v+2+C'.size
      omega
    · omega
  have representative (t : Trip v m) : ∃ w : Fin (v+2+C'.size),
      ∀ X, (C'.wires (Compiler.input X)).getD w.val false = Model.flag hs t X := by
    by_cases ht : t ∈ Board U L
    · obtain ⟨i,hi,correct⟩ := signals (Model.flag hs t) (Or.inr ⟨t,ht,rfl⟩)
      exact ⟨⟨i,by omega⟩,correct⟩
    · have const : Inputs.constSignal (v := v) false ∈ Inputs.basis f := Or.inr (Or.inr ⟨false,rfl⟩)
      obtain ⟨i,hi,correct⟩ := signals _ (Or.inl const)
      refine ⟨⟨i,by omega⟩,fun X => (correct X).trans ?_⟩
      change false = Model.flag hs t X
      cases hval : Model.flag hs t X
      · rfl
      · exfalso
        exact ht ((Model.selected_solves hs X).1.1 ((Model.flag_true hs t X).mp hval))
  choose wires hw using representative
  refine ⟨C',ad,wires,fun X => (raw_iff U L X (f X) _).2 ?_⟩
  have eq : WireList C' wires X = Model.selected hs X := by
    ext t
    rw [mem_wireList,hw t X,Model.flag_true]
  rw [eq]
  exact Model.selected_solves hs X

end PEqualNP.Outside.L_meta_61135
