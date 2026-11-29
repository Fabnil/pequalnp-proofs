namespace PEqualNP.Outside.L_meta_59565

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def monoWitness : Circuit := ⟨[
  ⟨.or,[2,4]⟩,
  ⟨.or,[0,1]⟩,
  ⟨.or,[3,4]⟩,
  ⟨.or,[0,2]⟩,
  ⟨.or,[11,3]⟩,
  ⟨.or,[8,1]⟩,
  ⟨.or,[0,5]⟩,
  ⟨.or,[8,6]⟩,
  ⟨.or,[14,15]⟩,
  ⟨.and,[9,10]⟩,
  ⟨.and,[5,12]⟩,
  ⟨.and,[6,13]⟩,
  ⟨.and,[7,16]⟩,
  ⟨.or,[17,18]⟩,
  ⟨.or,[19,20]⟩,
  ⟨.or,[21,22]⟩], 23⟩

theorem monoWitness_size : monoWitness.size = 16 := rfl

theorem monoWitness_basis : Monotone2 monoWitness := by
  intro g hg
  simp only [monoWitness,List.mem_cons,List.mem_nil_iff,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 15000 in
theorem monoWitness_eval : ∀ x : Fin 8 → Bool, monoWitness.eval (List.ofFn x) = target x := by
  decide +kernel

end PEqualNP.Outside.L_meta_59565
