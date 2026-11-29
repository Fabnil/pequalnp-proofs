namespace PEqualNP.Outside.L_meta_9822

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [4, 5]⟩,
  ⟨.and, [0, 10]⟩,
  ⟨.or, [2, 6]⟩,
  ⟨.and, [1, 12]⟩,
  ⟨.or, [4, 8]⟩,
  ⟨.and, [3, 14]⟩,
  ⟨.or, [2, 5]⟩,
  ⟨.or, [16, 9]⟩,
  ⟨.and, [7, 17]⟩,
  ⟨.or, [6, 5]⟩,
  ⟨.and, [8, 19]⟩,
  ⟨.or, [4, 6]⟩,
  ⟨.and, [9, 21]⟩,
  ⟨.or, [11, 13]⟩,
  ⟨.or, [23, 15]⟩,
  ⟨.or, [24, 18]⟩,
  ⟨.or, [25, 20]⟩,
  ⟨.or, [26, 22]⟩], 27⟩

theorem witness_size : witness.size = 18 := rfl

theorem witness_basis : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 500000 in
theorem witness_eval : ∀ x : Fin 10 → Bool, witness.eval (List.ofFn x) = target x := by
  intro x
  have bits : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9] := rfl
  rw [bits]
  simp [witness, Circuit.eval, Circuit.wires, List.getD, GateOp.eval, target,
    Bool.and_or_distrib_left]
  ac_rfl

end PEqualNP.Outside.L_meta_9822
