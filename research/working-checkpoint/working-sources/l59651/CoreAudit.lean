import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59651

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def packed : List ℕ := [0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7]

def posted (x : Fin 8 → Bool) : Bool := decide (∃ i < packed.length / 2,
  (List.ofFn x).getD (packed.getD (2*i) 0) false = true ∧
    (List.ofFn x).getD (packed.getD (2*i+1) 0) false = true)

def target (x : Fin 8 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 2 && x 4) ||
  (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) ||
  (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6) ||
  (x 0 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) ||
  (x 5 && x 7) || (x 6 && x 7)

set_option maxRecDepth 23000 in
set_option maxHeartbeats 600000 in
theorem posted_eq : ∀ x : Fin 8 → Bool, posted x = target x := by
  decide +kernel

def witness : Circuit := ⟨[
  ⟨.or, [2, 0]⟩,
  ⟨.or, [4, 3]⟩,
  ⟨.or, [6, 3]⟩,
  ⟨.or, [7, 1]⟩,
  ⟨.or, [11, 0]⟩,
  ⟨.or, [7, 4]⟩,
  ⟨.or, [7, 6]⟩,
  ⟨.or, [11, 10]⟩,
  ⟨.or, [15, 2]⟩,
  ⟨.and, [8, 13]⟩,
  ⟨.and, [5, 16]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.and, [9, 14]⟩,
  ⟨.or, [17, 18]⟩,
  ⟨.or, [21, 19]⟩,
  ⟨.or, [22, 20]⟩], 23⟩

theorem witness_size : witness.size = 16 := rfl

theorem witness_basis : Monotone2 witness := by
  intro g hg
  simp only [witness,List.mem_cons,List.mem_nil_iff,or_false] at hg
  rcases hg with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 23000 in
theorem witness_eval : ∀ x : Fin 8 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witness_posted : ∀ x : Fin 8 → Bool, witness.eval (List.ofFn x) = posted x := by
  intro x
  exact (witness_eval x).trans (posted_eq x).symm

private def neighbor : Fin 8 → Fin 8 := ![3, 3, 4, 0, 0, 1, 0, 0]

set_option maxRecDepth 12000 in
theorem target_essential : ∀ p : Fin 8, ∃ x : Fin 8 → Bool,
    target (Function.update x p (!x p)) ≠ target x := by
  intro p
  refine ⟨fun i => decide (i = neighbor p), ?_⟩
  revert p
  decide +kernel

end PEqualNP.Outside.L_meta_59651

#print axioms PEqualNP.Outside.L_meta_59651.witness_posted
