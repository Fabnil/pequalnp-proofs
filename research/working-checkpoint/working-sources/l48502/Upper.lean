import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48502_bounds

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 6 → Bool
abbrev F := X → Bool

def target : F := fun x =>
  Nat.testBit (4276677320 * 2 ^ 32 + 3940608128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [0, 17]⟩,
    ⟨.or, [11, 18]⟩,
    ⟨.or, [0, 17]⟩,
    ⟨.and, [19, 20]⟩], 21⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem monotone_upper :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 16 ∧ ∀ x : X, C.eval (List.ofFn x) = target x :=
  ⟨witness, by simp [Monotone2, witness], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_48502_bounds

#print axioms PEqualNP.Outside.L_meta_48502_bounds.monotone_upper
