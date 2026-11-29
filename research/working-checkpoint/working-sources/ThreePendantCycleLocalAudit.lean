import PEqualNP.Defs

namespace PnpResearch.ThreePendantCycle

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cycle (x : Fin 6 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) ||
  (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 5)

private def retract : Fin 9 → Fin 6 := ![0, 1, 2, 3, 4, 5, 0, 0, 0]
private def core (x : Fin 9 → Bool) : Bool := cycle (x ∘ Fin.castLE (by decide))
private def leafA (x : Fin 9 → Bool) : Bool := core x || (x 0 && x 6)
private def leafAB (x : Fin 9 → Bool) : Bool := leafA x || (x 3 && x 7)

/-- Three leaves attached to one side of a six-cycle. -/
def block (x : Fin 9 → Bool) : Bool := leafAB x || (x 4 && x 8)

private theorem pinA : (fun x => leafA (Function.update x 6 false)) = core := by
  funext x
  simp (disch := decide) [leafA, core, cycle, Function.update_of_ne]

private theorem pinB : (fun x => leafAB (Function.update x 7 false)) = leafA := by
  funext x
  simp (disch := decide) [leafAB, leafA, core, cycle, Function.update_of_ne]

private theorem pinC : (fun x => block (Function.update x 8 false)) = leafAB := by
  funext x
  simp (disch := decide) [block, leafAB, leafA, core, cycle, Function.update_of_ne]

private theorem core_relabel : (fun x => core (x ∘ retract)) = cycle := by
  funext x
  rfl

/-- The premises are the accepted `L_meta_34730_aux.pin_drop`,
`L_meta_4354.relabel_size` and `L_meta_4354.base_C6`. -/
theorem lower_from_project
    (pin : ∀ (n s : ℕ) (f : (Fin n → Bool) → Bool) (i : Fin n), HasCircuitSize n f s →
      (∃ x, f (Function.update x i false) ≠ f (Function.update x i true)) →
      (∃ x y, f (Function.update x i false) ≠ f (Function.update y i false)) →
      HasCircuitSize n (fun x => f (Function.update x i false)) (s - 1))
    (relabel : ∀ {n m : ℕ} (π : Fin n → Fin m) (f : (Fin n → Bool) → Bool) (s : ℕ),
      HasCircuitSize n f s → HasCircuitSize m (fun x => f (x ∘ π)) s)
    (cycleLower : ∀ s, HasCircuitSize 6 cycle s → 8 ≤ s)
    (s : ℕ) (h : HasCircuitSize 9 block s) : 11 ≤ s := by
  have hC := pin 9 s block 8 h
    ⟨fun i => decide (i = 4), by decide +kernel⟩
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  rw [pinC] at hC
  have hB := pin 9 (s - 1) leafAB 7 hC
    ⟨fun i => decide (i = 3), by decide +kernel⟩
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  rw [pinB] at hB
  have hA := pin 9 (s - 1 - 1) leafA 6 hB
    ⟨fun i => decide (i = 0), by decide +kernel⟩
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  rw [pinA] at hA
  have h6 := relabel retract core _ hA
  rw [core_relabel] at h6
  have cost := cycleLower _ h6
  omega

private def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [0, 10]⟩,
    ⟨.or, [1, 5]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [3, 13]⟩,
    ⟨.or, [2, 5]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [4, 16]⟩,
    ⟨.or, [11, 14]⟩, ⟨.or, [18, 17]⟩], 19⟩

set_option maxHeartbeats 2000000 in
theorem upper : HasCircuitSize 9 block 11 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    change witness.eval (List.ofFn x) = block x
    have inputs : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8] := by
      simp [List.ofFn_succ]
    have core_eq : core x =
        ((x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3) ||
          (x 2 && x 4) || (x 3 && x 5) || (x 4 && x 5)) := rfl
    rw [inputs]
    simp [witness, Circuit.eval, Circuit.wires, GateOp.eval, List.getD_eq_getElem?_getD,
      block, leafAB, leafA, core_eq, Bool.and_or_distrib_left] <;> ac_rfl

end PnpResearch.ThreePendantCycle

#print axioms PnpResearch.ThreePendantCycle.lower_from_project
#print axioms PnpResearch.ThreePendantCycle.upper
