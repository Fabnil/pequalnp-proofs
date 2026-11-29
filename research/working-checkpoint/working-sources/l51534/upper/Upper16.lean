import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_51534.Upper

open PEqualNP.CircuitLowerBounds

def edges : List Nat :=
  [0, 3, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7]

def target (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edges.length / 2,
    (List.ofFn x).getD (edges.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2 * i + 1) 0) false = true)

def gates : List Gate :=
  [⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 2]⟩,
   ⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [6, 11]⟩,
   ⟨.or, [10, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [7, 18]⟩,
   ⟨.or, [12, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 19]⟩]

private def row (r : Nat) (i : Fin 8) : Bool := r.testBit i.val

private theorem check_block (high : Fin 16) : ∀ low : Fin 16,
    (Circuit.mk gates 23).eval (List.ofFn (row (16 * high.val + low.val))) =
      target (row (16 * high.val + low.val)) := by
  fin_cases high <;> decide +kernel

theorem eval_gates (x : Fin 8 → Bool) : (Circuit.mk gates 23).eval (List.ofFn x) = target x := by
  let packed := BitVec.ofBoolListLE (List.ofFn x)
  let r := packed.toNat
  have small : r < 256 := by
    simpa [r] using packed.isLt
  have unpack : row r = x := by
    funext i
    change packed.getLsbD i.val = x i
    simp only [packed, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
    have hi : i.val < (List.ofFn x).length := by simp
    rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
  let high : Fin 16 := ⟨r / 16, by omega⟩
  let low : Fin 16 := ⟨r % 16, by omega⟩
  have reconstruct : 16 * high.val + low.val = r := Nat.div_add_mod r 16
  simpa only [reconstruct, unpack] using check_block high low

theorem fanIn_gates : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  simp only [gates, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem exists_upper16 :
    ∃ (gs : List Gate) (o : Nat),
      (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length ≤ 16 ∧
      ∀ x : Fin 8 → Bool, (Circuit.mk gs o).eval (List.ofFn x) = target x :=
  ⟨gates, 23, fanIn_gates, by decide, eval_gates⟩

end PEqualNP.Outside.L_meta_51534.Upper
