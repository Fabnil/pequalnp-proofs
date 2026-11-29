import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_3476
namespace Refute2003

open PEqualNP.CircuitLowerBounds

inductive AOOp where
  | and
  | or

def AOOp.compile : AOOp → GateOp
  | .and => .and
  | .or => .or

def AOOp.eval : AOOp → Bool → Bool → Bool
  | .and => (· && ·)
  | .or => (· || ·)

theorem AOOp.eval_compile (op : AOOp) (a b : Bool) :
    op.compile.eval [a, b] = op.eval a b := by
  cases op <;> cases a <;> cases b <;> rfl

def mkGate (op : AOOp) (a b : Fin m) : Gate :=
  ⟨op.compile, [a.val, b.val]⟩

inductive Program (n : Nat) : Nat → Type
  | nil : Program n 0
  | push : Program n s → AOOp → Fin (n+s) → Fin (n+s) → Program n (s+1)

def Program.gates : Program n s → List Gate
  | .nil => []
  | .push P op a b => P.gates ++ [mkGate op a b]

@[simp] theorem Program.gates_length (P : Program n s) : P.gates.length = s := by
  induction P <;> simp_all [gates]

def Program.toCircuit (P : Program n s) (o : Fin (n+s)) : Circuit :=
  ⟨P.gates, o.val⟩

private theorem selfLine_fold_length {α β : Type*} (step : List α → β → α) (gs : List β) (ws : List α) :
    (gs.foldl (fun w g => w ++ [step w g]) ws).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem Program.appendSelf_lineSingle {m s : Nat} (P : Program m s) (o : Fin (m + s))
    (side : Nat → Bool) (p l : Nat)
    (zero : ((PEqualNP.ReadK.linearParts (P.toCircuit o) side
      ((List.range m).map fun i => i == p || i == l)).getD o.val (false, false)).1 = false) :
    PEqualNP.ReadK.lineSingle ((P.push .and o o).toCircuit (Fin.last (m + s))) m side p l = false := by
  let x := (List.range m).map fun i => i == p || i == l
  let w := PEqualNP.ReadK.linearParts (P.toCircuit o) side x
  let old := w.getD o.val (false, false)
  have first : old.1 = false := zero
  have len : w.length = m + s := by
    unfold w PEqualNP.ReadK.linearParts
    rw [selfLine_fold_length]
    simp only [x, Program.toCircuit, Program.gates_length, List.length_map, List.length_zipIdx, List.length_range]
  have step : PEqualNP.ReadK.linearParts ((P.push .and o o).toCircuit (Fin.last (m + s))) side x =
      w ++ [[old, old].foldl (fun (a b : Bool × Bool) => (a.1 && b.1, (a.1 && b.2) || (a.2 && b.1)))
        (true, false)] := by
    simp only [old, w, PEqualNP.ReadK.linearParts, Program.toCircuit, Program.gates, mkGate, AOOp.compile,
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
  change ((PEqualNP.ReadK.linearParts ((P.push .and o o).toCircuit (Fin.last (m + s))) side x).getD
    (m + s) (false, false)).2 = false
  rw [step, List.getD_append_right _ _ _ _ len.le, len, Nat.sub_self]
  simp [first]

end Refute2003
end PEqualNP.Outside.L_meta_3476
