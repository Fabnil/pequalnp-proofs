import PEqualNP.Defs.CircuitLowerBounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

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

@[simp] theorem Program.size_toCircuit (P : Program n s) (o : Fin (n+s)) :
    (P.toCircuit o).size = s := P.gates_length
theorem Program.appendSelf_rawUseCard {m s : Nat} (P : Program m s) (o : Fin (m + s))
    (internal : m ≤ o.val)
    (unique : ∀ (i : Fin m) (j : Nat), j < s →
      i.val ∈ (P.gates.getD j ⟨.or, []⟩).inputs → j = i.val) (i : Fin m) :
    let C := (P.push .and o o).toCircuit (Fin.last (m + s))
    Fintype.card {j : Fin C.size // i.val ∈ (C.gates.get j).inputs} ≤ 1 := by
  intro C
  have used (j : Fin C.size) (member : i.val ∈ (C.gates.get j).inputs) : j.val = i.val := by
    have useD : i.val ∈ (C.gates.getD j.val ⟨.or, []⟩).inputs := by
      rwa [List.getD_eq_get C.gates ⟨.or, []⟩ j]
    change i.val ∈ ((P.gates ++ [mkGate .and o o]).getD j.val ⟨.or, []⟩).inputs at useD
    by_cases old : j.val < s
    · rw [List.getD_append _ _ _ _ (by simpa using old)] at useD
      exact unique i j.val old useD
    · have bound : j.val < s + 1 := by
        simpa only [C, Program.size_toCircuit] using j.isLt
      have last : j.val = s := by omega
      rw [last, List.getD_append_right _ _ _ _ (by simp), Program.gates_length,
        Nat.sub_self] at useD
      have eq : i.val = o.val := by simpa [mkGate] using useD
      exact (Nat.ne_of_lt (i.isLt.trans_le internal) eq).elim
  apply Fintype.card_le_one_iff_subsingleton.mpr
  refine ⟨fun a b => ?_⟩
  apply Subtype.ext
  apply Fin.ext
  exact (used a.val a.property).trans (used b.val b.property).symm

#print axioms Program.appendSelf_rawUseCard
end Refute2003
