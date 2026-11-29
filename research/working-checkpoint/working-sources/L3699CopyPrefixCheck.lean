import PEqualNP.Defs
import Mathlib.Data.List.OfFn

namespace PEqualNP.Outside.L_meta_3699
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

def Program.wires (P : Program n s) (x : Fin n → Bool) : List Bool :=
  match P with
  | .nil => List.ofFn x
  | .push Q op a b =>
    let r := Q.wires x
    r ++ [op.eval (r.getD a.val false) (r.getD b.val false)]

@[simp] theorem Program.wires_length (P : Program n s) (x : Fin n → Bool) :
    (P.wires x).length = n+s := by
  induction P <;> simp_all [wires, Nat.add_assoc]

def Program.read (P : Program n s) (x : Fin n → Bool) (a : Fin (n+s)) : Bool :=
  (P.wires x).getD a.val false

theorem Program.read_input (P : Program n s) (x : Fin n → Bool) (a : Fin n) :
    P.read x (Fin.castLE (Nat.le_add_right n s) a) = x a := by
  induction P with
  | nil => simp [read, wires, List.getD_eq_getElem?_getD]
  | @push s P op l r ih =>
    unfold read at *
    simp only [wires, Fin.val_castLE]
    rw [List.getD_append _ _ _ _ (by rw [wires_length]; omega)]
    exact ih

theorem Program.read_old (P : Program n s) (x : Fin n → Bool) (op : AOOp)
    (l r a : Fin (n+s)) :
    (P.push op l r).read x (Fin.castSucc a) = P.read x a := by
  simp only [read, wires, Fin.val_castSucc]
  rw [List.getD_append _ _ _ _ (by simpa using a.isLt)]

theorem Program.read_new (P : Program n s) (x : Fin n → Bool) (op : AOOp)
    (l r : Fin (n+s)) :
    (P.push op l r).read x (Fin.last (n+s)) = op.eval (P.read x l) (P.read x r) := by
  simp only [read, wires, Fin.val_last]
  rw [List.getD_append_right _ _ _ _ (by simp), wires_length, Nat.sub_self]
  rfl

def Program.copyInputs (m : Nat) : (t : Nat) → t ≤ m → Program m t
  | 0, _ => .nil
  | t + 1, bound =>
    let input := Fin.castLE (Nat.le_add_right m t) (Fin.castLE bound (Fin.last t))
    (Program.copyInputs m t (Nat.le_of_succ_le bound)).push .or input input

theorem Program.copyInputs_read (m t : Nat) (bound : t ≤ m) (x : Fin m → Bool) (i : Fin t) :
    (Program.copyInputs m t bound).read x (Fin.natAdd m i) = x (Fin.castLE bound i) := by
  induction t with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Program.copyInputs, Fin.natAdd_last, Program.read_new, Program.read_input, AOOp.eval,
        Bool.or_self]
    · rw [Program.copyInputs, Fin.natAdd_castSucc, Program.read_old,
        ih (Nat.le_of_succ_le bound) j, Fin.castLE_castSucc]

theorem Program.copyInputs_raw (m t : Nat) (bound : t ≤ m) (i : Fin m) (j : Nat) (valid : j < t)
    (used : i.val ∈ ((Program.copyInputs m t bound).gates.getD j ⟨.or, []⟩).inputs) : j = i.val := by
  induction t with
  | zero => exact (Nat.not_lt_zero _ valid).elim
  | succ t ih =>
    rw [Program.copyInputs, Program.gates] at used
    by_cases prior : j < t
    · rw [List.getD_append _ _ _ _ (by rwa [Program.gates_length])] at used
      exact ih (Nat.le_of_succ_le bound) prior used
    · have same : j = t := by omega
      subst j
      rw [List.getD_append_right _ _ _ _ (by simp only [Program.gates_length, le_refl]), Program.gates_length,
        Nat.sub_self] at used
      change i.val ∈ [t, t] at used
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at used
      exact used.symm

end Refute2003
end PEqualNP.Outside.L_meta_3699
