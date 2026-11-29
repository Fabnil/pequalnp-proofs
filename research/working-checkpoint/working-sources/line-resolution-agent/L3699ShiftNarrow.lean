import PEqualNP.Defs
import Mathlib.Data.List.OfFn

namespace PEqualNP.Outside.L_meta_3699
namespace Refute2003

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm
open PEqualNP.MetaComplexity.NestedCover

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

theorem Program.valid_output (P : Program n s) (o : Fin (n+s)) :
    (P.toCircuit o).output < n+(P.toCircuit o).size := by
  simpa [toCircuit, Circuit.size] using o.isLt

theorem Program.gate_ops (P : Program n s) :
    ∀ g ∈ P.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 := by
  induction P with
  | nil => simp [gates]
  | @push s P op a b ih =>
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact ih g h
    · have he : g = mkGate op a b := by simpa using h
      subst g
      cases op <;> simp [mkGate, AOOp.compile]

theorem Program.gate_back (P : Program n s) :
    ∀ j < s, ∀ i ∈ (P.gates.getD j ⟨.or, []⟩).inputs, i < n+j := by
  induction P with
  | nil => simp
  | @push s P op a b ih =>
    intro j hj i hi
    by_cases h : j < s
    · rw [gates, List.getD_append _ _ _ _ (by simpa using h)] at hi
      exact ih j h i hi
    · have hej : j = s := by omega
      subst j
      rw [gates, List.getD_append_right _ _ _ _ (by simp), gates_length,
        Nat.sub_self] at hi
      have hh : i = a.val ∨ i = b.val := by simpa [mkGate] using hi
      rcases hh with rfl | rfl
      · exact a.isLt
      · exact b.isLt

theorem Program.toCircuit_IsAO2 (P : Program n s) (o : Fin (n+s)) :
    IsAO2 n (P.toCircuit o) := by
  refine ⟨fun g hg => (P.gate_ops g hg).1, ?_, fun g hg => (P.gate_ops g hg).2⟩
  intro j hj i hi
  exact P.gate_back j (by simpa [toCircuit] using hj) i hi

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

theorem Program.toCircuit_wires (P : Program n s) (x : Fin n → Bool)
    (o : Fin (n+s)) : (P.toCircuit o).wires (List.ofFn x) = P.wires x := by
  induction P with
  | nil => rfl
  | @push s P op l r ih =>
    have h : (P.toCircuit l).wires (List.ofFn x) = P.wires x := ih l
    change P.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (List.ofFn x) = P.wires x at h
    simp only [toCircuit, Circuit.wires, gates, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h]
    simp only [mkGate, List.map_cons, List.map_nil, AOOp.eval_compile, wires]

theorem Program.toCircuit_eval (P : Program n s) (x : Fin n → Bool)
    (o : Fin (n+s)) : (P.toCircuit o).eval (List.ofFn x) = P.read x o := by
  simp only [Circuit.eval, toCircuit_wires]
  rfl

/-- Run `B` first, then replay `P` with each old wire index increased by `m`. -/
def Program.shiftFrom {m s : ℕ} (P : Program m s) (B : Program m m) : Program m (m+s) :=
  match P with
  | .nil => B
  | .push Q op a b => (Q.shiftFrom B).push op (Fin.natAdd m a) (Fin.natAdd m b)

theorem Program.shiftFrom_read {m s : ℕ} (P : Program m s) (B : Program m m)
    (copied : ∀ (x : Fin m → Bool) (i : Fin m), B.read x (Fin.natAdd m i) = x i)
    (x : Fin m → Bool) (a : Fin (m+s)) :
    (P.shiftFrom B).read x (Fin.natAdd m a) = P.read x a := by
  induction P with
  | nil =>
    let i : Fin m := ⟨a.val, a.isLt⟩
    have eq : Fin.castLE (Nat.le_add_right m 0) i = a := Fin.ext rfl
    have input : (Program.nil : Program m 0).read x a = x i := by
      rw [← eq, Program.read_input]
    exact (copied x i).trans input.symm
  | @push t Q op l r ih =>
    refine Fin.lastCases ?_ (fun j => ?_) a
    · have index : Fin.natAdd m (Fin.last (m+t)) = Fin.last (m+(m+t)) := Fin.ext rfl
      change ((Q.shiftFrom B).push op (Fin.natAdd m l) (Fin.natAdd m r)).read x
          (Fin.natAdd m (Fin.last (m+t))) = (Q.push op l r).read x (Fin.last (m+t))
      rw [index, Program.read_new, Program.read_new, ih l, ih r]
    · have index : Fin.natAdd m j.castSucc = (Fin.natAdd m j).castSucc := Fin.ext rfl
      change ((Q.shiftFrom B).push op (Fin.natAdd m l) (Fin.natAdd m r)).read x
          (Fin.natAdd m j.castSucc) = (Q.push op l r).read x j.castSucc
      rw [index, Program.read_old, Program.read_old, ih]

/-- A direct use of an original input must occur in the prefix `B`. -/
theorem Program.shiftFrom_raw {m s : ℕ} (P : Program m s) (B : Program m m)
    (i : Fin m) (j : ℕ) (hj : j < m+s)
    (used : i.val ∈ ((P.shiftFrom B).gates.getD j ⟨.or, []⟩).inputs) :
    j < m ∧ i.val ∈ (B.gates.getD j ⟨.or, []⟩).inputs := by
  induction P generalizing j with
  | nil => exact ⟨hj, used⟩
  | @push t Q op l r ih =>
    change i.val ∈ (((Q.shiftFrom B).gates ++
      [mkGate op (Fin.natAdd m l) (Fin.natAdd m r)]).getD j ⟨.or, []⟩).inputs at used
    by_cases old : j < m+t
    · rw [List.getD_append _ _ _ _ (by simpa using old)] at used
      exact ih j old used
    · have last : j = m+t := by omega
      subst j
      rw [List.getD_append_right _ _ _ _ (by simp), Program.gates_length, Nat.sub_self] at used
      change i.val ∈ [m+l.val, m+r.val] at used
      simp only [List.mem_cons, List.not_mem_nil, or_false] at used
      have raw := i.isLt
      rcases used with he | he <;> omega

#print axioms Program.shiftFrom_read
#print axioms Program.shiftFrom_raw
end Refute2003
end PEqualNP.Outside.L_meta_3699
