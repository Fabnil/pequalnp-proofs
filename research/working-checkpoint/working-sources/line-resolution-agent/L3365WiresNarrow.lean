import PEqualNP.Defs
import Mathlib.Data.List.OfFn

namespace PEqualNP.Outside.L_meta_3365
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

def Program.wireSupport {n s : ℕ} (P : Program (n+n) s) (i : ℕ) :
    Set ((Fin n → Bool) × (Fin n → Bool)) :=
  {z | (P.wires (Fin.append z.1 z.2)).getD i false = true}

theorem Program.wireSupport_read {n s : ℕ} (P : Program (n+n) s) (i : Fin (n+n+s)) :
    P.wireSupport i.val = {z | P.read (Fin.append z.1 z.2) i = true} :=
  rfl

theorem Program.wireSupport_point {n s : ℕ} (P : Program (n+n) s) (p : Fin n) :
    P.wireSupport p.val = {z | z.1 p = true} := by
  let i := Fin.castLE (Nat.le_add_right (n+n) s) (Fin.castAdd n p)
  change P.wireSupport i.val = _
  rw [P.wireSupport_read i]
  simp only [i, Program.read_input, Fin.append_left]

theorem Program.wireSupport_line {n s : ℕ} (P : Program (n+n) s) (l : Fin n) :
    P.wireSupport (n+l.val) = {z | z.2 l = true} := by
  let i := Fin.castLE (Nat.le_add_right (n+n) s) (Fin.natAdd n l)
  change P.wireSupport i.val = _
  rw [P.wireSupport_read i]
  simp only [i, Program.read_input, Fin.append_right]

private theorem Program.wireSupport_gate_parents {m s : ℕ} (P : Program m s) (j : Fin s) :
    ∃ (op : AOOp) (a b : Fin (m+s)), max a.val b.val < m+j.val ∧
      ∀ x, P.read x ⟨m+j.val, by omega⟩ = op.eval (P.read x a) (P.read x b) := by
  induction P with
  | nil => exact j.elim0
  | @push s Q op l r ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · refine ⟨op, l.castSucc, r.castSucc, max_lt l.isLt r.isLt, ?_⟩
      intro x
      change (Q.push op l r).read x (Fin.last (m+s)) =
        op.eval ((Q.push op l r).read x l.castSucc) ((Q.push op l r).read x r.castSucc)
      rw [Program.read_new, Program.read_old, Program.read_old]
    · obtain ⟨code, a, b, before, values⟩ := ih k
      refine ⟨code, a.castSucc, b.castSucc, before, ?_⟩
      intro x
      change (Q.push op l r).read x ((⟨m+k.val, by omega⟩ : Fin (m+s)).castSucc) =
        code.eval ((Q.push op l r).read x a.castSucc) ((Q.push op l r).read x b.castSucc)
      rw [Program.read_old, Program.read_old, Program.read_old, values]

theorem Program.wireSupport_step {n s : ℕ} (P : Program (n+n) s) (j : ℕ) (hj : j < s) :
    ∃ a b : ℕ, a < n+n+j ∧ b < n+n+j ∧
      (P.wireSupport (n+n+j) = P.wireSupport a ∪ P.wireSupport b ∨
        P.wireSupport (n+n+j) = P.wireSupport a ∩ P.wireSupport b) := by
  obtain ⟨op, a, b, before, values⟩ := P.wireSupport_gate_parents ⟨j, hj⟩
  obtain ⟨left, right⟩ := max_lt_iff.mp before
  refine ⟨a.val, b.val, left, right, ?_⟩
  let out : Fin (n+n+s) := ⟨n+n+j, by omega⟩
  change P.wireSupport out.val = _ ∨ P.wireSupport out.val = _
  rw [P.wireSupport_read out, P.wireSupport_read a, P.wireSupport_read b]
  cases op with
  | and =>
    right
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, out, values, AOOp.eval, Bool.and_eq_true]
  | or =>
    left
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, out, values, AOOp.eval, Bool.or_eq_true]

#print axioms Program.wireSupport_step
end Refute2003
end PEqualNP.Outside.L_meta_3365
