import PEqualNP.Defs
import Mathlib.Data.List.OfFn

namespace PEqualNP.Outside.L_meta_3253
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

def Program.replay7 {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool)))
    (i : ℕ) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  if input : i < n+n then
    {z | P.read (Fin.append z.1 z.2) ⟨i, input.trans_le (Nat.le_add_right _ _)⟩ = true}
  else if grafted : i < n+n+7 then
    V ⟨i-(n+n), by omega⟩
  else if original : i-7 < n+n+s then
    {z | P.read (Fin.append z.1 z.2) ⟨i-7, original⟩ = true}
  else ∅

theorem Program.replay7_point {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool))) (p : Fin n) :
    P.replay7 V p.val = {z | z.1 p = true} := by
  have before : p.val < n+n := p.isLt.trans_le (Nat.le_add_right n n)
  rw [Program.replay7, dite_eq_left before]
  have index : (⟨p.val, before.trans_le (Nat.le_add_right _ s)⟩ : Fin (n+n+s)) =
      Fin.castLE (Nat.le_add_right _ s) (Fin.castAdd n p) := Fin.ext rfl
  simp only [index, Program.read_input, Fin.append_left]

theorem Program.replay7_line {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool))) (l : Fin n) :
    P.replay7 V (n+l.val) = {z | z.2 l = true} := by
  have before : n+l.val < n+n := Nat.add_lt_add_left l.isLt n
  rw [Program.replay7, dite_eq_left before]
  have index : (⟨n+l.val, before.trans_le (Nat.le_add_right _ s)⟩ : Fin (n+n+s)) =
      Fin.castLE (Nat.le_add_right _ s) (Fin.natAdd n l) := Fin.ext rfl
  simp only [index, Program.read_input, Fin.append_right]

theorem Program.replay7_prefix {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool))) (j : Fin 7) :
    P.replay7 V (n+n+j.val) = V j := by
  have hpast : ¬ n+n+j.val < n+n := by omega
  have hprefix : n+n+j.val < n+n+7 := by omega
  rw [Program.replay7, dite_eq_right hpast, dite_eq_left hprefix]
  apply congrArg V
  apply Fin.ext
  change n+n+j.val-(n+n) = j.val
  omega

theorem Program.replay7_old {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool))) (i : Fin (n+n+s)) :
    P.replay7 V (if i.val < n+n then i.val else i.val+7) =
      {z | P.read (Fin.append z.1 z.2) i = true} := by
  by_cases input : i.val < n+n
  · rw [ite_eq_left input, Program.replay7, dite_eq_left input]
  · rw [ite_eq_right input]
    have hpast : ¬ i.val+7 < n+n := by omega
    have hprefix : ¬ i.val+7 < n+n+7 := by omega
    have hsub : i.val+7-7 = i.val := Nat.add_sub_cancel _ _
    have hwire : i.val+7-7 < n+n+s := by rw [hsub]; exact i.isLt
    rw [Program.replay7, dite_eq_right hpast, dite_eq_right hprefix, dite_eq_left hwire]
    have index : (⟨i.val+7-7, hwire⟩ : Fin (n+n+s)) = i := Fin.ext hsub
    rw [index]

private theorem Program.replay7_gate_parents {m s : ℕ} (P : Program m s) (j : Fin s) :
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

theorem Program.replay7_gate {n s : ℕ} (P : Program (n+n) s)
    (V : Fin 7 → Set ((Fin n → Bool) × (Fin n → Bool))) (j : ℕ) (hj : j < s) :
    let W := P.replay7 V
    ∃ a b : ℕ, max a b < n+n+7+j ∧ W (n+n+7+j) ∈ [W a ∪ W b, W a, ∅, W a ∩ W b] := by
  let W := P.replay7 V
  obtain ⟨op, a, b, before, values⟩ := P.replay7_gate_parents ⟨j, hj⟩
  let a' := if a.val < n+n then a.val else a.val+7
  let b' := if b.val < n+n then b.val else b.val+7
  change max a.val b.val < n+n+j at before
  have bounds := max_lt_iff.mp before
  have limA : a' ≤ a.val+7 := by dsimp [a']; split <;> omega
  have limB : b' ≤ b.val+7 := by dsimp [b']; split <;> omega
  have reindex : (if n+n+j < n+n then n+n+j else n+n+j+7) = n+n+7+j := by
    rw [ite_eq_right (by omega)]
    omega
  have out : W (n+n+7+j) = {z | P.read (Fin.append z.1 z.2) ⟨n+n+j, by omega⟩ = true} := by
    rw [← reindex]
    exact P.replay7_old V ⟨n+n+j, by omega⟩
  have left : W a' = {z | P.read (Fin.append z.1 z.2) a = true} := P.replay7_old V a
  have right : W b' = {z | P.read (Fin.append z.1 z.2) b = true} := P.replay7_old V b
  refine ⟨a', b', max_lt (by omega) (by omega), ?_⟩
  change W (n+n+7+j) ∈ [W a' ∪ W b', W a', ∅, W a' ∩ W b']
  cases op with
  | and =>
    have eq : W (n+n+7+j) = W a' ∩ W b' := by
      rw [out, left, right]
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, values, AOOp.eval, Bool.and_eq_true]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons.mpr (Or.inl eq))))
  | or =>
    have eq : W (n+n+7+j) = W a' ∪ W b' := by
      rw [out, left, right]
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union, values, AOOp.eval, Bool.or_eq_true]
    exact List.mem_cons.mpr (Or.inl eq)

#print axioms Program.replay7_gate
end Refute2003
end PEqualNP.Outside.L_meta_3253
