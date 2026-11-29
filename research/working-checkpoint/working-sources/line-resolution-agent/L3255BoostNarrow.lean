import PEqualNP.Defs
import Mathlib.Data.List.OfFn

namespace PEqualNP.Outside.L_meta_3255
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

def Program.boost {n s : ℕ} (P : Program (n+n) s) (q : ℕ)
    (H : ℕ → Set ((Fin n → Bool) × (Fin n → Bool)))
    (G : Set ((Fin n → Bool) × (Fin n → Bool))) (i : ℕ) :
    Set ((Fin n → Bool) × (Fin n → Bool)) :=
  if input : i < n+n then
    {z | P.read (Fin.append z.1 z.2) ⟨i, input.trans_le (Nat.le_add_right _ _)⟩ = true}
  else if i < n+n+q then H (i-(n+n))
  else if original : i-(n+n+q) < n+n+s then
    {z | P.read (Fin.append z.1 z.2) ⟨i-(n+n+q), original⟩ = true} ∪ G
  else ∅

theorem Program.boost_raw {n s : ℕ} (P : Program (n+n) s) (q : ℕ)
    (H : ℕ → Set ((Fin n → Bool) × (Fin n → Bool)))
    (G : Set ((Fin n → Bool) × (Fin n → Bool))) (i : ℕ) (hi : i < n+n) :
    P.boost q H G i =
      {z | P.read (Fin.append z.1 z.2) ⟨i, hi.trans_le (Nat.le_add_right _ _)⟩ = true} := by
  rw [Program.boost, dite_eq_left hi]

theorem Program.boost_point {n s : ℕ} (P : Program (n+n) s) (q : ℕ)
    (H : ℕ → Set ((Fin n → Bool) × (Fin n → Bool)))
    (G : Set ((Fin n → Bool) × (Fin n → Bool))) (p : Fin n) :
    P.boost q H G p.val = {z | z.1 p = true} := by
  have before : p.val < n+n := p.isLt.trans_le (Nat.le_add_right n n)
  rw [P.boost_raw q H G p.val before]
  have index : (⟨p.val, before.trans_le (Nat.le_add_right _ s)⟩ : Fin (n+n+s)) =
      Fin.castLE (Nat.le_add_right _ s) (Fin.castAdd n p) := Fin.ext rfl
  simp only [index, Program.read_input, Fin.append_left]

theorem Program.boost_line {n s : ℕ} (P : Program (n+n) s) (q : ℕ)
    (H : ℕ → Set ((Fin n → Bool) × (Fin n → Bool)))
    (G : Set ((Fin n → Bool) × (Fin n → Bool))) (l : Fin n) :
    P.boost q H G (n+l.val) = {z | z.2 l = true} := by
  have before : n+l.val < n+n := Nat.add_lt_add_left l.isLt n
  rw [P.boost_raw q H G (n+l.val) before]
  have index : (⟨n+l.val, before.trans_le (Nat.le_add_right _ s)⟩ : Fin (n+n+s)) =
      Fin.castLE (Nat.le_add_right _ s) (Fin.natAdd n l) := Fin.ext rfl
  simp only [index, Program.read_input, Fin.append_right]

theorem Program.boost_trigger {n s : ℕ} (P : Program (n+n) s) (q : ℕ)
    (H : ℕ → Set ((Fin n → Bool) × (Fin n → Bool)))
    (G : Set ((Fin n → Bool) × (Fin n → Bool))) (j : ℕ) (hj : j < q) :
    P.boost q H G (n+n+j) = H j := by
  have hpast : ¬ n+n+j < n+n := by omega
  have within : n+n+j < n+n+q := by omega
  rw [Program.boost, dite_eq_right hpast, ite_eq_left within]
  exact congrArg H (by omega)

theorem Program.boost_shift {n s : ℕ} (P : Program (n+n) s) (q : ℕ)
    (H : ℕ → Set ((Fin n → Bool) × (Fin n → Bool)))
    (G : Set ((Fin n → Bool) × (Fin n → Bool))) (k : Fin (n+n+s)) :
    P.boost q H G (n+n+q+k.val) = {z | P.read (Fin.append z.1 z.2) k = true} ∪ G := by
  have hpast : ¬ n+n+q+k.val < n+n := by omega
  have after : ¬ n+n+q+k.val < n+n+q := by omega
  have inside : n+n+q+k.val-(n+n+q) < n+n+s := by omega
  rw [Program.boost, dite_eq_right hpast, ite_eq_right after, dite_eq_left inside]
  have index : (⟨n+n+q+k.val-(n+n+q), inside⟩ : Fin (n+n+s)) = k :=
    Fin.ext (by change n+n+q+k.val-(n+n+q) = k.val; omega)
  rw [index]

theorem Program.boost_lift {n s : ℕ} (P : Program (n+n) s) (q : ℕ)
    (H : ℕ → Set ((Fin n → Bool) × (Fin n → Bool)))
    (G : Set ((Fin n → Bool) × (Fin n → Bool))) (hq : 0 < q)
    (last : P.boost q H G (n+n+q-1) = G) (k : ℕ) (hk : k < n+n) :
    let W := P.boost q H G
    ∃ a b : ℕ, max a b < n+n+q+k ∧ W (n+n+q+k) ∈ [W a ∪ W b, W a, ∅, W a ∩ W b] := by
  let W := P.boost q H G
  change W (n+n+q-1) = G at last
  have raw := P.boost_raw q H G k hk
  change W k = _ at raw
  have eq : W (n+n+q+k) = W k ∪ W (n+n+q-1) := by
    rw [last, raw]
    exact P.boost_shift q H G ⟨k, hk.trans_le (Nat.le_add_right _ _)⟩
  exact ⟨k, n+n+q-1, max_lt (by omega) (by omega), List.mem_cons.mpr (Or.inl eq)⟩

private theorem Program.boost_gate_parents {m s : ℕ} (P : Program m s) (j : Fin s) :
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

theorem Program.boost_gate {n s : ℕ} (P : Program (n+n) s) (q : ℕ)
    (H : ℕ → Set ((Fin n → Bool) × (Fin n → Bool)))
    (G : Set ((Fin n → Bool) × (Fin n → Bool))) (j : ℕ) (hj : j < s) :
    let W := P.boost q H G
    ∃ a b : ℕ, max a b < n+n+q+(n+n+j) ∧
      W (n+n+q+(n+n+j)) ∈ [W a ∪ W b, W a, ∅, W a ∩ W b] := by
  let W := P.boost q H G
  obtain ⟨op, a, b, before, values⟩ := P.boost_gate_parents ⟨j, hj⟩
  change max a.val b.val < n+n+j at before
  have bounds := max_lt_iff.mp before
  let a' := n+n+q+a.val
  let b' := n+n+q+b.val
  have out := P.boost_shift q H G ⟨n+n+j, by omega⟩
  have left := P.boost_shift q H G a
  have right := P.boost_shift q H G b
  change W (n+n+q+(n+n+j)) = _ at out
  change W a' = _ at left
  change W b' = _ at right
  refine ⟨a', b', max_lt (by dsimp [a']; omega) (by dsimp [b']; omega), ?_⟩
  change W (n+n+q+(n+n+j)) ∈ [W a' ∪ W b', W a', ∅, W a' ∩ W b']
  cases op with
  | and =>
    have eq : W (n+n+q+(n+n+j)) = W a' ∩ W b' := by
      rw [out, left, right]
      ext z
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, values, AOOp.eval, Bool.and_eq_true]
      tauto
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons.mpr (Or.inl eq))))
  | or =>
    have eq : W (n+n+q+(n+n+j)) = W a' ∪ W b' := by
      rw [out, left, right]
      ext z
      simp only [Set.mem_union, Set.mem_ofPred_eq, values, AOOp.eval, Bool.or_eq_true]
      tauto
    exact List.mem_cons.mpr (Or.inl eq)

theorem Program.read_zero {m s : ℕ} (P : Program m s) (i : Fin (m+s)) :
    P.read (fun _ => false) i = false := by
  induction P with
  | nil =>
    let j : Fin m := ⟨i.val, i.isLt⟩
    have eq : Fin.castLE (Nat.le_add_right m 0) j = i := Fin.ext rfl
    rw [← eq, Program.read_input]
  | @push s Q op l r ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change (Q.push op l r).read (fun _ => false) (Fin.last (m+s)) = false
      rw [Program.read_new, ih l, ih r]
      cases op <;> rfl
    · rw [Program.read_old, ih]

private theorem append_false_pair {n : ℕ} :
    Fin.append (fun _ : Fin n => false) (fun _ : Fin n => false) = (fun _ => false) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · exact Fin.append_left _ _ l
  · exact Fin.append_right _ _ r

theorem Program.boost_raw_zero {n s : ℕ} (P : Program (n+n) s) (q : ℕ)
    (H : ℕ → Set ((Fin n → Bool) × (Fin n → Bool)))
    (G : Set ((Fin n → Bool) × (Fin n → Bool))) (i : ℕ) (hi : i < n+n) :
    (fun _ => false, fun _ => false) ∉ P.boost q H G i := by
  rw [P.boost_raw q H G i hi]
  simp only [Set.mem_ofPred_eq, append_false_pair, Program.read_zero, Bool.false_eq_true, not_false_eq_true]

theorem Program.boost_shift_zero {n s : ℕ} (P : Program (n+n) s) (q : ℕ)
    (H : ℕ → Set ((Fin n → Bool) × (Fin n → Bool)))
    (G : Set ((Fin n → Bool) × (Fin n → Bool))) (k : Fin (n+n+s))
    (zero : (fun _ => false, fun _ => false) ∉ G) :
    (fun _ => false, fun _ => false) ∉ P.boost q H G (n+n+q+k.val) := by
  rw [P.boost_shift q H G k]
  simpa only [Set.mem_union, Set.mem_ofPred_eq, append_false_pair, Program.read_zero,
    Bool.false_eq_true, false_or] using zero

#print axioms Program.boost_gate
#print axioms Program.boost_shift_zero
end Refute2003
end PEqualNP.Outside.L_meta_3255
