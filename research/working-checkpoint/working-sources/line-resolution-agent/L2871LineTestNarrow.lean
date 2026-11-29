import PEqualNP.Defs
import Mathlib.Data.List.OfFn

namespace PEqualNP.Outside.L_meta_2871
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

def Program.Ordered {m s : ℕ} (P : Program m s) : Prop :=
  ∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), P.gates[j]? = some g →
    ∃ a b : ℕ, g.inputs = [a, b] ∧ a < b ∧ b < m+j

theorem Program.ordered_push {m s : ℕ} (P : Program m s) (h : P.Ordered)
    (op : AOOp) (a b : Fin (m+s)) (hab : a.val < b.val) : (P.push op a b).Ordered := by
  intro j g lookup
  change (P.gates ++ [mkGate op a b])[j]? = some g at lookup
  by_cases old : j < s
  · rw [List.getElem?_append_left (by simpa using old)] at lookup
    exact h j g lookup
  · have inRange : j < s+1 := by
      by_contra! outside
      have miss : (P.gates ++ [mkGate op a b]).length ≤ j := by simpa using outside
      rw [List.getElem?_eq_none miss] at lookup
      cases lookup
    have index : j = s := by omega
    subst j
    rw [List.getElem?_append_right (by simp), Program.gates_length, Nat.sub_self] at lookup
    change some (mkGate op a b) = some g at lookup
    have gateEq := Option.some.inj lookup
    subst g
    exact ⟨a.val, b.val, rfl, hab, b.isLt⟩

private theorem AOOp.ordered_idem (op : AOOp) (a : Bool) : op.eval a a = a := by
  cases op <;> cases a <;> rfl

private theorem AOOp.ordered_swap (op : AOOp) (a b : Bool) : op.eval a b = op.eval b a := by
  cases op <;> cases a <;> cases b <;> rfl

/-- Sort the parents of every gate and replace gates with repeated parents by their common wire. -/
theorem Program.normalize_ordered {m s : ℕ} (P : Program m s) :
    ∃ t ≤ s, ∃ (Q : Program m t) (f : Fin (m+s) → Fin (m+t)),
      Q.Ordered ∧ ∀ x i, Q.read x (f i) = P.read x i := by
  induction P with
  | nil =>
    refine ⟨0, le_rfl, .nil, id, ?_, fun _ _ => rfl⟩
    intro j g lookup
    simp [Program.gates] at lookup
  | @push s P op l r ih =>
    obtain ⟨t, within, Q, f, ordered, values⟩ := ih
    let a := f l
    let b := f r
    have source (x : Fin m → Bool) :
        (P.push op l r).read x (Fin.last (m+s)) = op.eval (Q.read x a) (Q.read x b) := by
      rw [Program.read_new]
      simp only [a, b, values]
    by_cases same : a = b
    · let map : Fin (m+(s+1)) → Fin (m+t) := Fin.lastCases a f
      refine ⟨t, within.trans (Nat.le_succ s), Q, map, ordered, ?_⟩
      intro x i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · change Q.read x (Fin.lastCases a f (Fin.last (m+s))) =
          (P.push op l r).read x (Fin.last (m+s))
        rw [Fin.lastCases_last, source, ← same, AOOp.ordered_idem]
      · change Q.read x (Fin.lastCases a f k.castSucc) = (P.push op l r).read x k.castSucc
        rw [Fin.lastCases_castSucc, Program.read_old, values]
    · let lo := if a < b then a else b
      let hi := if a < b then b else a
      have ascending : lo.val < hi.val := by
        change lo < hi
        by_cases order : a < b
        · simp [lo, hi, order]
        · have reverse : b < a := lt_of_le_of_ne (le_of_not_gt order) (Ne.symm same)
          simpa [lo, hi, order] using reverse
      have reorder (x : Fin m → Bool) :
          op.eval (Q.read x lo) (Q.read x hi) = op.eval (Q.read x a) (Q.read x b) := by
        by_cases order : a < b
        · simp [lo, hi, order]
        · simpa [lo, hi, order] using AOOp.ordered_swap op (Q.read x b) (Q.read x a)
      let map : Fin (m+(s+1)) → Fin (m+(t+1)) :=
        Fin.lastCases (Fin.last (m+t)) (fun k => (f k).castSucc)
      refine ⟨t+1, Nat.succ_le_succ within, Q.push op lo hi, map,
        Q.ordered_push ordered op lo hi ascending, ?_⟩
      intro x i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · change (Q.push op lo hi).read x
            (Fin.lastCases (Fin.last (m+t)) (fun k : Fin (m+s) => (f k).castSucc) (Fin.last (m+s))) =
          (P.push op l r).read x (Fin.last (m+s))
        rw [Fin.lastCases_last, Program.read_new, source, reorder]
      · change (Q.push op lo hi).read x
            (Fin.lastCases (Fin.last (m+t)) (fun j : Fin (m+s) => (f j).castSucc) k.castSucc) =
          (P.push op l r).read x k.castSucc
        rw [Fin.lastCases_castSucc, Program.read_old, Program.read_old, values]

/-- Append the gates `L`, `F ∨ L`, and `F ∧ (F ∨ L)`, where `L` conjoins two line inputs. -/
theorem Program.append_line_test {n s : ℕ} (P : Program (n+n) s) (w : Fin (n+n+s))
    (ordered : P.Ordered) (width : 2 ≤ n) :
    ∃ (Q : Program (n+n) (s+3)) (v : Fin (n+n+(s+3))),
      Q.Ordered ∧ (∀ z, Q.read z v = P.read z w) ∧
      ∃ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate),
        Q.gates[j]? = some g ∧ g.op = .and ∧
        ∀ a ∈ g.inputs, ∃ x : Fin n → Bool,
          ((Q.toCircuit v).wires (List.ofFn x ++ List.replicate n false)).getD a false ≠
            ((Q.toCircuit v).wires (List.ofFn x ++ List.replicate n true)).getD a false := by
  let l₀ : Fin n := ⟨0, by omega⟩
  let l₁ : Fin n := ⟨1, by omega⟩
  let a := Fin.castLE (Nat.le_add_right (n+n) s) (Fin.natAdd n l₀)
  let b := Fin.castLE (Nat.le_add_right (n+n) s) (Fin.natAdd n l₁)
  let R := P.push .and a b
  let L := Fin.last (n+n+s)
  let T := R.push .or w.castSucc L
  let U := Fin.last (n+n+(s+1))
  let Q := T.push .and w.castSucc.castSucc U
  let v := Fin.last (n+n+(s+2))
  have firstOrder : a.val < b.val := by change n+0 < n+1; omega
  have orderR : R.Ordered := P.ordered_push ordered .and a b firstOrder
  have orderT : T.Ordered := R.ordered_push orderR .or w.castSucc L w.isLt
  have lastOrder : w.castSucc.castSucc.val < U.val := by
    change w.val < n+n+(s+1)
    have bound := w.isLt
    omega
  have orderQ : Q.Ordered := T.ordered_push orderT .and w.castSucc.castSucc U lastOrder
  have preserves (z : Fin (n+n) → Bool) : Q.read z v = P.read z w := by
    have first : R.read z w.castSucc = P.read z w := P.read_old z .and a b w
    have second : T.read z w.castSucc.castSucc = P.read z w :=
      (R.read_old z .or w.castSucc L w.castSucc).trans first
    have union : T.read z U = (P.read z w || R.read z L) := by
      calc
        T.read z U = AOOp.or.eval (R.read z w.castSucc) (R.read z L) :=
          R.read_new z .or w.castSucc L
        _ = _ := by simp only [first, AOOp.eval]
    calc
      Q.read z v = AOOp.and.eval (T.read z w.castSucc.castSucc) (T.read z U) :=
        T.read_new z .and w.castSucc.castSucc U
      _ = P.read z w := by
        rw [second, union]
        cases P.read z w <;> rfl
  have lookup : Q.gates[s]? = some (mkGate .and a b) := by
    change (T.gates ++ [mkGate .and w.castSucc.castSucc U])[s]? = _
    rw [List.getElem?_append_left (by rw [Program.gates_length]; omega)]
    change (R.gates ++ [mkGate .or w.castSucc L])[s]? = _
    rw [List.getElem?_append_left (by rw [Program.gates_length]; omega)]
    change (P.gates ++ [mkGate .and a b])[s]? = _
    rw [List.getElem?_append_right (by simp), Program.gates_length, Nat.sub_self]
    rfl
  have lineRead (x y : Fin n → Bool) (l : Fin n) :
      ((Q.toCircuit v).wires (List.ofFn x ++ List.ofFn y)).getD (n+l.val) false = y l := by
    rw [← List.ofFn_fin_append, Q.toCircuit_wires]
    change Q.read (Fin.append x y)
      (Fin.castLE (Nat.le_add_right (n+n) (s+3)) (Fin.natAdd n l)) = y l
    rw [Program.read_input, Fin.append_right]
  have lineSensitive (l : Fin n) : ∃ x : Fin n → Bool,
      ((Q.toCircuit v).wires (List.ofFn x ++ List.replicate n false)).getD (n+l.val) false ≠
        ((Q.toCircuit v).wires (List.ofFn x ++ List.replicate n true)).getD (n+l.val) false := by
    let x : Fin n → Bool := fun _ => false
    refine ⟨x, ?_⟩
    have low := lineRead x (fun _ => false) l
    have high := lineRead x (fun _ => true) l
    simp only [List.ofFn_const] at low high
    rw [low, high]
    decide
  refine ⟨Q, v, orderQ, preserves, s, mkGate .and a b, lookup, rfl, ?_⟩
  intro k member
  have atLine : k = a.val ∨ k = b.val := by simpa [mkGate] using member
  rcases atLine with rfl | rfl
  · exact lineSensitive l₀
  · exact lineSensitive l₁

#print axioms Program.append_line_test
end Refute2003
end PEqualNP.Outside.L_meta_2871
