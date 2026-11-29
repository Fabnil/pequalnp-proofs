import PEqualNP.Defs
import Mathlib.Data.List.OfFn

namespace PEqualNP.Outside.L_meta_1783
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

inductive Ref (m : Nat) where
  | const : Bool → Ref m
  | wire : Fin m → Ref m

def Ref.castLE (h : m ≤ k) : Ref m → Ref k
  | .const c => .const c
  | .wire w => .wire (Fin.castLE h w)

def Ref.read (P : Program n s) (x : Fin n → Bool) : Ref (n+s) → Bool
  | .const c => c
  | .wire w => P.read x w

inductive Extends : Program n s → Program n t → Prop
  | refl (P : Program n s) : Extends P P
  | more {P : Program n s} {Q : Program n t} (h : Extends P Q)
      (op : AOOp) (a b : Fin (n+t)) : Extends P (Q.push op a b)

theorem Extends.le {P : Program n s} {Q : Program n t} (h : Extends P Q) : s ≤ t := by
  induction h with
  | refl => exact le_rfl
  | more _ _ _ _ ih => exact ih.trans (Nat.le_succ _)

theorem Extends.trans {P : Program n s} {Q : Program n t} {R : Program n u}
    (h : Extends P Q) (h' : Extends Q R) : Extends P R := by
  induction h' with
  | refl => exact h
  | more _ op a b ih => exact ih h |>.more op a b

theorem Extends.read {P : Program n s} {Q : Program n t} (h : Extends P Q)
    (x : Fin n → Bool) (a : Fin (n+s)) :
    Q.read x (Fin.castLE (Nat.add_le_add_left h.le n) a) = P.read x a := by
  induction h with
  | refl => rfl
  | more hm op l r ih =>
    have he : Fin.castLE (Nat.add_le_add_left (hm.more op l r).le n) a =
        (Fin.castLE (Nat.add_le_add_left hm.le n) a).castSucc := Fin.ext rfl
    rw [he, Program.read_old, ih]

/-- Append exactly `t` OR gates, each reading the first input twice. -/
def Program.appendOrInputs (P : Program n s) (nonempty : 0 < n) : (t : ℕ) → Program n (s + t)
  | 0 => P
  | t + 1 =>
    let first : Fin (n + (s + t)) := ⟨0, nonempty.trans_le (Nat.le_add_right n _)⟩
    (P.appendOrInputs nonempty t).push .or first first

theorem Program.appendOrInputs_extends (P : Program n s) (nonempty : 0 < n) (t : ℕ) :
    Extends P (P.appendOrInputs nonempty t) := by
  induction t with
  | zero => exact Extends.refl P
  | succ _ ih => exact ih.more .or _ _

theorem Program.appendOrInputs_read (P : Program n s) (nonempty : 0 < n) (t : ℕ)
    (x : Fin n → Bool) (out : Fin (n + s)) :
    (P.appendOrInputs nonempty t).read x
        (Fin.castLE (Nat.add_le_add_left (Nat.le_add_right s t) n) out) = P.read x out :=
  (P.appendOrInputs_extends nonempty t).read x out

private theorem eval_mkGate_or_true_false (a b : Fin m) :
    (mkGate .or a b).op.eval [true, false] = true := rfl

theorem Program.appendOrInputs_count (P : Program n s) (nonempty : 0 < n) (t : ℕ) :
    ((P.appendOrInputs nonempty t).gates.filter (fun g => g.op.eval [true, false])).length =
      (P.gates.filter (fun g => g.op.eval [true, false])).length + t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [Program.appendOrInputs, Program.gates, List.filter_cons, eval_mkGate_or_true_false,
      ih, Nat.add_assoc]

theorem Program.appendOrInputs_count_ge (P : Program n s) (nonempty : 0 < n) (t : ℕ) :
    t ≤ ((P.appendOrInputs nonempty t).gates.filter (fun g => g.op.eval [true, false])).length := by
  rw [P.appendOrInputs_count nonempty t]
  omega

theorem Extends.readRef {P : Program n s} {Q : Program n t} (h : Extends P Q)
    (x : Fin n → Bool) (a : Ref (n+s)) :
    Ref.read Q x (a.castLE (Nat.add_le_add_left h.le n)) = Ref.read P x a := by
  cases a with
  | const c => rfl
  | wire a => exact h.read x a

structure Build (P : Program n s) (k : Nat) (O : Nat → Type) where
  stop : Nat
  prog : Program n stop
  prefixProof : Extends P prog
  bound : stop ≤ s+k
  out : O (n+stop)

def Build.liftRef {P : Program n s} {O : Nat → Type} {k : Nat}
    (r : Build P k O) (a : Ref (n+s)) : Ref (n+r.stop) :=
  a.castLE (Nat.add_le_add_left r.prefixProof.le n)

theorem Build.liftRef_read {P : Program n s} {O : Nat → Type} {k : Nat}
    (r : Build P k O) (x : Fin n → Bool) (a : Ref (n+s)) :
    Ref.read r.prog x (r.liftRef a) = Ref.read P x a :=
  r.prefixProof.readRef x a

def Build.pure (P : Program n s) (a : O (n+s)) : Build P k O :=
  ⟨s, P, .refl P, Nat.le_add_right s k, a⟩

def Build.bind {P : Program n s} {k j : Nat} {I O : Nat → Type}
    (a : Build P k I) (b : Build a.prog j O) : Build P (k+j) O :=
  ⟨b.stop, b.prog, a.prefixProof.trans b.prefixProof, by
    have h := Nat.add_le_add_right a.bound j
    have h' := b.bound
    omega, b.out⟩

def emit (P : Program n s) (op : AOOp) (a b : Ref (n+s)) : Build P 1 Ref :=
  match a, b with
  | .wire a, .wire b =>
    ⟨s+1, P.push op a b, (Extends.refl P).more op a b, le_rfl,
      .wire (Fin.last (n+s))⟩
  | .const a, .const b => .pure P (.const (op.eval a b))
  | .const false, .wire b => .pure P (match op with | .and => .const false | .or => .wire b)
  | .const true, .wire b => .pure P (match op with | .and => .wire b | .or => .const true)
  | .wire a, .const false => .pure P (match op with | .and => .const false | .or => .wire a)
  | .wire a, .const true => .pure P (match op with | .and => .wire a | .or => .const true)

theorem emit_correct (P : Program n s) (x : Fin n → Bool) (op : AOOp)
    (a b : Ref (n+s)) :
    let r := emit P op a b
    Ref.read r.prog x r.out = op.eval (Ref.read P x a) (Ref.read P x b) := by
  cases a with
  | const a =>
    cases b with
    | const b => simp [emit, Build.pure, Ref.read]
    | wire b => cases a <;> cases op <;> simp [emit, Build.pure, Ref.read, AOOp.eval]
  | wire a =>
    cases b with
    | const b => cases b <;> cases op <;> simp [emit, Build.pure, Ref.read, AOOp.eval]
    | wire b => exact P.read_new x op a b


private def Program.andFirstLines {n s : ℕ} (P : Program (n+n) s) :
    (q : ℕ) → q+1 ≤ n → Build P q Fin
  | 0, h => Build.pure P
      (Fin.castLE (Nat.le_add_right (n+n) s) (Fin.natAdd n ⟨0, by omega⟩))
  | q+1, h =>
    let last := P.andFirstLines q (by omega)
    let input := Fin.castLE (Nat.le_add_right (n+n) last.stop)
      (Fin.natAdd n ⟨q+1, by omega⟩)
    ⟨last.stop+1, last.prog.push .and last.out input, last.prefixProof.more .and last.out input,
      Nat.add_le_add_right last.bound 1, Fin.last (n+n+last.stop)⟩

private theorem Program.andFirstLines_stop {n s : ℕ} (P : Program (n+n) s)
    (q : ℕ) (h : q+1 ≤ n) : (P.andFirstLines q h).stop = s+q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [Program.andFirstLines, ih, Nat.add_assoc]

private theorem Program.andFirstLines_read {n s : ℕ} (P : Program (n+n) s)
    (q : ℕ) (h : q+1 ≤ n) (z : Fin (n+n) → Bool) :
    let r := P.andFirstLines q h
    r.prog.read z r.out = decide (∀ l : Fin n, l.val < q+1 → z (Fin.natAdd n l) = true) := by
  induction q with
  | zero =>
    simp only [Program.andFirstLines, Build.pure, Program.read_input]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro trueZero l hl
      have eql : l = (⟨0, by omega⟩ : Fin n) := Fin.ext (by change l.val = 0; omega)
      simpa only [eql] using trueZero
    · intro all
      exact all ⟨0, by omega⟩ (by change 0 < 0+1; omega)
  | succ q ih =>
    simp only [Program.andFirstLines, Program.read_new, Program.read_input, AOOp.eval]
    rw [ih (by omega), Bool.eq_iff_iff, Bool.and_eq_true]
    simp only [decide_eq_true_iff]
    constructor
    · rintro ⟨earlier, last⟩ l hl
      by_cases before : l.val < q+1
      · exact earlier l before
      · have eq : l = (⟨q+1, by omega⟩ : Fin n) := Fin.ext (by change l.val = q+1; omega)
        simpa only [eq] using last
    · intro all
      exact ⟨fun l hl => all l (by omega), all ⟨q+1, by omega⟩ (by simp)⟩

/-- Append the conjunction of the first `q+1` line inputs and OR it with the old output. -/
def Program.appendFirstLinesOr {n s : ℕ} (P : Program (n+n) s) (w : Fin (n+n+s))
    (q : ℕ) (h : q+1 ≤ n) : Build P (q+1) Fin :=
  let r := P.andFirstLines q h
  let old := Fin.castLE (Nat.add_le_add_left r.prefixProof.le (n+n)) w
  ⟨r.stop+1, r.prog.push .or old r.out, r.prefixProof.more .or old r.out,
    Nat.add_le_add_right r.bound 1, Fin.last (n+n+r.stop)⟩

theorem Program.appendFirstLinesOr_stop {n s : ℕ} (P : Program (n+n) s) (w : Fin (n+n+s))
    (q : ℕ) (h : q+1 ≤ n) : (P.appendFirstLinesOr w q h).stop = s+(q+1) := by
  simp [Program.appendFirstLinesOr, Program.andFirstLines_stop, Nat.add_assoc]

theorem Program.appendFirstLinesOr_read {n s : ℕ} (P : Program (n+n) s) (w : Fin (n+n+s))
    (q : ℕ) (h : q+1 ≤ n) (z : Fin (n+n) → Bool) :
    let r := P.appendFirstLinesOr w q h
    r.prog.read z r.out =
      (P.read z w || decide (∀ l : Fin n, l.val < q+1 → z (Fin.natAdd n l) = true)) := by
  simp only [Program.appendFirstLinesOr, Program.read_new, AOOp.eval, Program.andFirstLines_read]
  rw [(P.andFirstLines q h).prefixProof.read z w]

theorem Program.appendFirstLinesOr_eval {n s : ℕ} (P : Program (n+n) s) (w : Fin (n+n+s))
    (q : ℕ) (h : q+1 ≤ n) (z : Fin (n+n) → Bool) :
    let r := P.appendFirstLinesOr w q h
    (r.prog.toCircuit r.out).eval (List.ofFn z) =
      ((P.toCircuit w).eval (List.ofFn z) ||
        decide (∀ l : Fin n, l.val < q+1 → z (Fin.natAdd n l) = true)) := by
  simpa only [Program.toCircuit_eval] using P.appendFirstLinesOr_read w q h z

theorem Program.appendFirstLinesOr_exists {n s : ℕ} (P : Program (n+n) s) (w : Fin (n+n+s))
    (q : ℕ) (h : q+1 ≤ n) : ∃ t ≤ q+1,
    ∃ (Q : Program (n+n) (s+t)) (v : Fin (n+n+(s+t))), ∀ z,
      Q.read z v = (P.read z w || decide (∀ l : Fin n, l.val < q+1 → z (Fin.natAdd n l) = true)) := by
  let r := P.appendFirstLinesOr w q h
  refine ⟨q+1, le_rfl, ?_⟩
  rw [← P.appendFirstLinesOr_stop w q h]
  exact ⟨r.prog, r.out, P.appendFirstLinesOr_read w q h⟩

#print axioms Program.appendFirstLinesOr_exists
end Refute2003
end PEqualNP.Outside.L_meta_1783
