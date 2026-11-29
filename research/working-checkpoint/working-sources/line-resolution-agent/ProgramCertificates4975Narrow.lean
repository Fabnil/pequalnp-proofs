import PEqualNP.Defs
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.BigOperators.Fin


namespace PEqualNP.Outside.L_meta_4975.Certificate

inductive Gate where
  | empty
  | disj (a b : ℕ)
  | conj (a b : ℕ)

def Gate.Before (gate : Gate) (i : ℕ) : Prop :=
  match gate with
  | .empty => True
  | .disj a b | .conj a b => a < i ∧ b < i

def Gate.value (gate : Gate) (wires : ℕ → Bool) : Bool :=
  match gate with
  | .empty => false
  | .disj a b => wires a || wires b
  | .conj a b => wires a && wires b

def Gate.certificate (gate : Gate) (takeLeft : Bool) (wires : ℕ → Finset ℕ) : Finset ℕ :=
  match gate with
  | .empty => ∅
  | .disj a b => wires a ∪ wires b
  | .conj a b => if takeLeft = true then wires a else wires b

structure Trace (n s : ℕ) where
  gate : Fin s → Gate
  before : ∀ j, (gate j).Before (n + j.val)
  value : (ℕ → Bool) → ℕ → Bool
  cert : (Fin s → Bool) → ℕ → Finset ℕ
  valueInput : ∀ x i, i < n → value x i = x i
  certInput : ∀ σ i, i < n → cert σ i = {i}
  valueGate : ∀ x j, value x (n + j.val) = (gate j).value (value x)
  certGate : ∀ σ j, cert σ (n + j.val) = (gate j).certificate (σ j) (cert σ)

def falseInputs (n : ℕ) (x : ℕ → Bool) : Finset ℕ :=
  (Finset.range n).filter (fun i => x i = false)

/-- The same switch at each gate works for every false output. -/
def Trace.rejectSwitch {n s : ℕ} (C : Trace n s) (x : ℕ → Bool) : Fin s → Bool :=
  fun j => match C.gate j with
    | .conj a _ => !(C.value x a)
    | _ => false

theorem Trace.cert_sound {n s : ℕ} (C : Trace n s) (x : ℕ → Bool)
    (σ : Fin s → Bool) (i : ℕ) (inRange : i < n + s)
    (covered : C.cert σ i ⊆ falseInputs n x) : C.value x i = false := by
  induction i using Nat.strong_induction_on with
  | ind i earlier =>
    by_cases input : i < n
    · rw [C.valueInput x i input]
      have member : i ∈ C.cert σ i := by rw [C.certInput σ i input]; simp
      exact (Finset.mem_filter.mp (covered member)).2
    let j : Fin s := ⟨i - n, by omega⟩
    have index : n + j.val = i := by dsimp [j]; omega
    have before := C.before j
    rw [← index, C.certGate] at covered
    rw [← index, C.valueGate]
    rw [index] at before
    cases code : C.gate j with
    | empty => rfl
    | disj a b =>
      have ab : a < i ∧ b < i := by simpa [code, Gate.Before] using before
      have certs : C.cert σ a ∪ C.cert σ b ⊆ falseInputs n x := by
        simpa [code, Gate.certificate] using covered
      have left := earlier a ab.1 (ab.1.trans inRange) (Finset.subset_union_left.trans certs)
      have right := earlier b ab.2 (ab.2.trans inRange) (Finset.subset_union_right.trans certs)
      simp [Gate.value, left, right]
    | conj a b =>
      have ab : a < i ∧ b < i := by simpa [code, Gate.Before] using before
      cases sel : σ j
      · have certB : C.cert σ b ⊆ falseInputs n x := by
          simpa [code, Gate.certificate, sel] using covered
        have right := earlier b ab.2 (ab.2.trans inRange) certB
        simp [Gate.value, right]
      · have certA : C.cert σ a ⊆ falseInputs n x := by
          simpa [code, Gate.certificate, sel] using covered
        have left := earlier a ab.1 (ab.1.trans inRange) certA
        simp [Gate.value, left]

theorem Trace.cert_of_false {n s : ℕ} (C : Trace n s) (x : ℕ → Bool)
    (i : ℕ) (inRange : i < n + s) (rejects : C.value x i = false) :
    C.cert (C.rejectSwitch x) i ⊆ falseInputs n x := by
  induction i using Nat.strong_induction_on with
  | ind i earlier =>
    by_cases input : i < n
    · rw [C.valueInput x i input] at rejects
      rw [C.certInput _ i input]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr input, rejects⟩)
    let j : Fin s := ⟨i - n, by omega⟩
    have index : n + j.val = i := by dsimp [j]; omega
    have before := C.before j
    rw [← index, C.valueGate] at rejects
    rw [← index, C.certGate]
    rw [index] at before
    cases code : C.gate j with
    | empty => simp [Gate.certificate]
    | disj a b =>
      have ab : a < i ∧ b < i := by simpa [code, Gate.Before] using before
      have vals : C.value x a = false ∧ C.value x b = false := by
        simpa [code, Gate.value] using rejects
      exact Finset.union_subset
        (earlier a ab.1 (ab.1.trans inRange) vals.1)
        (earlier b ab.2 (ab.2.trans inRange) vals.2)
    | conj a b =>
      have ab : a < i ∧ b < i := by simpa [code, Gate.Before] using before
      have selected : C.rejectSwitch x j = !(C.value x a) := by simp [Trace.rejectSwitch, code]
      cases hv : C.value x a
      · have part := earlier a ab.1 (ab.1.trans inRange) hv
        simpa [Gate.certificate, selected, hv] using part
      · have right : C.value x b = false := by simpa [code, Gate.value, hv] using rejects
        have part := earlier b ab.2 (ab.2.trans inRange) right
        simpa [Gate.certificate, selected, hv] using part

theorem Trace.false_iff_exists_cert {n s : ℕ} (C : Trace n s) (x : ℕ → Bool)
    (i : ℕ) (inRange : i < n + s) : C.value x i = false ↔
      ∃ σ : Fin s → Bool, C.cert σ i ⊆ falseInputs n x :=
  ⟨fun h => ⟨C.rejectSwitch x, C.cert_of_false x i inRange h⟩,
    fun ⟨σ, h⟩ => C.cert_sound x σ i inRange h⟩

theorem Trace.cert_subset_inputs {n s : ℕ} (C : Trace n s) (σ : Fin s → Bool)
    (i : ℕ) (inRange : i < n + s) : C.cert σ i ⊆ Finset.range n := by
  induction i using Nat.strong_induction_on with
  | ind i earlier =>
    by_cases input : i < n
    · rw [C.certInput σ i input]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr input)
    let j : Fin s := ⟨i - n, by omega⟩
    have index : n + j.val = i := by dsimp [j]; omega
    have before := C.before j
    rw [← index, C.certGate]
    rw [index] at before
    cases code : C.gate j with
    | empty => simp [Gate.certificate]
    | disj a b =>
      have ab : a < i ∧ b < i := by simpa [code, Gate.Before] using before
      exact Finset.union_subset (earlier a ab.1 (ab.1.trans inRange))
        (earlier b ab.2 (ab.2.trans inRange))
    | conj a b =>
      have ab : a < i ∧ b < i := by simpa [code, Gate.Before] using before
      cases sel : σ j
      · simpa [Gate.certificate, sel] using earlier b ab.2 (ab.2.trans inRange)
      · simpa [Gate.certificate, sel] using earlier a ab.1 (ab.1.trans inRange)

theorem Trace.certificate_steps {n s : ℕ} (C : Trace n s) (pos : 0 < n) (j : Fin s) :
    ∃ a < n + j.val, ∃ b < n + j.val,
      (∀ σ, C.cert σ (n + j.val) = C.cert σ a ∪ C.cert σ b) ∨
      (∀ σ, C.cert σ (n + j.val) = if σ j = true then C.cert σ a else C.cert σ b) ∨
      ∀ σ, C.cert σ (n + j.val) = ∅ := by
  have earlier := C.before j
  cases code : C.gate j with
  | empty =>
    have h : 0 < n + j.val := by omega
    exact ⟨0, h, 0, h, Or.inr (Or.inr (fun σ => by rw [C.certGate, code]; rfl))⟩
  | disj a b =>
    rw [code] at earlier
    exact ⟨a, earlier.1, b, earlier.2, Or.inl (fun σ => by rw [C.certGate, code]; rfl)⟩
  | conj a b =>
    rw [code] at earlier
    exact ⟨a, earlier.1, b, earlier.2, Or.inr (Or.inl (fun σ => by rw [C.certGate, code]; rfl))⟩

private theorem Gate.value_congr {g : Gate} {i : ℕ} (before : g.Before i)
    {x y : ℕ → Bool} (agree : ∀ k < i, x k = y k) : g.value x = g.value y := by
  cases g with
  | empty => rfl
  | disj a b => simp only [Gate.value, agree a before.1, agree b before.2]
  | conj a b => simp only [Gate.value, agree a before.1, agree b before.2]

private theorem Gate.certificate_congr {g : Gate} {i : ℕ} (before : g.Before i)
    (σ : Bool) {x y : ℕ → Finset ℕ} (agree : ∀ k < i, x k = y k) :
    g.certificate σ x = g.certificate σ y := by
  cases g with
  | empty => rfl
  | disj a b => simp only [Gate.certificate, agree a before.1, agree b before.2]
  | conj a b => simp only [Gate.certificate, agree a before.1, agree b before.2]

def Trace.nil (n : ℕ) : Trace n 0 where
  gate := Fin.elim0
  before j := j.elim0
  value x := x
  cert _ i := {i}
  valueInput _ _ _ := rfl
  certInput _ _ _ := rfl
  valueGate _ j := j.elim0
  certGate _ j := j.elim0

def Trace.push {n s : ℕ} (C : Trace n s) (g : Gate) (hb : g.Before (n + s)) : Trace n (s + 1) where
  gate := Fin.lastCases g C.gate
  before j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.lastCases_last, Fin.val_last] using hb
    · simpa only [Fin.lastCases_castSucc, Fin.val_castSucc] using C.before k
  value x i := if i = n + s then g.value (C.value x) else C.value x i
  cert σ i :=
    let base := C.cert (fun k => σ k.castSucc)
    if i = n + s then g.certificate (σ (Fin.last s)) base else base i
  valueInput x i h := by
    have ne : i ≠ n + s := by omega
    simp only [ne, ite_false, C.valueInput x i h]
  certInput σ i h := by
    have ne : i ≠ n + s := by omega
    simp only [ne, ite_false, C.certInput _ i h]
  valueGate x j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.val_last, Fin.lastCases_last]
      exact Gate.value_congr hb (fun i h => by simp only [Nat.ne_of_lt h, ite_false])
    · have h : n + k.val < n + s := Nat.add_lt_add_left k.isLt n
      simp only [Fin.val_castSucc, Fin.lastCases_castSucc, Nat.ne_of_lt h, ite_false, C.valueGate x k]
      exact Gate.value_congr (C.before k)
        (fun i hi => by simp only [Nat.ne_of_lt (hi.trans h), ite_false])
  certGate σ j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.val_last, Fin.lastCases_last]
      exact Gate.certificate_congr hb _ (fun i h => by simp only [Nat.ne_of_lt h, ite_false])
    · have h : n + k.val < n + s := Nat.add_lt_add_left k.isLt n
      simp only [Fin.val_castSucc, Fin.lastCases_castSucc, Nat.ne_of_lt h, ite_false, C.certGate _ k]
      exact Gate.certificate_congr (C.before k) _
        (fun i hi => by simp only [Nat.ne_of_lt (hi.trans h), ite_false])

theorem Trace.value_push_old {n s : ℕ} (C : Trace n s) (g : Gate) (hb : g.Before (n + s))
    (x : ℕ → Bool) {i : ℕ} (hi : i < n + s) : (C.push g hb).value x i = C.value x i := by
  simp [Trace.push, Nat.ne_of_lt hi]

theorem Trace.value_push_new {n s : ℕ} (C : Trace n s) (g : Gate) (hb : g.Before (n + s))
    (x : ℕ → Bool) : (C.push g hb).value x (n + s) = g.value (C.value x) := by
  simp [Trace.push]

end PEqualNP.Outside.L_meta_4975.Certificate

namespace PEqualNP.Outside.L_meta_4975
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

end Refute2003
end PEqualNP.Outside.L_meta_4975

namespace PEqualNP.Outside.L_meta_4975.Refute2003

def AOOp.certificateGate (op : AOOp) (a b : ℕ) : Certificate.Gate :=
  match op with
  | .and => .conj a b
  | .or => .disj a b

private theorem AOOp.certificateGate_before (op : AOOp) {m : ℕ} (a b : Fin m) :
    (op.certificateGate a.val b.val).Before m := by
  cases op <;> exact ⟨a.isLt, b.isLt⟩

def Program.toCertificateTrace : Program n s → Certificate.Trace n s
  | .nil => Certificate.Trace.nil n
  | .push Q op a b => Q.toCertificateTrace.push (op.certificateGate a.val b.val)
      (op.certificateGate_before a b)

theorem Program.toCertificateTrace_value (P : Program n s) (x : Fin n → Bool)
    (w : Fin (n + s)) :
    P.toCertificateTrace.value (fun i => if h : i < n then x ⟨i, h⟩ else false) w.val =
      P.read x w := by
  induction P with
  | nil =>
    have h : w.val < n := w.isLt
    let i : Fin n := ⟨w.val, h⟩
    have eq : Fin.castLE (Nat.le_add_right n 0) i = w := Fin.ext rfl
    have read := Program.read_input .nil x i
    rw [eq] at read
    simpa only [Program.toCertificateTrace, Certificate.Trace.nil, dite_eq_left h] using read.symm
  | @push s Q op a b ih =>
    refine Fin.lastCases ?_ (fun i => ?_) w
    · change (Q.toCertificateTrace.push (op.certificateGate a.val b.val)
        (op.certificateGate_before a b)).value
        (fun i => if h : i < n then x ⟨i, h⟩ else false) (n + s) =
        (Q.push op a b).read x (Fin.last (n + s))
      rw [Certificate.Trace.value_push_new, Program.read_new]
      cases op <;> simp only [AOOp.certificateGate, Certificate.Gate.value, AOOp.eval, ih]
    · simp only [Program.toCertificateTrace, Fin.val_castSucc,
        Certificate.Trace.value_push_old _ _ _ _ i.isLt, Program.read_old]
      exact ih i

end PEqualNP.Outside.L_meta_4975.Refute2003

#print axioms PEqualNP.Outside.L_meta_4975.Refute2003.Program.toCertificateTrace_value
