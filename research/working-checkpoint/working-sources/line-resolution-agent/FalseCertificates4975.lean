import PEqualNP.Defs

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
