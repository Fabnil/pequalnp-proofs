import IntegerCircuitWords

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open ExplicitReal
open scoped BigOperators

variable {V : Type} {s w : ℕ}

abbrev InputBits (V : Type) (w : ℕ) := V × Fin (w+1)

def encodeIntInput (w : ℕ) (u : V → ℤ) (p : InputBits V w) : Bool :=
  (BitVec.ofInt (w+1) (u p.1)).getLsbD p.2.val

private def startStock (x : InputBits V w → Bool) (p : Stock V s w) : Bool :=
  match p.1 with
  | .inl i => x (i,p.2)
  | .inr _ => false

private theorem cmp_start_stock : Cmp (InputBits V w) (Stock V s w) 1 startStock := by
  let address (p : Stock V s w) : InputBits V w ⊕ Unit :=
    match p.1 with
    | .inl i => .inl (i,p.2)
    | .inr _ => .inr ()
  have h := Cmp.comp (Cmp.keep (Cb.const (ι:=InputBits V w) false)) (Cmp.wire address)
  apply Cmp.congr (Cmp.mono h (by omega))
  intro x p
  rcases p with ⟨port,i⟩
  cases port <;> rfl

private def stepStock (C : IntegerCircuit V s) (g : Fin s) (x : Stock V s w → Bool)
    (p : Stock V s w) : Bool :=
  match p.1 with
  | .inl _ => x p
  | .inr i => if i=g then (wordGate g (C.gates g) x).getLsbD p.2.val else x p

private theorem cmp_step_stock (C : IntegerCircuit V s) (g : Fin s) :
    Cmp (Stock V s w) (Stock V s w) (gateWordCost w (C.gates g).readCount) (stepStock C g) := by
  let put (p : Stock V s w) : Stock V s w ⊕ Fin (w+1) :=
    match p.1 with
    | .inl _ => .inl p
    | .inr i => if i=g then .inr p.2 else .inl p
  apply Cmp.congr (cmp_update_stock (cw_wordGate w g (C.gates g)) id put)
  intro x p
  rcases p with ⟨port,i⟩
  cases port with
  | inl a => rfl
  | inr a => by_cases eq : a=g <;> simp [eq, put, stepStock]

private theorem cmp_foldl_sum {ι α : Type} (steps : List α) (cost : α → ℕ)
    (f : α → (ι → Bool) → ι → Bool)
    (compile : ∀ g ∈ steps, Cmp ι ι (cost g) (f g)) :
    Cmp ι ι (steps.map cost).sum (fun v => steps.foldl (fun a g => f g a) v) := by
  induction steps with
  | nil => exact Cmp.wire id
  | cons g rest ih =>
    exact Cmp.comp (compile g (by simp)) (ih (fun a ha => compile a (by simp [ha])))

private def gateOrder (s : ℕ) : List (Fin s) := List.ofFn id

def compileStock (C : IntegerCircuit V s) (x : InputBits V w → Bool) : Stock V s w → Bool :=
  (gateOrder s).foldl (fun a g => stepStock C g a) (startStock x)

def compiledWordCost (C : IntegerCircuit V s) (w : ℕ) : ℕ :=
  1+∑ g : Fin s, gateWordCost w (C.gates g).readCount

theorem compiledWordCost_eq (C : IntegerCircuit V s) (w : ℕ) :
    compiledWordCost C w =
      1+C.readCount*affineWordTermCost (w+1)+
        s*(affineWordTermCost (w+1)+6*(w+1)+4*constantProductCost w+3*compareMuxCost w) := by
  simp only [compiledWordCost, IntegerCircuit.readCount, gateWordCost, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    Nat.add_assoc, Nat.mul_add]

private theorem cmp_compile_stock (C : IntegerCircuit V s) :
    Cmp (InputBits V w) (Stock V s w) (compiledWordCost C w) (compileStock C) := by
  have steps := cmp_foldl_sum (gateOrder s) (fun g => gateWordCost w (C.gates g).readCount)
    (stepStock C) (fun g _ => cmp_step_stock C g)
  have h := Cmp.comp cmp_start_stock steps
  unfold compileStock
  simpa only [gateOrder, List.map_ofFn, Function.comp_apply, id_eq, List.sum_ofFn, compiledWordCost] using h

private def trace (C : IntegerCircuit V s) (x : InputBits V w → Bool) (k : ℕ) : Stock V s w → Bool :=
  ((gateOrder s).take k).foldl (fun a g => stepStock C g a) (startStock x)

private theorem trace_succ (C : IntegerCircuit V s) (x : InputBits V w → Bool) (k : ℕ) (earlier : k<s) :
    trace C x (k+1) = stepStock C ⟨k,earlier⟩ (trace C x k) := by
  unfold trace
  have member : k < (gateOrder s).length := by simpa [gateOrder] using earlier
  rw [List.take_succ_eq_append_getElem member, List.foldl_append]
  simp [gateOrder, List.getElem_ofFn]

private theorem trace_correct (C : IntegerCircuit V s) (u : V → ℤ) (fits : ComparisonFits C u w)
    (k : ℕ) (fitsCount : k ≤ s) :
    (∀ i, readWord (trace C (encodeIntInput w u) k) (.inl i) = BitVec.ofInt (w+1) (u i)) ∧
    (∀ g : Fin s, g.val<k →
      readWord (trace C (encodeIntInput w u) k) (.inr g) = BitVec.ofInt (w+1) (intEval C u g)) := by
  induction k with
  | zero =>
    constructor
    · intro i
      simp [trace, startStock, encodeIntInput, readWord, bv_getLsbD]
    · intro g h
      omega
  | succ k ih =>
    have within : k<s := by omega
    let used : Fin s := ⟨k,within⟩
    rcases ih within.le with ⟨inputs, stages⟩
    rw [trace_succ C _ k within]
    constructor
    · intro i
      exact inputs i
    · intro g done
      by_cases atStage : g=used
      · subst g
        simp only [readWord, stepStock, used, ite_true, bv_getLsbD]
        exact wordGate_correct w C u used _ fits inputs (fun a =>
          stages (child used a) (child_lt used a))
      · have earlier : g.val<k := by
          have distinct : g.val ≠ k := fun eq => atStage (Fin.ext eq)
          omega
        have preserve : readWord
            (stepStock C used (trace C (encodeIntInput w u) k)) (.inr g) =
            readWord (trace C (encodeIntInput w u) k) (.inr g) := by
          simp [readWord, stepStock, atStage]
        exact preserve.trans (stages g earlier)

theorem compileStock_correct (C : IntegerCircuit V s) (u : V → ℤ) (fits : ComparisonFits C u w) (g : Fin s) :
    readWord (compileStock C (encodeIntInput w u)) (.inr g) = BitVec.ofInt (w+1) (intEval C u g) := by
  have correct := (trace_correct C u fits s le_rfl).2 g g.isLt
  have whole : (gateOrder s).take s = gateOrder s := List.take_of_length_le (by simp [gateOrder])
  simpa only [trace, whole, compileStock] using correct

theorem cw_integer_trace (C : IntegerCircuit V s) (g : Fin s) :
    Cw (InputBits V w) (w+1) (compiledWordCost C w)
      (fun x => readWord (compileStock C x) (.inr g)) := by
  simpa only [Nat.add_zero, readWord] using Cw.comp (cmp_compile_stock C)
    (Cw.var (fun i => (Sum.inr g,i)))

def thresholdWord (C : IntegerCircuit V s) (g : Fin s) (left factor : ℤ)
    (x : InputBits V w → Bool) : Bool :=
  decide ((BitVec.ofInt (w+1) left).toInt ≤
    (BitVec.ofInt (w+1) factor*readWord (compileStock C x) (.inr g)).toInt)

def wordThresholdCost (C : IntegerCircuit V s) (w : ℕ) : ℕ :=
  compiledWordCost C w + (w+1) + constantProductCost w + 20*(w+3)+1

theorem cb_integer_threshold (C : IntegerCircuit V s) (g : Fin s) (left factor : ℤ) :
    Cb (InputBits V w) (wordThresholdCost C w) (thresholdWord C g left factor) := by
  have product := Cw.mul (Cw.const (ι:=InputBits V w) (BitVec.ofInt (w+1) factor)) (cw_integer_trace C g)
  have comparison := cb_signed_le (Cw.const (ι:=InputBits V w) (BitVec.ofInt (w+1) left)) product
  exact Cb.mono comparison (by unfold wordThresholdCost constantProductCost; omega)

/-- The Boolean predicate on bounded words equals the exact integer
comparison. Comparisons are the only operations that need signed bounds. -/
theorem thresholdWord_correct (C : IntegerCircuit V s) (g : Fin s) (left factor : ℤ) (u : V → ℤ)
    (fits : ComparisonFits C u w) (leftFits : FitsSigned w left)
    (rightFits : FitsSigned w (factor*intEval C u g)) :
    thresholdWord C g left factor (encodeIntInput w u) = decide (left≤factor*intEval C u g) := by
  rw [thresholdWord, compileStock_correct C u fits g, ← BitVec.ofInt_mul, toInt_ofInt_of_fitsSigned leftFits,
    toInt_ofInt_of_fitsSigned rightFits]

end PEqualNP.ResolutionCover.RationalSimulation
