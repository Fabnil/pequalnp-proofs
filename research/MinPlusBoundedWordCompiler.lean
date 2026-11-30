import IntegerCircuitWords
import MinPlusZeroTest

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.Outside.L_lib_823 (Cb Cmp Cw bv bv_getLsbD)
open RationalSimulation (FitsSigned fitsSigned_of_natAbs signedMin signedMin_ofInt
  cb_signed_le compareMuxCost cmp_update_stock)

variable {V : Type} {s : ℕ}

/-- Natural evaluation has the same gate semantics as real evaluation. -/
def Circuit.natEval (C : Circuit V s) (x : V → ℕ) (g : Fin s) : ℕ :=
  match C.gates g with
  | .input v => x v
  | .constant n => n
  | .minimum l r => min (C.natEval x (child g l)) (C.natEval x (child g r))
  | .add l r => C.natEval x (child g l) + C.natEval x (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem Circuit.eval_natCast (C : Circuit V s) (x : V → ℕ) (g : Fin s) :
    C.eval (fun v => (x v : ℝ)) g = (C.natEval x g : ℝ) := by
  rw [Circuit.eval.eq_def, Circuit.natEval.eq_def]
  cases form : C.gates g with
  | input v => rfl
  | constant n => rfl
  | minimum l r =>
    dsimp only
    rw [C.eval_natCast x (child g l), C.eval_natCast x (child g r), Nat.cast_min]
  | add l r =>
    dsimp only
    rw [C.eval_natCast x (child g l), C.eval_natCast x (child g r), Nat.cast_add]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private def inputCost (zeroOnTrue bit : Bool) : ℕ :=
  if bit = zeroOnTrue then 0 else 1

private def natCosts (zeroOnTrue : Bool) (x : V → Bool) (v : V) : ℕ :=
  inputCost zeroOnTrue (x v)

private abbrev Width (M : ℕ) := M.log2+3
private abbrev Registers (V : Type) (s M : ℕ) := V ⊕ (Fin s × Fin (Width M))

private def encoded (M n : ℕ) : BitVec (Width M) :=
  BitVec.ofInt (Width M) (n : ℤ)

private theorem sumFits (M : ℕ) : 2*M < 2^(M.log2+2) := calc
  _ < 2 * 2^(M.log2+1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
  _ = _ := by rw [pow_succ (2:ℕ) (M.log2+1), Nat.mul_comm]

private theorem fits_encoded (M n : ℕ) (bound : n ≤ 2*M) :
    FitsSigned (M.log2+2) (n : ℤ) :=
  fitsSigned_of_natAbs (by simpa using bound.trans_lt (sumFits M))

private theorem signedMin_encoded (M a b : ℕ) (ha : a ≤ 2*M) (hb : b ≤ 2*M) :
    signedMin (encoded M a) (encoded M b) = encoded M (min a b) := by
  simpa only [encoded, Nat.cast_min] using signedMin_ofInt (fits_encoded M a ha) (fits_encoded M b hb)

private theorem encoded_add (M a b : ℕ) :
    encoded M a + encoded M b = encoded M (a+b) := by
  simp only [encoded, Nat.cast_add, BitVec.ofInt_add]

private theorem cw_word_min {ι : Type} {w S T : ℕ} {a b : (ι → Bool) → BitVec (w+1)}
    (ha : Cw ι (w+1) S a) (hb : Cw ι (w+1) T b) :
    Cw ι (w+1) (2*S+2*T+compareMuxCost w) (fun v => signedMin (a v) (b v)) := by
  have choose := Cw.mux (cb_signed_le ha hb) ha hb
  apply Cw.congr (Cw.mono choose (by unfold compareMuxCost; omega))
  intro x
  simp [signedMin]

private def readRegister {M : ℕ} (x : Registers V s M → Bool) (g : Fin s) :
    BitVec (Width M) := bv (fun i => x (.inr (g,i)))

private def gateWord (C : Circuit V s) (M : ℕ) (zeroOnTrue : Bool) (g : Fin s)
    (x : Registers V s M → Bool) : BitVec (Width M) :=
  let old := fun t => readRegister x (child g t)
  match C.gates g with
  | .input v =>
    if x (.inl v) then encoded M (min M (inputCost zeroOnTrue true))
    else encoded M (min M (inputCost zeroOnTrue false))
  | .constant n => encoded M (min M n)
  | .minimum l r => signedMin (old l) (old r)
  | .add l r => signedMin (old l + old r) (encoded M M)

set_option maxHeartbeats 800000 in
private theorem cw_gateWord (C : Circuit V s) (M : ℕ) (zeroOnTrue : Bool) (g : Fin s) :
    Cw (Registers V s M) (Width M) (100*(Width M)) (gateWord C M zeroOnTrue g) := by
  have read (a : Fin g.val) : Cw (Registers V s M) (Width M) 0
      (fun x => readRegister x (child g a)) := by
    simpa only [readRegister] using
      (Cw.var (ι := Registers V s M) (W := Width M) (fun i => .inr (child g a,i)))
  cases form : C.gates g with
  | input v =>
    have built := Cw.mux (Cb.var (.inl v : Registers V s M))
      (Cw.const (encoded M (min M (inputCost zeroOnTrue true))))
      (Cw.const (encoded M (min M (inputCost zeroOnTrue false))))
    exact Cw.congr (Cw.mono built (by omega)) (fun x => by simp only [gateWord, form])
  | constant n =>
    have built := Cw.const (ι := Registers V s M) (encoded M (min M n))
    exact Cw.congr (Cw.mono built (by omega)) (fun x => by simp only [gateWord, form])
  | minimum l r =>
    have built := cw_word_min (w := M.log2+2) (read l) (read r)
    exact Cw.congr (Cw.mono built (by simp only [compareMuxCost, Width]; omega))
      (fun x => by simp only [gateWord, form])
  | add l r =>
    have built := cw_word_min (w := M.log2+2) (Cw.add (read l) (read r)) (Cw.const (encoded M M))
    exact Cw.congr (Cw.mono built (by simp only [compareMuxCost, Width]; omega))
      (fun x => by simp only [gateWord, form])

private theorem gateWord_correct (C : Circuit V s) (M : ℕ) (zeroOnTrue : Bool) (x : V → Bool) (g : Fin s)
    (stock : Registers V s M → Bool) (inputs : ∀ v, stock (.inl v) = x v)
    (earlier : ∀ a : Fin g.val, readRegister stock (child g a) =
      encoded M (min M (C.natEval (natCosts zeroOnTrue x) (child g a)))) :
    gateWord C M zeroOnTrue g stock = encoded M (min M (C.natEval (natCosts zeroOnTrue x) g)) := by
  rw [gateWord, Circuit.natEval.eq_def]
  cases form : C.gates g with
  | input v => cases bit : x v <;> simp [inputs, bit, natCosts]
  | constant n => rfl
  | minimum l r =>
    dsimp only
    rw [earlier l, earlier r, signedMin_encoded M _ _ (by omega) (by omega)]
    congr 1
    omega
  | add l r =>
    dsimp only
    rw [earlier l, earlier r, encoded_add, signedMin_encoded M _ _ (by omega) (by omega)]
    congr 1
    omega

private def init {M : ℕ} (x : V → Bool) : Registers V s M → Bool :=
  Sum.elim x (fun _ => false)

private theorem cmp_init (M : ℕ) : Cmp V (Registers V s M) 1 init := by
  let port (p : Registers V s M) : V ⊕ Unit := p.elim Sum.inl (fun _ => .inr ())
  have h := Cmp.comp (Cmp.keep (Cb.const (ι:=V) false)) (Cmp.wire port)
  apply Cmp.congr (Cmp.mono h (by omega))
  intro x p
  cases p <;> rfl

private def writeGate (C : Circuit V s) (M : ℕ) (zeroOnTrue : Bool) (g : Fin s)
    (x : Registers V s M → Bool) : Registers V s M → Bool
  | .inl v => x (.inl v)
  | .inr (j,i) => if j = g then (gateWord C M zeroOnTrue g x).getLsbD i.val else x (.inr (j,i))

private theorem cmp_writeGate (C : Circuit V s) (M : ℕ) (zeroOnTrue : Bool) (g : Fin s) :
    Cmp (Registers V s M) (Registers V s M) (100*(Width M)) (writeGate C M zeroOnTrue g) := by
  let port (p : Registers V s M) : Registers V s M ⊕ Fin (Width M) :=
    match p with
    | .inl _ => .inl p
    | .inr (j,i) => if j=g then .inr i else .inl p
  apply Cmp.congr (cmp_update_stock (cw_gateWord C M zeroOnTrue g) id port)
  intro x p
  rcases p with v | ⟨j,i⟩
  · rfl
  · by_cases eq : j=g <;> simp [port, writeGate, eq]

private def trace (C : Circuit V s) (M : ℕ) (zeroOnTrue : Bool) (x : V → Bool) :
    ℕ → Registers V s M → Bool
  | 0 => init x
  | k+1 =>
    let old := trace C M zeroOnTrue x k
    if live : k<s then writeGate C M zeroOnTrue ⟨k,live⟩ old else old

private theorem cmp_trace (C : Circuit V s) (M k : ℕ) (zeroOnTrue : Bool) :
    Cmp V (Registers V s M) (1+k*(100*(Width M))) (fun x => trace C M zeroOnTrue x k) := by
  induction k with
  | zero => simpa only [trace, Nat.zero_mul, Nat.add_zero] using cmp_init (V := V) (s := s) M
  | succ k ih =>
    by_cases live : k<s
    · simpa only [trace, dite_eq_left live, Nat.succ_mul, Nat.add_assoc] using
        Cmp.comp ih (cmp_writeGate C M zeroOnTrue ⟨k,live⟩)
    · simp only [trace, dite_eq_right live]
      exact Cmp.mono ih (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _)

private theorem trace_correct (C : Circuit V s) (M : ℕ) (zeroOnTrue : Bool) (x : V → Bool)
    (k : ℕ) (within : k ≤ s) :
    (∀ v, trace C M zeroOnTrue x k (.inl v) = x v) ∧
    ∀ g : Fin s, g.val < k → readRegister (trace C M zeroOnTrue x k) g =
      encoded M (min M (C.natEval (natCosts zeroOnTrue x) g)) := by
  induction k with
  | zero =>
    exact ⟨fun _ => rfl, fun g lt => (Nat.not_lt_zero g.val lt).elim⟩
  | succ k ih =>
    have live : k<s := by omega
    let current : Fin s := ⟨k,live⟩
    obtain ⟨inputs, earlier⟩ := ih live.le
    simp only [trace, dite_eq_left live]
    refine ⟨inputs, ?_⟩
    intro g done
    change readRegister (writeGate C M zeroOnTrue current (trace C M zeroOnTrue x k)) g = _
    by_cases eq : g=current
    · subst g
      have stored : readRegister (writeGate C M zeroOnTrue current (trace C M zeroOnTrue x k)) current =
          gateWord C M zeroOnTrue current (trace C M zeroOnTrue x k) := by
        simp only [readRegister, writeGate, ite_true, bv_getLsbD]
      rw [stored]
      exact gateWord_correct C M zeroOnTrue x current _ inputs
        (fun a => earlier (child current a) (child_lt current a))
    · have before : g.val < k := by
        have distinct : g.val ≠ k := fun n => eq (Fin.ext n)
        omega
      simpa [readRegister, writeGate, eq] using earlier g before

private def boundedWordWithPolarity (C : Circuit V s) (M : ℕ) (zeroOnTrue : Bool)
    (x : V → Bool) : BitVec (Width M) :=
  readRegister (trace C M zeroOnTrue x s) C.output

private theorem cw_boundedWordWithPolarity (C : Circuit V s) (M : ℕ) (zeroOnTrue : Bool) :
    Cw V (Width M) (1+s*(100*(Width M))) (boundedWordWithPolarity C M zeroOnTrue) := by
  change Cw V (Width M) (1+s*(100*(Width M)))
    (fun x => bv (fun i => trace C M zeroOnTrue x s (.inr (C.output,i))))
  simpa only [Nat.add_zero] using
    Cw.comp (cmp_trace C M s zeroOnTrue)
      (Cw.var (ι := Registers V s M) (W := Width M) (fun i => .inr (C.output,i)))

private theorem boundedWordWithPolarity_toNat (C : Circuit V s) (M : ℕ) (zeroOnTrue : Bool) (x : V → Bool) :
    (boundedWordWithPolarity C M zeroOnTrue x).toNat = min M (C.natEval (natCosts zeroOnTrue x) C.output) := by
  have evaluated := (trace_correct C M zeroOnTrue x s le_rfl).2 C.output C.output.isLt
  have small : min M (C.natEval (natCosts zeroOnTrue x) C.output) < 2^(M.log2+3) := by
    have below := sumFits M
    rw [pow_succ (2:ℕ) (M.log2+2)]
    omega
  unfold boundedWordWithPolarity
  rw [evaluated, encoded, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- A shared word compiler for all preceding gates, read at the circuit output. -/
def Circuit.boundedWord (C : Circuit V s) (M : ℕ) (x : V → Bool) : BitVec (M.log2+3) :=
  boundedWordWithPolarity C M true x

theorem Circuit.cw_bounded_word (C : Circuit V s) (M : ℕ) :
    Cw V (M.log2+3) (1+s*(100*(M.log2+3))) (C.boundedWord M) :=
  cw_boundedWordWithPolarity C M true

/-- Outside the promised range, the decoded word is the saturated output. -/
theorem Circuit.boundedWord_toNat (C : Circuit V s) (M : ℕ) (x : V → Bool) :
    ((C.boundedWord M x).toNat : ℝ) = min (M : ℝ) (C.eval (zeroCosts x) C.output) := by
  have costs : (fun v => (natCosts true x v : ℝ)) = zeroCosts x := by
    funext v
    cases bit : x v <;> simp [natCosts, inputCost, zeroCosts, bit]
  rw [Circuit.boundedWord, boundedWordWithPolarity_toNat, Nat.cast_min, ← C.eval_natCast, costs]

theorem Circuit.boundedWord_toNat_of_le (C : Circuit V s) (M : ℕ) (x : V → Bool)
    (bound : C.eval (zeroCosts x) C.output ≤ (M : ℝ)) :
    ((C.boundedWord M x).toNat : ℝ) = C.eval (zeroCosts x) C.output := by
  rw [C.boundedWord_toNat M x, min_eq_right bound]

/-- The same word compiler when input bits are used as their ordinary numeric values. -/
def Circuit.boundedBitWord (C : Circuit V s) (M : ℕ) (x : V → Bool) : BitVec (M.log2+3) :=
  boundedWordWithPolarity C M false x

theorem Circuit.cw_bounded_bit_word (C : Circuit V s) (M : ℕ) :
    Cw V (M.log2+3) (1+s*(100*(M.log2+3))) (C.boundedBitWord M) :=
  cw_boundedWordWithPolarity C M false

theorem Circuit.boundedBitWord_toNat (C : Circuit V s) (M : ℕ) (x : V → Bool) :
    ((C.boundedBitWord M x).toNat : ℝ) =
      min (M : ℝ) (C.eval (fun v => MonotoneReal.bitValue (x v)) C.output) := by
  have costs : (fun v => (natCosts false x v : ℝ)) = fun v => MonotoneReal.bitValue (x v) := by
    funext v
    cases bit : x v <;> simp [natCosts, inputCost, MonotoneReal.bitValue, bit]
  rw [Circuit.boundedBitWord, boundedWordWithPolarity_toNat, Nat.cast_min, ← C.eval_natCast, costs]

end PEqualNP.ResolutionCover.MinPlus
