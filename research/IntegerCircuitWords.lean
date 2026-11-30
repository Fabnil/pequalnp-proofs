import IntegerizedRealCircuit
import NativeWordArithmetic

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open ExplicitReal

variable {V : Type} {s j : ℕ}

/-- The signed range of a word with w magnitude bits and one sign bit. -/
def FitsSigned (w : ℕ) (x : ℤ) : Prop :=
  -(2:ℤ)^w ≤ x ∧ x < (2:ℤ)^w

theorem fitsSigned_of_natAbs {w : ℕ} {x : ℤ} (small : x.natAbs < 2^w) :
    FitsSigned w x := by
  have castSmall : (x.natAbs:ℤ) < (2:ℤ)^w := by exact_mod_cast small
  rw [Int.natCast_natAbs] at castSmall
  exact ⟨(neg_lt.mp ((neg_le_abs x).trans_lt castSmall)).le, (le_abs_self x).trans_lt castSmall⟩

theorem toInt_ofInt_of_fitsSigned {w : ℕ} {x : ℤ} (fits : FitsSigned w x) :
    (BitVec.ofInt (w+1) x).toInt = x := by
  apply BitVec.toInt_ofInt_eq_self (by omega)
  · simpa using fits.1
  · simpa using fits.2

def signedMin {w : ℕ} (a b : BitVec (w+1)) : BitVec (w+1) :=
  if a.toInt ≤ b.toInt then a else b

def signedMax {w : ℕ} (a b : BitVec (w+1)) : BitVec (w+1) :=
  if a.toInt ≤ b.toInt then b else a

@[simp] theorem signedMin_ofInt {w : ℕ} {a b : ℤ} (ha : FitsSigned w a) (hb : FitsSigned w b) :
    signedMin (BitVec.ofInt (w+1) a) (BitVec.ofInt (w+1) b) = BitVec.ofInt (w+1) (min a b) := by
  simp only [signedMin, toInt_ofInt_of_fitsSigned ha, toInt_ofInt_of_fitsSigned hb]
  by_cases h : a ≤ b <;> simp [h, min_def]

@[simp] theorem signedMax_ofInt {w : ℕ} {a b : ℤ} (ha : FitsSigned w a) (hb : FitsSigned w b) :
    signedMax (BitVec.ofInt (w+1) a) (BitVec.ofInt (w+1) b) = BitVec.ofInt (w+1) (max a b) := by
  simp only [signedMax, toInt_ofInt_of_fitsSigned ha, toInt_ofInt_of_fitsSigned hb]
  by_cases h : a ≤ b <;> simp [h, max_def]

def compareMuxCost (w : ℕ) : ℕ := 20*(w+3)+1+4*(w+1)

private theorem cw_signedMin {ι : Type} {w S T : ℕ} {a b : (ι → Bool) → BitVec (w+1)}
    (ha : Cw ι (w+1) S a) (hb : Cw ι (w+1) T b) :
    Cw ι (w+1) (2*S+2*T+compareMuxCost w) (fun v => signedMin (a v) (b v)) := by
  have choose := Cw.mux (cb_signed_le ha hb) ha hb
  apply Cw.congr (Cw.mono choose (by unfold compareMuxCost; omega))
  intro v
  simp [signedMin]

private theorem cw_signedMax {ι : Type} {w S T : ℕ} {a b : (ι → Bool) → BitVec (w+1)}
    (ha : Cw ι (w+1) S a) (hb : Cw ι (w+1) T b) :
    Cw ι (w+1) (2*S+2*T+compareMuxCost w) (fun v => signedMax (a v) (b v)) := by
  have choose := Cw.mux (cb_signed_le ha hb) hb ha
  apply Cw.congr (Cw.mono choose (by unfold compareMuxCost; omega))
  intro v
  simp [signedMax]

def compareOperands (G : IntegerGate V j) (z : Fin j → ℤ) : List ℤ :=
  match G with
  | .input .. | .affine .. => []
  | .clamp upper a factor => [upper,0,factor*z a]
  | .minimum a m b n | .maximum a m b n => [m*z a,n*z b]

/-- Only values read by signed comparisons must fit. Additive and
multiplicative word operations can use exact residue arithmetic. -/
def ComparisonFits (C : IntegerCircuit V s) (u : V → ℤ) (w : ℕ) : Prop :=
  ∀ g z, z ∈ compareOperands (C.gates g) (fun a => intEval C u (child g a)) → FitsSigned w z

abbrev Stock (V : Type) (s w : ℕ) := (V ⊕ Fin s) × Fin (w+1)

def readWord {w : ℕ} (x : Stock V s w → Bool) (key : V ⊕ Fin s) : BitVec (w+1) :=
  bv (fun i => x (key,i))

private def wordOfAffine {α : Type} {w : ℕ} (input : α → BitVec (w+1))
    (bias : ℤ) (terms : List (α × ℤ)) : BitVec (w+1) :=
  terms.foldl (fun v term => v+BitVec.ofInt (w+1) term.2*input term.1) (BitVec.ofInt (w+1) bias)

def wordGate {w : ℕ} (g : Fin s) (G : IntegerGate V g.val)
    (x : Stock V s w → Bool) : BitVec (w+1) :=
  let old := fun a => readWord x (.inr (child g a))
  let scale := fun m a => BitVec.ofInt (w+1) m * old a
  match G with
  | .input v m => BitVec.ofInt (w+1) m*readWord x (.inl v)
  | .affine bias terms => wordOfAffine old bias terms
  | .clamp upper a m => signedMin (BitVec.ofInt (w+1) upper) (signedMax (BitVec.ofInt (w+1) 0) (scale m a))
  | .minimum a m b n => signedMin (scale m a) (scale n b)
  | .maximum a m b n => signedMax (scale m a) (scale n b)

def constantProductCost (w : ℕ) : ℕ := (w+1)+30*((w+1)+1)^2

def gateWordCost (w r : ℕ) : ℕ :=
  r*affineWordTermCost (w+1) +
    (affineWordTermCost (w+1) + 6*(w+1) + 4*constantProductCost w + 3*compareMuxCost w)

set_option maxHeartbeats 1200000 in
theorem cw_wordGate (w : ℕ) (g : Fin s) (G : IntegerGate V g.val) :
    Cw (Stock V s w) (w+1) (gateWordCost w G.readCount) (wordGate g G) := by
  have product (m : ℤ) (key : V ⊕ Fin s) :
      Cw (Stock V s w) (w+1) (constantProductCost w)
        (fun x => BitVec.ofInt (w+1) m*readWord x key) := by
    simpa only [constantProductCost, Nat.add_zero, readWord] using
      Cw.mul (Cw.const (ι:=Stock V s w) (BitVec.ofInt (w+1) m)) (Cw.var (fun i => (key,i)))
  cases G <;> simp only [wordGate, IntegerGate.readCount, wordOfAffine]
  case input i factor =>
    exact Cw.mono (product factor (.inl i)) (by simp [gateWordCost]; omega)
  case affine bias terms =>
    let address (a : Fin g.val) (i : Fin (w+1)) : Stock V s w := (Sum.inr (child g a),i)
    have h := cw_affine_word (W:=w+1) address bias terms
    have cost : w+1 ≤ affineWordTermCost (w+1) := by unfold affineWordTermCost; omega
    have budget : w+1+terms.length*affineWordTermCost (w+1) ≤ gateWordCost w terms.length := by
      simp only [gateWordCost, Nat.add_mul, Nat.one_mul]
      omega
    exact Cw.mono h budget
  case clamp upper a m =>
    apply Cw.mono (cw_signedMin (Cw.const (BitVec.ofInt (w+1) upper))
      (cw_signedMax (Cw.const (BitVec.ofInt (w+1) 0)) (product m (.inr (child g a)))))
    simp only [gateWordCost]
    omega
  case minimum a m b n =>
    exact Cw.mono (cw_signedMin (product m (.inr (child g a))) (product n (.inr (child g b))))
      (by simp only [gateWordCost]; omega)
  case maximum a m b n =>
    exact Cw.mono (cw_signedMax (product m (.inr (child g a))) (product n (.inr (child g b))))
      (by simp only [gateWordCost]; omega)

private theorem wordOfAffine_correct {α : Type} (w : ℕ) (ints : α → ℤ) (bias : ℤ) (terms : List (α×ℤ)) :
    wordOfAffine (fun a => BitVec.ofInt (w+1) (ints a)) bias terms =
      BitVec.ofInt (w+1) (bias+(terms.map fun t => t.2*ints t.1).sum) := by
  induction terms generalizing bias with
  | nil => simp [wordOfAffine]
  | cons term rest ih =>
    change rest.foldl _ (BitVec.ofInt (w+1) bias+
      BitVec.ofInt (w+1) term.2*BitVec.ofInt (w+1) (ints term.1)) =
      BitVec.ofInt (w+1) (bias+(term.2*ints term.1+(rest.map fun t => t.2*ints t.1).sum))
    rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← add_assoc]
    exact ih _

theorem wordGate_correct (w : ℕ) (C : IntegerCircuit V s) (u : V → ℤ) (g : Fin s)
    (x : Stock V s w → Bool) (fits : ComparisonFits C u w)
    (inputs : ∀ i, readWord x (.inl i) = BitVec.ofInt (w+1) (u i))
    (earlier : ∀ a : Fin g.val, readWord x (.inr (child g a)) = BitVec.ofInt (w+1) (intEval C u (child g a))) :
    wordGate g (C.gates g) x = BitVec.ofInt (w+1) (intEval C u g) := by
  have fitsHere := fits g
  rw [intEval]
  cases form : C.gates g with
  | input i m => simp only [wordGate, inputs, BitVec.ofInt_mul]
  | affine bias terms =>
    simp only [wordGate, earlier]
    exact wordOfAffine_correct w _ bias terms
  | clamp upper a m =>
    have hUpper := fitsHere upper (by simp [form, compareOperands])
    have hZero := fitsHere 0 (by simp [form, compareOperands])
    have hProd := fitsHere (m*intEval C u (child g a)) (by simp [form, compareOperands])
    have hMax : FitsSigned w (max 0 (m*intEval C u (child g a))) :=
      ⟨hZero.1.trans (le_max_left _ _), max_lt hZero.2 hProd.2⟩
    simp only [wordGate, earlier, ← BitVec.ofInt_mul, signedMax_ofInt hZero hProd, signedMin_ofInt hUpper hMax]
  | minimum a m b n =>
    have ha := fitsHere (m*intEval C u (child g a)) (by simp [form, compareOperands])
    have hb := fitsHere (n*intEval C u (child g b)) (by simp [form, compareOperands])
    simp only [wordGate, earlier, ← BitVec.ofInt_mul, signedMin_ofInt ha hb]
  | maximum a m b n =>
    have ha := fitsHere (m*intEval C u (child g a)) (by simp [form, compareOperands])
    have hb := fitsHere (n*intEval C u (child g b)) (by simp [form, compareOperands])
    simp only [wordGate, earlier, ← BitVec.ofInt_mul, signedMax_ofInt ha hb]

end PEqualNP.ResolutionCover.RationalSimulation
