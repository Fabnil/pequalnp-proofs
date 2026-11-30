import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823

private def widenSource (w : ℕ) (i : Fin (w + 2)) : Fin (w + 1) :=
  if h : i.val < w + 1 then ⟨i.val, h⟩ else Fin.last w

/-- One-bit signed extension only routes or duplicates existing wires. -/
theorem cw_signExtend_one {ι : Type} {w S : ℕ} {f : (ι → Bool) → BitVec (w + 1)}
    (h : Cw ι (w + 1) S f) : Cw ι (w + 2) S (fun v => (f v).signExtend (w + 2)) := by
  have wired : Cmp ι (Fin (w + 2)) S (fun v i => (f v).getLsbD (widenSource w i).val) := by
    simpa only [Nat.add_zero] using Cmp.comp h (Cmp.wire (widenSource w))
  refine Cmp.congr wired ?_
  intro v i
  change (f v).getLsbD (widenSource w i).val = ((f v).signExtend (w + 2)).getLsbD i.val
  rw [BitVec.getLsbD_signExtend, decide_eq_true i.isLt, Bool.true_and]
  by_cases h : i.val < w + 1
  · simp [widenSource, h]
  · simp [widenSource, h, BitVec.msb_eq_getLsbD_last, show w + 1 - 1 = w by omega]

/-- The difference of two signed words is exact after one-bit extension. -/
theorem toInt_widened_sub {w : ℕ} (x y : BitVec (w + 1)) :
    (y.signExtend (w + 2) - x.signExtend (w + 2)).toInt = y.toInt - x.toInt := by
  have hxLo := BitVec.le_two_mul_toInt (x := x)
  have hxHi := BitVec.two_mul_toInt_lt (x := x)
  have hyLo := BitVec.le_two_mul_toInt (x := y)
  have hyHi := BitVec.two_mul_toInt_lt (x := y)
  have modulus : ((2 ^ (w + 2) : ℕ) : ℤ) = (2 : ℤ) ^ (w + 1) * 2 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (pow_succ (2 : ℤ) (w + 1))
  simp only [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (show w + 1 ≤ w + 2 by omega)]
  apply Int.bmod_eq_of_le_mul_two
  · rw [modulus]
    omega
  · rw [modulus]
    omega

theorem signed_le_widened_sub {w : ℕ} (x y : BitVec (w + 1)) :
    Bool.not (y.signExtend (w + 2) - x.signExtend (w + 2)).msb = decide (x.toInt ≤ y.toInt) := by
  rw [BitVec.msb_eq_toInt, toInt_widened_sub]
  by_cases le : x.toInt ≤ y.toInt
  · have nonneg : ¬ y.toInt-x.toInt < 0 := by omega
    simp [le, nonneg]
  · have neg : y.toInt-x.toInt < 0 := by omega
    simp [le, neg]

/-- Signed comparison using one widened subtraction and one NOT of its sign. -/
theorem cb_signed_le {ι : Type} {w S T : ℕ} {f g : (ι → Bool) → BitVec (w + 1)}
    (hf : Cw ι (w + 1) S f) (hg : Cw ι (w + 1) T g) :
    Cb ι (S + T + 20 * (w + 3) + 1) (fun v => decide ((f v).toInt ≤ (g v).toInt)) := by
  have difference := Cw.sub (cw_signExtend_one hg) (cw_signExtend_one hf)
  have check := Cb.comp difference (Cb.not (Cb.var (Fin.last (w + 1))))
  refine Cb.congr (Cb.mono check (by omega)) ?_
  intro v
  change (!((g v).signExtend (w + 2) - (f v).signExtend (w + 2)).getLsbD (w + 1)) = _
  simpa only [BitVec.msb_eq_getLsbD_last, show w + 2 - 1 = w + 1 by omega] using
    signed_le_widened_sub (f v) (g v)

/-- The zero-cost input words are supplied by predecessor taps at instantiation. -/
theorem cb_signed_le_inputs (w : ℕ) :
    Cb (Fin (w + 1) ⊕ Fin (w + 1)) (20 * (w + 3) + 1)
      (fun v => decide ((bv (fun i => v (.inl i))).toInt ≤ (bv (fun i => v (.inr i))).toInt)) := by
  simpa only [Nat.zero_add] using
    (cb_signed_le (w := w) (Cw.var (ι := Fin (w + 1) ⊕ Fin (w + 1)) Sum.inl)
      (Cw.var (ι := Fin (w + 1) ⊕ Fin (w + 1)) Sum.inr))

theorem cw_mul_const {ι : Type} {W S : ℕ} {f : (ι → Bool) → BitVec W}
    (h : Cw ι W S f) (a : ℤ) :
    Cw ι W (S + W + 30 * (W + 1) ^ 2) (fun v => f v * BitVec.ofInt W a) :=
  Cw.mul h (Cw.const (BitVec.ofInt W a))

/-- A stage reads arbitrary old taps and retains the other registers at no gate cost. -/
theorem cmp_update_stock {ι κ σ : Type} {S : ℕ} {F : (ι → Bool) → κ → Bool}
    (h : Cmp ι κ S F) (read : ι → σ) (next : σ → σ ⊕ κ) :
    Cmp σ σ S (fun v j => (next j).elim v (F (fun k => v (read k)))) := by
  simpa only [Nat.add_zero] using Cmp.comp (Cmp.keep (Cmp.sel read h)) (Cmp.wire next)

end PEqualNP.ResolutionCover.RationalSimulation

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823

/-- Encode a coefficient, multiply one word, and add the product to the accumulator. -/
def affineWordTermCost (W : ℕ) : ℕ :=
  W + 30 * (W + 1)^2 + 20 * (W + 1)

/-- Predecessor addresses are existing word wires, so reading a term's operand adds no gates. -/
theorem cw_fold_affine_terms {ι α : Type} {W S : ℕ} {φ : (ι → Bool) → BitVec W}
    (seed : Cw ι W S φ) (σ : α → Fin W → ι) (terms : List (α × ℤ)) :
    Cw ι W (S + terms.length * affineWordTermCost W)
      (fun v => terms.foldl
        (fun acc term => acc + BitVec.ofInt W term.2 * bv (fun i => v (σ term.1 i)))
        (φ v)) := by
  induction terms generalizing S φ with
  | nil =>
    simpa only [List.length_nil, List.foldl_nil, Nat.zero_mul, Nat.add_zero] using seed
  | cons term rest ih =>
    have product := Cw.mul (Cw.const (ι := ι) (BitVec.ofInt W term.2))
      (Cw.var (σ term.1))
    have next : Cw ι W (S + affineWordTermCost W)
        (fun v => φ v + BitVec.ofInt W term.2 * bv (fun i => v (σ term.1 i))) := by
      simpa only [affineWordTermCost, Nat.add_zero, Nat.add_assoc] using Cw.add seed product
    have budget :
        (S + affineWordTermCost W) + rest.length * affineWordTermCost W =
          S + (term :: rest).length * affineWordTermCost W := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      ac_rfl
    rw [← budget]
    exact ih next

theorem cw_affine_word {ι α : Type} {W : ℕ} (σ : α → Fin W → ι) (bias : ℤ)
    (terms : List (α × ℤ)) :
    Cw ι W (W + terms.length * affineWordTermCost W)
      (fun v => terms.foldl
        (fun acc term => acc + BitVec.ofInt W term.2 * bv (fun i => v (σ term.1 i)))
        (BitVec.ofInt W bias)) :=
  cw_fold_affine_terms (Cw.const (ι := ι) (BitVec.ofInt W bias)) σ terms

end PEqualNP.ResolutionCover.RationalSimulation
