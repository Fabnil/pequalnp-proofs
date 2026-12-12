import Mathlib

namespace PEqualNP.Research.FormulaCursorMark

def roundedMark (q k : ℕ) (offset : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v < 4 * q then
    (q + 2 * k) * (v / q) + v % q + offset (v / q)
  else
    v + 8 * k

theorem quotientSmall {q v : ℕ} (positive : 0 < q) (small : v < 4 * q) :
    v / q < 4 := by
  exact (Nat.div_lt_iff_lt_mul positive).mpr small

theorem coreBlockOrder {q k r s u v firstOffset secondOffset : ℕ}
    (separate : r < s) (small : u < q) (offsetBound : firstOffset ≤ 2 * k) :
    (q + 2 * k) * r + u + firstOffset <
      (q + 2 * k) * s + v + secondOffset := by
  have expanded := Nat.mul_le_mul_left (q + 2 * k) (show r + 1 ≤ s by omega)
  rw [Nat.mul_add, Nat.mul_one] at expanded
  omega

theorem roundedMark_displacement {q k : ℕ} (positive : 0 < q) (offset : ℕ → ℕ)
    (bounded : ∀ r < 4, offset r ≤ 2 * k) (v : ℕ) :
    v ≤ roundedMark q k offset v ∧ roundedMark q k offset v ≤ v + 8 * k := by
  by_cases small : v < 4 * q
  · have quotient := quotientSmall positive small
    have scaleBound := Nat.mul_le_mul_left (2 * k) (show v / q ≤ 3 by omega)
    have offsetBound := bounded (v / q) quotient
    have decomposition := Nat.mod_add_div v q
    simp only [roundedMark, small, ite_true, Nat.add_mul]
    omega
  · simp only [roundedMark, small, ite_false]
    omega

theorem roundedMark_strictMono {q k : ℕ} (positive : 0 < q) (offset : ℕ → ℕ)
    (bounded : ∀ r < 4, offset r ≤ 2 * k) : StrictMono (roundedMark q k offset) := by
  intro u v ordered
  by_cases smallV : v < 4 * q
  · have smallU : u < 4 * q := by omega
    have increasing : u / q ≤ v / q := Nat.div_le_div_right (Nat.le_of_lt ordered)
    simp only [roundedMark, smallU, smallV, ite_true]
    by_cases same : u / q = v / q
    · have left := Nat.mod_add_div u q
      have right := Nat.mod_add_div v q
      rw [same] at left ⊢
      omega
    · exact coreBlockOrder (by omega) (Nat.mod_lt _ positive)
        (bounded _ (quotientSmall positive smallU))
  · have left := (roundedMark_displacement positive offset bounded u).2
    have right : roundedMark q k offset v = v + 8 * k := by
      simp [roundedMark, smallV]
    rw [right]
    omega

theorem roundedMark_core {q k : ℕ} (positive : 0 < q) (offset : ℕ → ℕ)
    {r a : ℕ} (block : r < 4) (payload : a < q) :
    roundedMark q k offset (q * r + a) = (q + 2 * k) * r + a + offset r := by
  have small : q * r + a < 4 * q := by
    have next := Nat.mul_le_mul_left q (show r + 1 ≤ 4 by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q 4] at next
    omega
  simp only [roundedMark, small, ite_true]
  rw [Nat.mul_comm q r, Nat.add_comm (r * q) a]
  have modValue : (a + r * q) % q = a := by
    simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt payload]
  have divValue : (a + r * q) / q = r := by
    rw [Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt payload, Nat.zero_add]
  rw [modValue, divValue]

theorem eraseChildren (stride payload offset : ℕ) (left right : Bool) :
    let marked := stride * (left.toNat + 2 * right.toNat) + payload + offset
    2 * stride * right.toNat ≤ marked ∧
      stride * left.toNat ≤ marked - 2 * stride * right.toNat ∧
      marked - 2 * stride * right.toNat - stride * left.toNat = payload + offset := by
  cases left <;> cases right <;> simp [Bool.toNat] <;> omega

theorem signedOffset {weight pad : ℤ} (weightLower : -pad ≤ weight)
    (weightUpper : weight ≤ pad) (value : Bool) :
    0 ≤ pad + weight * (value.toNat : ℤ) ∧
      pad + weight * (value.toNat : ℤ) ≤ 2 * pad := by
  cases value <;> simp [Bool.toNat] <;> omega

theorem finishSigned {payload weight pad : ℤ} (value : Bool)
    (valid : 0 ≤ payload + weight * (value.toNat : ℤ)) :
    pad ≤ payload + (pad + weight * (value.toNat : ℤ)) ∧
      payload + (pad + weight * (value.toNat : ℤ)) - pad =
        payload + weight * (value.toNat : ℤ) := by
  omega

end PEqualNP.Research.FormulaCursorMark

#print axioms PEqualNP.Research.FormulaCursorMark.quotientSmall
#print axioms PEqualNP.Research.FormulaCursorMark.coreBlockOrder
#print axioms PEqualNP.Research.FormulaCursorMark.roundedMark_displacement
#print axioms PEqualNP.Research.FormulaCursorMark.roundedMark_strictMono
#print axioms PEqualNP.Research.FormulaCursorMark.roundedMark_core
#print axioms PEqualNP.Research.FormulaCursorMark.eraseChildren
#print axioms PEqualNP.Research.FormulaCursorMark.signedOffset
#print axioms PEqualNP.Research.FormulaCursorMark.finishSigned
