import Mathlib

namespace PEqualNP.Research.CubicLatchCapacity

abbrev Row := Fin 4 → Fin 4

def faceParity (f : Fin 4 → Bool) : Bool :=
  (f 0 ^^ f 1) ^^ (f 2 ^^ f 3)

def lowCoefficient (f : Row) : Bool := faceParity (fun i => (f i).val.testBit 0)
def highCoefficient (f : Row) : Bool := faceParity (fun i => (f i).val.testBit 1)

private theorem strict_endpoints (f : Row) (hm : Monotone f)
    (hodd : lowCoefficient f = true) : f 0 < f 3 := by
  have hle : f 0 ≤ f 3 := hm (by decide)
  apply lt_of_le_of_ne hle
  intro hsame
  have hconstant (i : Fin 4) : f i = f 0 := by
    have hmin : (0 : Fin 4) ≤ i := Fin.zero_le i
    have hmax : i ≤ (3 : Fin 4) := by exact_mod_cast (show i.val ≤ 3 by omega)
    exact le_antisymm (by simpa [hsame] using hm hmax) (hm hmin)
  simp [lowCoefficient, faceParity, hconstant] at hodd

theorem odd_low_merge_forces_different_high
    (a b c : Row) (ha : Monotone a) (hb : Monotone b) (hc : Monotone c)
    (haOdd : lowCoefficient a = true) (hbOdd : lowCoefficient b = true)
    (hcOdd : lowCoefficient c = true) (hab : a 3 ≤ b 0) (hbc : b 3 ≤ c 0) :
    highCoefficient a = false ∧ highCoefficient b = true ∧ highCoefficient c = false := by
  have haLt : (a 0).val < (a 3).val := strict_endpoints a ha haOdd
  have hbLt : (b 0).val < (b 3).val := strict_endpoints b hb hbOdd
  have hcLt : (c 0).val < (c 3).val := strict_endpoints c hc hcOdd
  have hab' : (a 3).val ≤ (b 0).val := hab
  have hbc' : (b 3).val ≤ (c 0).val := hbc
  have ha3 : (a 3).val = 1 := by omega
  have hb0 : (b 0).val = 1 := by omega
  have hb3 : (b 3).val = 2 := by omega
  have hc0 : (c 0).val = 2 := by omega
  have lowerBit (x : Fin 4) (hx : x.val ≤ 1) : x.val.testBit 1 = false := by
    revert x
    decide
  have upperBit (x : Fin 4) (hx : 2 ≤ x.val) : x.val.testBit 1 = true := by
    revert x
    decide
  have middleBits (x : Fin 4) (hl : 1 ≤ x.val) (hu : x.val ≤ 2) :
      x.val.testBit 1 = !(x.val.testBit 0) := by
    revert x
    decide
  have haB (i : Fin 4) : (a i).val.testBit 1 = false := by
    have hi : (a i).val ≤ (a 3).val := ha (by exact_mod_cast (show i.val ≤ 3 by omega))
    exact lowerBit _ (by omega)
  have hbB (i : Fin 4) : (b i).val.testBit 1 = !((b i).val.testBit 0) := by
    have hmin : (b 0).val ≤ (b i).val := hb (Fin.zero_le i)
    have hmax : (b i).val ≤ (b 3).val := hb (by exact_mod_cast (show i.val ≤ 3 by omega))
    exact middleBits _ (by omega) (by omega)
  have hcB (i : Fin 4) : (c i).val.testBit 1 = true := by
    have hi : (c 0).val ≤ (c i).val := hc (Fin.zero_le i)
    exact upperBit _ (by omega)
  have parity_negation (w x y z : Bool) :
      ((!w ^^ !x) ^^ (!y ^^ !z)) = ((w ^^ x) ^^ (y ^^ z)) := by
    cases w <;> cases x <;> cases y <;> cases z <;> decide
  refine ⟨by simp [highCoefficient, faceParity, haB], ?_, by simp [highCoefficient, faceParity, hcB]⟩
  change (((b 0).val.testBit 1 ^^ (b 1).val.testBit 1) ^^
      ((b 2).val.testBit 1 ^^ (b 3).val.testBit 1)) = true
  rw [hbB, hbB, hbB, hbB, parity_negation]
  exact hbOdd

theorem even_top_preserves_half_or_constant : ∀ f : Fin 4 → Bool,
    Monotone f → faceParity f = false →
    f = (fun _ => false) ∨ f = (fun _ => true) ∨ f = (fun i => i.val.testBit 1) := by
  decide +kernel

theorem three_ordered_blocks_separate_parities (a b c : Fin 4 → Fin 4)
    (ha : Monotone a) (hb : Monotone b) (hc : Monotone c)
    (hab : a 3 ≤ b 0) (hbc : b 3 ≤ c 0)
    (hodd : ∀ f ∈ [a, b, c],
      (((f 0).val.testBit 0 ^^ (f 1).val.testBit 0) ^^
        ((f 2).val.testBit 0 ^^ (f 3).val.testBit 0)) = true) :
    (((a 0).val.testBit 1 ^^ (a 1).val.testBit 1) ^^
        ((a 2).val.testBit 1 ^^ (a 3).val.testBit 1)) ≠
      (((b 0).val.testBit 1 ^^ (b 1).val.testBit 1) ^^
        ((b 2).val.testBit 1 ^^ (b 3).val.testBit 1)) := by
  obtain ⟨haParity, hbParity, _⟩ :=
    odd_low_merge_forces_different_high a b c ha hb hc
      (hodd a (by simp)) (hodd b (by simp)) (hodd c (by simp)) hab hbc
  change highCoefficient a ≠ highCoefficient b
  rw [haParity, hbParity]
  decide

#print axioms odd_low_merge_forces_different_high
#print axioms even_top_preserves_half_or_constant
#print axioms three_ordered_blocks_separate_parities

end PEqualNP.Research.CubicLatchCapacity
