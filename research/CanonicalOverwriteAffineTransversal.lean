import Mathlib

namespace PEqualNP.Research

theorem canonical_overwrite_affine_transversal (sign α β γ d : Bool) :
    let upper := fun (c b a : Bool) => if b = sign then (c, a) else (!sign, c)
    let retains := fun (c b a : Bool) =>
      Bool.xor d (Bool.xor (α && c) (Bool.xor (β && b) (γ && a)))
    (∀ c b a c' b' a',
      retains c b a = true → retains c' b' a' = true →
      upper c b a = upper c' b' a' → c = c' ∧ b = b' ∧ a = a') →
    ∀ c b a, retains c b a =
      (if α || β || γ then decide (b = sign) else false) := by
  cases sign <;> cases α <;> cases β <;> cases γ <;> cases d <;> decide

end PEqualNP.Research

#print axioms PEqualNP.Research.canonical_overwrite_affine_transversal
