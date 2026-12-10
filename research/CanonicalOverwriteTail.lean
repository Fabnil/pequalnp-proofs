import Mathlib

namespace PEqualNP.Research.CanonicalOverwriteTail

def upper (sign c b a : Bool) : Bool × Bool :=
  if b = sign then (c, a) else (!sign, c)

def derivative (α β γ d c b a : Bool) : Bool :=
  Bool.xor d (Bool.xor (α && c) (Bool.xor (β && b) (γ && a)))

theorem retaining_slice_eq_activity_or_empty (sign α β γ d : Bool)
    (inject_on_retained : ∀ c b a c' b' a',
      derivative α β γ d c b a = true →
      derivative α β γ d c' b' a' = true →
      upper sign c b a = upper sign c' b' a' →
        c = c' ∧ b = b' ∧ a = a') :
    ∀ c b a, derivative α β γ d c b a =
      (if α || β || γ then decide (b = sign) else false) := by
  revert inject_on_retained
  cases sign <;> cases α <;> cases β <;> cases γ <;> cases d <;> decide

end PEqualNP.Research.CanonicalOverwriteTail

#print axioms PEqualNP.Research.CanonicalOverwriteTail.retaining_slice_eq_activity_or_empty
