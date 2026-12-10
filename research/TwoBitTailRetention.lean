import Mathlib

namespace PEqualNP.Research.TwoBitTailRetention

def coreTop (e c a : Bool) : Bool :=
  if e then c && a else c || a

def tailDerivative (α β d c a : Bool) : Bool :=
  Bool.xor d (Bool.xor (α && c) (β && a))

theorem derivative_bias_of_injOn (e α β d : Bool)
    (h : ∀ c a c' a',
      tailDerivative α β d c a = true →
      tailDerivative α β d c' a' = true →
      coreTop e c a = coreTop e c' a' →
        c = c' ∧ a = a') :
    d = if α || β then !(Bool.xor α β && e) else false := by
  revert h
  cases e <;> cases α <;> cases β <;> cases d <;> decide

theorem reconstructed_mode_step (e j K c : Bool) :
    coreTop e c (Bool.xor j (K && c)) =
      (if Bool.xor j (K && e) = e then c else !e) := by
  cases e <;> cases j <;> cases K <;> cases c <;> decide

theorem reconstructed_retention (e j K c α β : Bool) (h : α || β) :
    tailDerivative α β (!(Bool.xor α β && e)) c (Bool.xor j (K && c)) =
      !(Bool.xor (Bool.xor α (β && K) && c)
        (Bool.xor (β && j) (Bool.xor α β && e))) := by
  revert h
  cases e <;> cases j <;> cases K <;> cases c <;> cases α <;> cases β <;> decide

end PEqualNP.Research.TwoBitTailRetention

#print axioms PEqualNP.Research.TwoBitTailRetention.derivative_bias_of_injOn
#print axioms PEqualNP.Research.TwoBitTailRetention.reconstructed_mode_step
#print axioms PEqualNP.Research.TwoBitTailRetention.reconstructed_retention
