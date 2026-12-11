import Mathlib

namespace SwitchMatchingConflict

structure Literal where
  port : Bool
  sign : Bool
  deriving DecidableEq

def partner (phase : Bool) (u : Literal) : Literal :=
  ⟨!u.port, u.sign ^^ phase⟩

theorem partner_involutive (phase : Bool) : Function.Involutive (partner phase) := by
  rintro ⟨port, sign⟩
  cases phase <;> cases port <;> cases sign <;> decide

theorem opposite_switches_share (p q : Bool) (u v : Literal) :
    p ≠ q → u = v ∨ u = partner q v ∨ partner p u = v ∨ partner p u = partner q v := by
  rcases u with ⟨up, us⟩
  rcases v with ⟨vp, vs⟩
  cases p <;> cases q <;> cases up <;> cases us <;> cases vp <;> cases vs <;> decide

theorem mixed_chain (p q : Bool) (u v : Literal) (hpq : p ≠ q)
    (hsource : u ≠ v) (hsink : partner p u ≠ partner q v) :
    u = partner q v ∨ partner p u = v := by
  rcases opposite_switches_share p q u v hpq with h | h | h | h
  · exact False.elim (hsource h)
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hsink h)

end SwitchMatchingConflict
