import HammingBandMonotoneCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

def NegationComputes {n : ℕ} (s r : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ C : Circuit, Admissible n s C ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
    ∀ X, C.eval (input X) = f X

end PEqualNP.ResolutionCover.SliceComparator
