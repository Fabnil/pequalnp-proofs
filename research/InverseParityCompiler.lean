import CriticalInversion
import IndexedInverseVerify
import CriticalPairEnvelope
import DropRankNearFischer

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {a b p r g k : ℕ}
variable {F : (Fin a → Bool) → Fin b → Bool} {I : (Fin b → Bool) → Fin a → Bool}

theorem separates_of_leftInverse (inverse : Function.LeftInverse I F) :
    Separates (inverseVerifier F true) (inverseVerifier F false)
      (fun z => selectedBit (readMask z) (I (readImage z))) := by
  have value (desired : Bool) (z u : Fin (b+a) → Bool)
      (passes : inverseVerifier F desired z u = true) :
      selectedBit (readMask z) (I (readImage z)) = desired := by
    obtain ⟨relation,bit⟩ := (inverseVerifier_iff F desired z u).mp passes
    rw [← relation,inverse]
    exact bit
  exact ⟨value true,value false⟩

def inverseVerifierGateBudget (a b g : ℕ) : ℕ :=
  g+6*b+2*a+4

/-- The auxiliary parity function already has a small ordinary circuit
if the forward map does. -/
theorem cb_inverseParity (p : ℕ) (forward : Cmp (Fin a) (Fin b) g F) :
    Cb (Fin (6*(b+a)+p)) (pairParityGateBudget (b+a) p
      (inverseVerifierGateBudget a b g) (inverseVerifierGateBudget a b g)) (inverseParity p F) :=
  cb_pairParity p (verifierCircuit_inverseVerifier forward true)
    (verifierCircuit_inverseVerifier forward false)

/-- A circuit for a left inverse lets the ordinary implementation meet
the critical negation budget with polynomial growth in size. -/
theorem inverseParity_negation_of_inverter (positive : 0 < b+a)
    (shape : 6*(b+a)+p+1 = 2*2^r) (forward : Cmp (Fin a) (Fin b) g F)
    (backward : Cmp (Fin b) (Fin a) k I) (inverse : Function.LeftInverse I F) :
    NegationComputes (pairParityPolynomialBound (6*(b+a)+p)
      (inverseVerifierGateBudget a b g) (inverseVerifierGateBudget a b g) (k+2*a+1)) r (inverseParity p F) := by
  have compiled := pairParity_negation_compiles_of_separator positive shape
    (verifierCircuit_inverseVerifier forward true) (verifierCircuit_inverseVerifier forward false)
    (separates_of_leftInverse inverse) (cb_selectedBit_of_inverter backward)
  exact NegationComputes.mono compiled (pairParityNegationBudget_le_polynomial shape)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
