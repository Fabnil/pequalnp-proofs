import UnambiguousWitnessCheck
import CriticalPairAllOptimal
import FixedPivotSeparator
import InverseCircuitWiring
import CriticalPairEnvelope
import DropRankNearFischer

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {a b p r s g k : ℕ} {V : (Fin a → Bool) → (Fin b → Bool) → Bool}

def witnessParity (p : ℕ) (V : (Fin a → Bool) → (Fin b → Bool) → Bool) :
    (Fin (6*(a+b)+p) → Bool) → Bool :=
  pairParity p (witnessVerifier V true) (witnessVerifier V false)

theorem witnessParity_negation_feasible_iff (positive : 0 < a+b)
    (shape : 6*(a+b)+p+1 = 2*2^r) :
    (∃ s, NegationComputes s r (witnessParity p V)) ↔ Unambiguous V :=
  (exists_pairParity_negation_iff positive shape).trans (witnessVerifier_disjoint_iff_unambiguous V)

theorem witnessParity_negation_minimum (positive : 0 < a+b)
    (shape : 6*(a+b)+p+1 = 2*2^r) (unique : Unambiguous V) :
    IsLeast {t : ℕ | ∃ s, NegationComputes s t (witnessParity p V)} r := by
  refine ⟨(witnessParity_negation_feasible_iff positive shape).mpr unique,?_⟩
  rintro t ⟨_,compiled⟩
  exact pairParity_negation_budget_ge_all positive shape compiled

def extractedWitnessBudget (a b r s : ℕ) : ℕ :=
  2+b*fixedPivotSeparatorBudget (a+b) r s

/-- Recover the unique witness whenever it exists. The selector can
return any word when the verifier has no accepting witness. -/
theorem witnessSelector_of_witnessParity_negationComputes (positive : 0 < a+b)
    (shape : 6*(a+b)+p+1 = 2*2^r) (compiled : NegationComputes s r (witnessParity p V)) :
    ∃ S : (Fin a → Bool) → Fin b → Bool,
      Cmp (Fin a) (Fin b) (extractedWitnessBudget a b r s) S ∧ SelectsWitness V S := by
  obtain ⟨d,separates,small⟩ := fixedPivotSeparator_of_pairParity_negationComputes positive shape compiled
  refine ⟨fun x i => d (queryWord x i),cmp_inverseBitsBySeparator small,?_⟩
  intro x u accepted
  funext i
  exact separator_reads_witnessBit V separates x u accepted i

abbrev ChecksWitness (g : ℕ) (V : (Fin a → Bool) → (Fin b → Bool) → Bool) : Prop :=
  Cb (Fin a ⊕ Fin b) g (fun z => V (z ∘ Sum.inl) (z ∘ Sum.inr))

theorem cb_hasWitness_of_selector (check : ChecksWitness g V)
    {S : (Fin a → Bool) → Fin b → Bool} (select : Cmp (Fin a) (Fin b) k S)
    (correct : SelectsWitness V S) :
    Cb (Fin a) (k+g) (fun x => decide (∃ u, V x u = true)) := by
  apply Cb.congr (Cb.comp select.keep check)
  intro x
  change V x (S x) = decide (∃ u, V x u = true)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ⟨fun accept => ⟨S x,accept⟩,fun ⟨u,accept⟩ => by rwa [correct x u accept]⟩

theorem cb_hasWitness_of_witnessParity_negationComputes (positive : 0 < a+b)
    (shape : 6*(a+b)+p+1 = 2*2^r) (check : ChecksWitness g V)
    (compiled : NegationComputes s r (witnessParity p V)) :
    Cb (Fin a) (extractedWitnessBudget a b r s+g) (fun x => decide (∃ u, V x u = true)) := by
  obtain ⟨S,small,correct⟩ := witnessSelector_of_witnessParity_negationComputes positive shape compiled
  exact cb_hasWitness_of_selector check small correct

def witnessParityOrdinaryBudget (a b p g : ℕ) : ℕ :=
  pairParityGateBudget (a+b) p (g+2*b+3) (g+2*b+3)

theorem cb_witnessParity (p : ℕ) (check : ChecksWitness g V) :
    Cb (Fin (6*(a+b)+p)) (witnessParityOrdinaryBudget a b p g) (witnessParity p V) :=
  cb_pairParity p (verifierCircuit_witnessVerifier check true) (verifierCircuit_witnessVerifier check false)

def witnessParityPolynomialBound (a b p g k : ℕ) : ℕ :=
  pairParityPolynomialBound (6*(a+b)+p) (g+2*b+3) (g+2*b+3) (k+2*b+1)

theorem witnessParity_negation_of_selector (positive : 0 < a+b)
    (shape : 6*(a+b)+p+1 = 2*2^r) (check : ChecksWitness g V)
    {S : (Fin a → Bool) → Fin b → Bool} (select : Cmp (Fin a) (Fin b) k S)
    (correct : SelectsWitness V S) :
    NegationComputes (witnessParityPolynomialBound a b p g k) r (witnessParity p V) := by
  have result := pairParity_negation_compiles_of_separator positive shape
    (verifierCircuit_witnessVerifier check true) (verifierCircuit_witnessVerifier check false)
    (witnessSeparator_separates V S correct) (cb_selectedBit_of_inverter select)
  exact NegationComputes.mono result (pairParityNegationBudget_le_polynomial shape)

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
