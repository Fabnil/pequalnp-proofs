import ParametricParityCut
import ResolutionTapeFromList

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.ProofComplexity (Clause IsRefutation)
open PEqualNP.ProofComplexity.PathInterpolation (exists_tape_of_refutation)
open PEqualNP.Outside.L_lib_823 (Cb)

variable {V : Type} [DecidableEq V] {n g w K t : ℕ}
variable {f : (Fin n → Bool) → Bool} {blocks : ℕ → Set (Clause V)}
variable {ports : Fin (n+1) → (Fin n ↪ V)}

/-- The same proof tape is shared across all layers when variables at
different layers can read corresponding input coordinates. -/
theorem promisedThirdTriple_of_parametricParity_refutation
    (positive : 0 < K) (limit : K+1 ≤ 2^t) (shape : n+1 = 6*K)
    (bottom : f (fun _ => false) = true) (source : Cb (Fin n) g f)
    (encoded : ParityLayerEncoding f blocks ports)
    {proof : List (Clause V)} (refutes : IsRefutation (⋃ k, blocks k) proof)
    (wires : V → Bool ⊕ Fin n) (coherent : ∀ j i, wires (ports j i) = .inr i)
    (width : ∀ k C, C ∈ blocks k → C.card ≤ w) :
    PromisedThirdTriple (fun _ => True) f
      (criticalCutThirdBudget n K g (parametricParityCutBudget n proof.length w)) t := by
  obtain ⟨tape,_,out,empty⟩ := exists_tape_of_refutation refutes
  exact promisedThirdTriple_of_parametricResolutionTape positive limit shape bottom source
    encoded tape out empty wires coherent width

end PEqualNP.ResolutionCover.SliceComparator
