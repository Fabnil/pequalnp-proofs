import ResolutionTapeCircuit
import ResolutionTapeFromList

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.ProofComplexity (Clause IsRefutation)
open PEqualNP.ProofComplexity.PathInterpolation (exists_tape_of_refutation)
open PEqualNP.Outside.L_lib_823 (Cb)

variable {V : Type} [DecidableEq V] {n g w K t : ℕ}
variable {f : (Fin n → Bool) → Bool} {blocks : ℕ → Set (Clause V)}
variable {ports : Fin (n+1) → (Fin n ↪ V)}

/-- A native resolution refutation compiles into calibrated circuits.
The budget uses the original number of lines and only bounds axiom width. -/
theorem promisedThirdTriple_of_parityPath_refutation
    (positive : 0 < K) (limit : K+1 ≤ 2^t) (shape : n+1 = 6*K)
    (bottom : f (fun _ => false) = true) (source : Cb (Fin n) g f)
    (encoded : ParityLayerEncoding f blocks ports)
    {proof : List (Clause V)} (refutes : IsRefutation (⋃ k, blocks k) proof)
    (width : ∀ k C, C ∈ blocks k → C.card ≤ w) :
    PromisedThirdTriple (fun _ => True) f
      (criticalCutThirdBudget n K g (parityLayerCutBudget n (proof.length*(3*w+1)))) t := by
  obtain ⟨tape,_,out,empty⟩ := exists_tape_of_refutation refutes
  exact promisedThirdTriple_of_resolutionTape positive limit shape bottom source encoded tape out empty width

end PEqualNP.ResolutionCover.SliceComparator
