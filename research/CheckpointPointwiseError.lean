import CriticalPointwiseApprox
import LocalCheckpointExtraction

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators NNReal

variable {m r s : ℕ} {I : Type*} [Fintype I]
variable {V W : PairVerifier m}

/-- For a forced branch, an error of the extracted bit requires an error
at one of at most half the vertices of a saturated chain. -/
theorem checkpointBit_errorMass_le (positive : 0 < m) (center : 3*m+1 = 2^r)
    (z : Fin m → Bool) (free : ConflictFree V W z) (desired : Bool)
    (hasBranch : ∃ u, (if desired then V else W) z u = true)
    (weight : I → ℝ≥0) (C : I → Circuit)
    (fit : ∀ i, Admissible (6*m+1) s (C i)) (nots : ∀ i, notCount (C i) ≤ r)
    (error : ℝ≥0)
    (pointwise : ∀ X, CheckpointPromise 1 V W X →
      pointwiseErrorMass weight (fun i Y => (C i).eval (input Y)) (pairParity 1 V W) X ≤ error) :
    (∑ i, if checkpointBit 1 (C i) z ≠ desired then weight i else 0) ≤
      ((2^r : ℕ) : ℝ≥0)*error := by
  classical
  obtain ⟨S, size, promised, forces⟩ :=
    exists_balanced_checkpoint_support V W positive center z free desired hasBranch
  let family : I → (Fin (6*m+1) → Bool) → Bool := fun i X => (C i).eval (input X)
  have wrong (i : I) (mismatch : checkpointBit 1 (C i) z ≠ desired) :
      ∃ X ∈ S, family i X ≠ pairParity 1 V W X := by
    by_contra! agrees
    exact mismatch (forces (C i) (fit i) (nots i) agrees)
  refine (sampleMass_le_sum_pointwiseErrorMass weight family (pairParity 1 V W) S
    (fun i => checkpointBit 1 (C i) z ≠ desired) wrong).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, error := Finset.sum_le_sum (fun X mem => pointwise X (promised X mem))
    _ = (S.card : ℝ≥0)*error := by simp [nsmul_eq_mul]
    _ ≤ ((2^r : ℕ) : ℝ≥0)*error := by gcongr

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
