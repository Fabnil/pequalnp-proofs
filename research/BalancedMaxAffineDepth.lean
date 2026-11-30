import BalancedCircuitReadLowerBound
import MaxAffineRead

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)
open ConnectedGap (BoardConnected)
open ExplicitReal (Circuit eval BinaryMaxAffine affineDepth exists_affine_read_certificate)

/-- A binary max-affine optimizer on these balanced boards requires affine
depth logarithmic in the number of rows. -/
theorem exists_balanced_max_affine_depth_lower_bound (n : ℕ) (positive : 0<n) :
    ∃ D : Finset Triple, n≤D.card ∧ D.card≤affineBoardSizeBound.eval n ∧ Even D.card ∧
      BoardConnected D ∧ NoShort (D.card.log2/2) D ∧ (∀ i j, (degreeFiber D i j).card≤3) ∧
      Satisfiable (perfectCNF D) ∧
      ∀ {s : ℕ} (C : Circuit ↥D s) (_binary : BinaryMaxAffine C) (ε : ℝ), 1024*ε≤D.card →
        ApproximatesBalanced D (fun w => eval C w C.output) ε →
          D.card < 512*2^(affineDepth C C.output) := by
  obtain ⟨D,grow,cap,even,connected,girth,degree,possible,high,_,bound⟩ :=
    exists_balanced_one_sided_read_certificate_lower_bound n positive
  refine ⟨D,grow,cap,even,connected,girth,degree,possible,?_⟩
  intro s C binary ε radius approx
  obtain ⟨S,small,retains⟩ := exists_affine_read_certificate C binary high C.output
  have read := bound _ ε radius approx S (fun w _ => retains w)
  exact read.trans_le (Nat.mul_le_mul_left 512 small)

end PEqualNP.ResolutionCover.BalancedSlice
