import HammingBandBoundedOptimization
import HammingBandNumericBudget

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)
open Polytope (point)
open SliceComparator (OnHammingBand bandNumericGateBudget bandNumericGateBudget_width_tradeoff)

/-- A min-plus size lower bound on the binary cost of a satisfiable 3DM board
forces a tradeoff between the band width and the Boolean threshold budget. -/
theorem board_cost_on_band_width_tradeoff (B : Finset Triple)
    (sat : Satisfiable (perfectCNF B)) {q d g p k t : ℕ} (room : q+d ≤ Fintype.card ↥B)
    (compiled : ∀ j : Fin (Fintype.card ↥B), Cb (Fin (Fintype.card ↥B)) g
      (fun X => decide (j.val+1 ≤ binaryBoardMinimum B sat (fun b => X (Fintype.equivFin ↥B b)))))
    (hard : ∀ (s : ℕ) (C : Circuit ↥B s),
      (∀ mask : ↥B → Bool, OnHammingBand q d (fun i => mask ((Fintype.equivFin ↥B).symm i)) →
        C.eval (point mask) C.output = (binaryBoardMinimum B sat mask : ℝ)) → 2^t ≤ s)
    (arity : B.card+1 ≤ 2^p)
    (overhead : B.card+3+B.card*(2*((B.card+2)^3+2*(g+d+2))+1) ≤ 2^k) : t ≤ p*d+k := by
  obtain ⟨s,C,small,_,value⟩ := exists_min_plus_for_board_cost_on_band B sat room compiled
  have size : s ≤ bandNumericGateBudget B.card d g B.card := by
    simpa only [bandNumericGateBudget,Fintype.card_coe] using small
  exact bandNumericGateBudget_width_tradeoff ((hard s C value).trans size) arity overhead

end PEqualNP.ResolutionCover.MinPlus
