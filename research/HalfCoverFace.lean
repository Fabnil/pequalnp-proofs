import RankCoverFace
import BalancedAffineLowerBound

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (RankInput ExactRankOptimizer BalancedInput ApproximatesBalanced)
open Polytope (LinearFormulation matchingPolytope)
open scoped BigOperators

variable {s : ℕ}

theorem rankInput_iff_balancedInput {B : Finset Triple} {q : ℕ} (half : B.card=2*q)
    (w : ↥B → ℝ) : RankInput B q w ↔ BalancedInput B w := by
  have balance : B.card/2 = q := by omega
  simp [RankInput, BalancedInput, balance]

/-- A circuit exact on balanced binary weights gives an extended formulation
with two inequalities per maximum if every cover occupies half the board. -/
theorem balanced_optimizer_matching_formulation {B : Finset Triple} {q : ℕ}
    (C : Circuit ↥B s) (natural : NatMaxPlus C) (half : B.card=2*q) (qThree : 3≤q)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (possible : Satisfiable (perfectCNF B))
    (exactness : ApproximatesBalanced B (fun w => eval C w C.output) 0) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*C.maximumGates.card)) := by
  apply rank_optimizer_matching_formulation C natural banks degree (by omega) possible
  intro w rank
  obtain ⟨upper, flags, fit, lower⟩ := exactness w ((rankInput_iff_balancedInput half w).mp rank)
  have upper' (flags) (fit) := by simpa only [add_zero] using upper flags fit
  exact ⟨upper',⟨flags,fit,le_antisymm (by simpa only [add_zero] using lower) (upper' flags fit)⟩⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus
