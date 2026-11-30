import MinusReuseEvaluation
import MinusReuseCorrelation

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open CorrelationTrace (Pair)
open PerfectCover (Triple)
open Polytope (correlationPolytope matchingPolytope readCoordinates)

variable {V : Type} {s : ℕ}

/-- Maximum number of additions on a path. Maximum gates can be arbitrarily deep. -/
def additionDepth (C : Circuit V s) (g : Fin s) : ℕ :=
  match C.gates g with
  | .input _ | .constant _ => 0
  | .scale _ _ a => additionDepth C (child g a)
  | .maximum l r => max (additionDepth C (child g l)) (additionDepth C (child g r))
  | .add l r => max (additionDepth C (child g l)) (additionDepth C (child g r)) + 1
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- An optimal unfolding can use the shared negative leaf at most twice as
often after each layer of additions. -/
theorem minimumMinusUse_le_two_pow_additionDepth (C : Circuit V s) (w : V → ℝ) (g : Fin s) :
    minimumMinusUse C w g ≤ 2^additionDepth C g := by
  rw [minimumMinusUse,additionDepth]
  cases gate : C.gates g with
  | input _ | scale _ _ _ => simp
  | constant c =>
    change (if c = -1 then (1:ℕ) else 0)≤1
    split <;> decide
  | maximum l r =>
    have left := (minimumMinusUse_le_two_pow_additionDepth C w (child g l)).trans
      (Nat.pow_le_pow_right (by decide) (le_max_left (additionDepth C (child g l))
        (additionDepth C (child g r))))
    have right := (minimumMinusUse_le_two_pow_additionDepth C w (child g r)).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right (additionDepth C (child g l))
        (additionDepth C (child g r))))
    change (if eval C w (child g l)<eval C w (child g r) then minimumMinusUse C w (child g r)
      else if eval C w (child g r)<eval C w (child g l) then minimumMinusUse C w (child g l)
      else min (minimumMinusUse C w (child g l)) (minimumMinusUse C w (child g r))) ≤
        2^max (additionDepth C (child g l)) (additionDepth C (child g r))
    split
    · exact right
    · split
      · exact left
      · exact (min_le_left _ _).trans left
  | add l r =>
    let d := max (additionDepth C (child g l)) (additionDepth C (child g r))
    have left := (minimumMinusUse_le_two_pow_additionDepth C w (child g l)).trans
      (Nat.pow_le_pow_right (by decide) (show additionDepth C (child g l)≤d from le_max_left _ _))
    have right := (minimumMinusUse_le_two_pow_additionDepth C w (child g r)).trans
      (Nat.pow_le_pow_right (by decide) (show additionDepth C (child g r)≤d from le_max_right _ _))
    change minimumMinusUse C w (child g l)+minimumMinusUse C w (child g r) ≤ 2^(d+1)
    rw [pow_succ]
    omega
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem minus_reuse_bound_of_addition_depth {B : Finset Triple} {n q E : ℕ} {ε L : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card=2*q) (qLarge : 3≤q)
    (room : 3*(2*E+1)≤q) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card=q)
    (degree : ∀ i j, (degreeFiber B i j).card≤3) (error : ε≤(E:ℝ))
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (tap : Pair n ↪ ↥B) (projects : readCoordinates tap '' matchingPolytope B = correlationPolytope n)
    (hard : CorrelationRelaxationBound n (32*((2^additionDepth C C.output:ℕ):ℝ)+78*(E:ℝ)) L) :
    L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  let K := 2^additionDepth C C.output
  have witnesses : MinusProbeWitnesses C K := (minusProbeWitnesses_iff_minimumMinusUse C shape K).mpr
    (fun _ _ => minimumMinusUse_le_two_pow_additionDepth C _ _)
  exact minus_reuse_maximum_bound_of_projection C shape half qLarge room banks degree
    error approx witnesses tap projects hard

end PEqualNP.ResolutionCover.ScaledMaxPlus
