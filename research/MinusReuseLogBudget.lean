import MinusReusePowerBudget

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open BalancedSlice (ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (averageRead correlationPolytope matchingPolytope)

/-- A logarithmic factor in the budget lets the reuse plus error approach the square
root of the board size. The correlation dimension is `m^(d+1)` and the logarithm
of the board size grows as `m^d` for fixed positive `d`. -/
theorem matching_averaged_minus_log_budget (m d : ℕ) (five : 5 ≤ m) (dPos : 0 < d) :
    let n : ℕ := m^(d+1)
    let R : ℕ := 2^(2543452160*m^d)
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n × Fin R → ↥B),
      n+n*n*R ≤ B.card ∧ B.card ≤ 2543452160*n^4*R^2 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3 ≤ q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun x => x i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ averageRead tap '' matchingPolytope B = correlationPolytope n ∧
      ∀ s (C : Circuit ↥B s) (K E : ℕ) (ε L : ℝ), SharedMinusUnit C → ε ≤ (E:ℝ) →
        ApproximatesBalanced B (fun w => eval C w C.output) ε → MinusProbeWitnesses C K →
        (K+E)^(2*d) * B.card.log2^(4*(d+1)) ≤ B.card^d → CorrelationRelaxationBound n 78 L →
          L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  let a : ℕ := 2543452160
  let n : ℕ := m^(d+1)
  let exponent : ℕ := a*m^d
  let R : ℕ := 2^exponent
  have aPos : 0 < a := by decide
  have mPos : 0 < m := by omega
  have nFive : 5 ≤ n := five.trans (by
    dsimp [n]
    simpa only [pow_one] using Nat.pow_le_pow_right mPos (by omega : 1 ≤ d+1))
  have nPos : 0 < n := by omega
  have rPos : 0 < R := by dsimp [R]; positivity
  obtain ⟨B,q,tap,lower,upper,connected,long,qLarge,half,banks,degree,possible,injective,projects,transfer⟩ :=
    matching_averaged_minus_reuse_log_girth n R nPos rPos
  have large : 18 ≤ n*n :=
    (show 18 ≤ 5*5 by decide).trans (Nat.mul_le_mul nFive nFive)
  have atLeast : 18*R ≤ B.card := by
    have multiplied := Nat.mul_le_mul_right R large
    omega
  have logLower : exponent ≤ B.card.log2 :=
    (Nat.le_log2 (show B.card ≠ 0 by omega)).mpr (show R ≤ B.card by omega)
  have samePower : n^(4*d) = (m^d)^(4*(d+1)) := by
    dsimp [n]
    rw [← pow_mul, ← pow_mul, show (d+1)*(4*d) = d*(4*(d+1)) by ring]
  have logFactor : a^d*n^(4*d) ≤ B.card.log2^(4*(d+1)) := calc
    _ = a^d*(m^d)^(4*(d+1)) := by rw [samePower]
    _ ≤ a^(4*(d+1))*(m^d)^(4*(d+1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right aPos (by omega))
    _ = exponent^(4*(d+1)) := by simp only [exponent, mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left logLower _
  have upperPower : B.card^d ≤ (a^d*n^(4*d))*R^(2*d) := calc
    _ ≤ (a*n^4*R^2)^d := Nat.pow_le_pow_left upper _
    _ = _ := by simp only [mul_pow, ← pow_mul]
  have factorPos : 0 < a^d*n^(4*d) := Nat.mul_pos (Nat.pow_pos aPos) (Nat.pow_pos nPos)
  refine ⟨B,q,tap,lower,upper,connected,long,qLarge,half,banks,degree,possible,injective,projects,?_⟩
  intro s C K E ε L shape error approx witnesses budget hard
  have cancelled : (K+E)^(2*d) ≤ R^(2*d) := by
    apply Nat.le_of_mul_le_mul_right _ factorPos
    calc
      _ ≤ (K+E)^(2*d)*B.card.log2^(4*(d+1)) := Nat.mul_le_mul_left _ logFactor
      _ ≤ B.card^d := budget
      _ ≤ (a^d*n^(4*d))*R^(2*d) := upperPower
      _ = _ := Nat.mul_comm _ _
  have within : K+E ≤ R :=
    (Nat.pow_le_pow_iff_left (by omega : 2*d ≠ 0)).mp cancelled
  obtain ⟨room,shift⟩ := reuse_room_and_shift_of_sum_le_replicas rPos half atLeast within
  exact transfer s C K E ε L shape room error approx witnesses (hard.mono_shift shift)

end PEqualNP.ResolutionCover.ScaledMaxPlus
