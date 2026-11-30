import SwitchCopyPowerBudget

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open BalancedSlice (ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open CorrelationTrace (Pair)
open PerfectCover (Triple perfectCNF)
open Polytope (averageRead matchingPolytope correlationPolytope)

/-- Size parameters for the switch boards used with logarithmic budgets. -/
theorem switch_copy_log_parameters (m d : ℕ) (five : 5 ≤ m) :
    let n := m^(d+1)
    let r := 2773*m^d+8+(d+1)*(m.log2+1)
    5 ≤ n ∧ 0 < r ∧ 22184*n*n ≤ 2^(2*r) ∧ 2773*m^d ≤ r := by
  let n := m^(d+1)
  let b := (d+1)*(m.log2+1)
  let r := 2773*m^d+8+b
  have mPos : 0 < m := by omega
  have nFive : 5 ≤ n := five.trans (by
    dsimp [n]
    simpa only [pow_one] using Nat.pow_le_pow_right mPos (by omega : 1≤d+1))
  have rPos : 0 < r := by dsimp [r]; positivity
  have cover : n ≤ 2^b := by
    dsimp [n,b]
    rw [Nat.mul_comm (d+1) (m.log2+1), pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_log2_self.le) _
  have rGirth : 8+b ≤ r := by dsimp [r]; omega
  exact ⟨nFive,rPos,switch_copy_girth_size cover rGirth,by omega⟩

/-- A logarithmic budget makes the error at most the number of copies. -/
theorem switch_copy_log_budget_within {m d T s J : ℕ} (mPos : 0 < m) (dPos : 0 < d)
    (logLarge : 2773*m^d ≤ T.log2) (upper : T ≤ 2773*m^(d+1)*m^(d+1)*s)
    (budget : J^d * T.log2^(2*(d+1)) ≤ T^d) : J ≤ s := by
  let n := m^(d+1)
  have power : n^(2*d)=(m^d)^(2*(d+1)) := by
    dsimp [n]
    rw [← pow_mul,← pow_mul, show (d+1)*(2*d)=d*(2*(d+1)) by ring]
  have logFactor : 2773^d*n^(2*d) ≤ T.log2^(2*(d+1)) := calc
    _ = 2773^d*(m^d)^(2*(d+1)) := by rw [power]
    _ ≤ 2773^(2*(d+1))*(m^d)^(2*(d+1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (2773*m^d)^(2*(d+1)) := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left logLarge _
  have upperPower : T^d ≤ (2773^d*n^(2*d))*s^d := calc
    _ ≤ (2773*n*n*s)^d := Nat.pow_le_pow_left upper _
    _ = _ := by rw [mul_pow,mul_pow,mul_pow,show 2*d=d+d by omega,pow_add]; ring
  have factorPos : 0 < 2773^d*n^(2*d) := by positivity
  have powerBudget : J^d ≤ s^d := by
    apply Nat.le_of_mul_le_mul_right _ factorPos
    calc
      _ ≤ J^d*T.log2^(2*(d+1)) := Nat.mul_le_mul_left _ logFactor
      _ ≤ T^d := budget
      _ ≤ (2773^d*n^(2*d))*s^d := upperPower
      _ = _ := Nat.mul_comm _ _
  exact (Nat.pow_le_pow_iff_left dPos.ne').mp powerBudget

/-- Switch copies give a budget of order `T / (log T)^(2+2/d)` with
correlation dimension `m^(d+1)` and `log T` of order `m^d`. -/
theorem matching_switch_copy_log_budget (m d : ℕ) (five : 5 ≤ m) (dPos : 0 < d) :
    let n := m^(d+1)
    let r := 2773*m^d+8+(d+1)*(m.log2+1)
    ∃ (s : ℕ) (B : Finset Triple) (q : ℕ) (tap : Pair n × Fin s → ↥B),
      r ≤ B.card.log2 ∧ B.card ≤ 22184*n*n*2^(2*r) ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧ 3 ≤ q ∧ B.card=2*q ∧
      (∀ i : Fin 3, (B.image (fun row => row i)).card=q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ averageRead tap '' matchingPolytope B=correlationPolytope n ∧
      ∀ k (C : Circuit ↥B k) (K E : ℕ) (ε L : ℝ), SharedMinusUnit C → ε ≤ (E:ℝ) →
        ApproximatesBalanced B (fun w => eval C w C.output) ε → MinusProbeWitnesses C K →
        (K+E)^d * B.card.log2^(2*(d+1)) ≤ B.card^d → CorrelationRelaxationBound n 78 L →
          L ≤ ((2*C.maximumGates.card+2*(n*n)+3 : ℕ):ℝ) := by
  let n := m^(d+1)
  let r := 2773*m^d+8+(d+1)*(m.log2+1)
  obtain ⟨nFive,rPos,sizeGirth,logParam⟩ := switch_copy_log_parameters m d five
  have nPos : 0 < n := by omega
  obtain ⟨s,B,q,tap,sLower,sUpper,lower,upper,connected,girth,qLarge,half,banks,degree,possible,
    injective,projects,transfer⟩ :=
    matching_switch_copy_bound n r nFive rPos sizeGirth
  have atLeast : s ≤ B.card := by
    have positive : 1 ≤ n*n := Nat.succ_le_of_lt (Nat.mul_pos nPos nPos)
    exact (by simpa only [one_mul] using Nat.mul_le_mul_right s positive : s ≤ n*n*s).trans lower
  have logLower : r ≤ B.card.log2 := (Nat.le_log2 (by omega : B.card≠0)).mpr (sLower.trans atLeast)
  have cap : B.card ≤ 22184*n*n*2^(2*r) := calc
    _ ≤ 2773*n*n*(8*2^(2*r)) := upper.trans (Nat.mul_le_mul_left _ sUpper)
    _ = _ := by ring
  refine ⟨s,B,q,tap,logLower,cap,connected,girth,qLarge,half,banks,degree,possible,injective,projects,?_⟩
  intro k C K E ε L shape error approx witnesses budget hard
  exact transfer k C K E ε L shape error approx witnesses
    (switch_copy_log_budget_within (by omega) dPos (logParam.trans logLower) upper budget) hard

end PEqualNP.ResolutionCover.ScaledMaxPlus
