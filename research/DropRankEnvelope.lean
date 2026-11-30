import DropRankNearFischer
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace PEqualNP.ResolutionCover.SliceComparator

private def wordBudgetExpr {R : Type*} [Semiring R] (n g : R) : R :=
  let gates := n * (6*n + 2*g + 3) + 4
  let vars := n + 2*n*n + gates
  let clauses := 3*gates + 1
  2*clauses + (4 + 2*vars) * (3*clauses) + n * (6 + 2*n)

private def gateBudgetExpr {R : Type*} [Semiring R] (n m pred g h : R) : R :=
  let band (d : ℕ) (t : R) := (n+1)^d * ((n+2)^3 + 2*(t + (d : R) + 2))
  let weightTest := (n+1) * ((n+1)*6) + ((n+1)*2 + 1)
  let satThreshold := 2*weightTest + g + 3 + h + 1
  let satGuard := 2*satThreshold + g + 2
  (pred * band 0 (g+1) + m * band 0 g + 4*pred + 2*m) +
    (pred * band 2 satThreshold + m * band 2 satGuard + 4*pred + 2*m)

/-- Replace both rank multiplicities by the polynomial `X + 1`. -/
noncomputable def dropRankGatePolynomial (p q : Polynomial ℕ) : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  gateBudgetExpr x (x+1) (x+1) p (2*q.comp (wordBudgetExpr x p) + 3)

theorem dropRankGateBudget_le (p q : Polynomial ℕ) (n : ℕ) :
    nearFischerGateBudget n (2^n.log2) (p.eval n) +
      saturatedNegationGateBudget n (2^n.log2) (p.eval n)
        (2*q.eval (dropKSATWordBudget n (p.eval n)) + 3) ≤
      (dropRankGatePolynomial p q).eval n := by
  let M : ℕ := 2^n.log2
  have m_le : M ≤ n+1 := by
    by_cases nz : n = 0
    · simp [M, nz]
    · exact (Nat.log2_self_le nz).trans (Nat.le_succ n)
  have pred_le : M-1 ≤ n+1 := (Nat.sub_le M 1).trans m_le
  let h := 2*q.eval (dropKSATWordBudget n (p.eval n)) + 3
  change gateBudgetExpr n M (M-1) (p.eval n) h ≤ _
  calc
    _ ≤ gateBudgetExpr n (n+1) (n+1) (p.eval n) h := by
      dsimp only [gateBudgetExpr]
      gcongr
    _ = (dropRankGatePolynomial p q).eval n := by
      simp [dropRankGatePolynomial, gateBudgetExpr, h, dropKSATWordBudget, wordBudgetExpr]

end PEqualNP.ResolutionCover.SliceComparator
