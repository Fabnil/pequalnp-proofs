import Mathlib

namespace PEqualNP.Research.VerifiedQueryPolynomial

open scoped BigOperators

inductive Protocol (Query Row Column : Type*) where
  | abort
  | report (witness : Row → Column)
  | ask (query : Query) (no yes : Protocol Query Row Column)

variable {Query Row Column : Type*} [Fintype Row]

def Protocol.run (read : Query → Bool) :
    Protocol Query Row Column → Option (Row → Column)
  | .abort => none
  | .report witness => some witness
  | .ask query no yes => if read query then yes.run read else no.run read

def Protocol.cost (weight : Query → ℕ) : Protocol Query Row Column → ℕ
  | .abort | .report _ => 0
  | .ask query no yes => weight query + max (no.cost weight) (yes.cost weight)

noncomputable def verified (query : Query → MvPolynomial (Row × Column) ℝ) :
    Protocol Query Row Column → MvPolynomial (Row × Column) ℝ
  | .abort => 0
  | .report witness => ∏ row, MvPolynomial.X (row, witness row)
  | .ask address no yes => (1 - query address) * verified query no +
      query address * verified query yes

noncomputable def checkedValue (table : Row × Column → ℝ) :
    Option (Row → Column) → ℝ
  | none => 0
  | some witness => ∏ row, table (row, witness row)

/-- Evaluating the verified-query polynomial follows the actual path for Boolean answers. -/
theorem verified_eval_of_boolean (query : Query → MvPolynomial (Row × Column) ℝ)
    (table : Row × Column → ℝ) (read : Query → Bool)
    (answers : ∀ addr, MvPolynomial.eval table (query addr) = if read addr then 1 else 0)
    (protocol : Protocol Query Row Column) :
    MvPolynomial.eval table (verified query protocol) =
      checkedValue table (protocol.run read) := by
  induction protocol with
  | abort => simp [verified, Protocol.run, checkedValue]
  | report witness => simp [verified, Protocol.run, checkedValue]
  | ask addr no yes ihNo ihYes =>
      cases h : read addr <;>
        simp [verified, Protocol.run, answers, h, ihNo, ihYes]

/-- Verification annihilates all empty-row inputs even when query answers are arbitrary. -/
theorem verified_eval_zero_of_empty_row (query : Query → MvPolynomial (Row × Column) ℝ)
    (table : Row × Column → ℝ) (row : Row) (empty : ∀ col, table (row, col) = 0)
    (protocol : Protocol Query Row Column) :
    MvPolynomial.eval table (verified query protocol) = 0 := by
  induction protocol with
  | abort => simp [verified]
  | report witness =>
      simp only [verified, map_prod, MvPolynomial.eval_X]
      exact Finset.prod_eq_zero (Finset.mem_univ row) (empty (witness row))
  | ask _ _ _ ihNo ihYes => simp [verified, ihNo, ihYes]

/-- The compiled degree charges the queries on one path and the reported witness cells. -/
theorem verified_totalDegree_le (query : Query → MvPolynomial (Row × Column) ℝ)
    (weight : Query → ℕ) (bound : ∀ addr, (query addr).totalDegree ≤ weight addr)
    (protocol : Protocol Query Row Column) :
    (verified query protocol).totalDegree ≤ Fintype.card Row + protocol.cost weight := by
  induction protocol with
  | abort => simp [verified, Protocol.cost]
  | report witness =>
      simpa [verified, Protocol.cost, MvPolynomial.totalDegree_X] using
        (MvPolynomial.totalDegree_finsetProd Finset.univ
          (fun row : Row => (MvPolynomial.X (row, witness row) :
            MvPolynomial (Row × Column) ℝ)))
  | ask addr no yes ihNo ihYes =>
      have complement : (1 - query addr).totalDegree ≤ weight addr := by
        exact (MvPolynomial.totalDegree_sub _ _).trans (by simpa using bound addr)
      simp only [verified, Protocol.cost]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have noMax := le_max_left (no.cost weight) (yes.cost weight)
        omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have yesMax := le_max_right (no.cost weight) (yes.cost weight)
        have queryBound := bound addr
        omega

end PEqualNP.Research.VerifiedQueryPolynomial

#print axioms PEqualNP.Research.VerifiedQueryPolynomial.verified_eval_of_boolean
#print axioms PEqualNP.Research.VerifiedQueryPolynomial.verified_eval_zero_of_empty_row
#print axioms PEqualNP.Research.VerifiedQueryPolynomial.verified_totalDegree_le
