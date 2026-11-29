import MaxPolicies

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval)

variable {n r s : ℕ}

abbrev BlockPermutation (n r : ℕ) := Fin r → Equiv.Perm (Fin n)

def permutationMask (P : BlockPermutation n r) (v : Input n r) : ℝ :=
  if P v.1 v.2.1 = v.2.2 then 1 else 0

private def intersectionMask (P Q : BlockPermutation n r) (v : Input n r) : ℝ :=
  if P v.1 v.2.1 = v.2.2 ∧ Q v.1 v.2.1 = v.2.2 then 1 else 0

private def unionMask (P Q : BlockPermutation n r) (v : Input n r) : ℝ :=
  if P v.1 v.2.1 = v.2.2 ∨ Q v.1 v.2.1 = v.2.2 then 1 else 0

/-- Count the rows, across all blocks, where two assignments choose different columns. -/
def disagreementCount (P Q : BlockPermutation n r) : ℕ :=
  ∑ b : Fin r, (Finset.univ.filter fun i => P b i ≠ Q b i).card

private theorem masks_add (P Q : BlockPermutation n r) (v : Input n r) :
    permutationMask P v + permutationMask Q v =
      intersectionMask P Q v + unionMask P Q v := by
  by_cases hP : P v.1 v.2.1 = v.2.2 <;> by_cases hQ : Q v.1 v.2.1 = v.2.2 <;>
    simp [permutationMask, intersectionMask, unionMask, hP, hQ]

private theorem real_bit (p : Prop) [Decidable p] :
    (if p then (1 : ℝ) else 0) = 0 ∨ (if p then (1 : ℝ) else 0) = 1 := by
  split <;> simp

private theorem own_score (P : BlockPermutation n r) :
    score (permutationMask P) P = (r : ℝ) * n := by
  simp [score, permutationMask, nsmul_eq_mul]

private theorem union_score_le (P Q R : BlockPermutation n r) :
    score (unionMask P Q) R ≤ (r : ℝ) * n := by
  calc
    _ ≤ ∑ _ : Fin r, ∑ _ : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => ?_
      exact (real_bit (_ ∨ _)).elim (fun h => h.trans_le zero_le_one) (fun h => h.le)
    _ = _ := by simp [nsmul_eq_mul]

private theorem intersection_score_le (P Q R : BlockPermutation n r) :
    score (intersectionMask P Q) R + (disagreementCount P Q : ℝ) ≤ (r : ℝ) * n := by
  have block (b : Fin r) :
      (∑ i : Fin n, intersectionMask P Q (b, (i, R b i))) +
        ((Finset.univ.filter fun i => P b i ≠ Q b i).card : ℝ) ≤ n := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases eq : P b i = Q b i
        · simp only [eq, ne_eq, not_true_eq_false, ite_false, add_zero]
          exact (real_bit (_ ∧ _)).elim (fun h => h.trans_le zero_le_one) (fun h => h.le)
        · have absent : ¬ (P b i = R b i ∧ Q b i = R b i) :=
            fun same => eq (same.1.trans same.2.symm)
          simp [intersectionMask, eq, absent]
      _ = _ := by simp
  calc
    _ = ∑ b : Fin r, ((∑ i : Fin n, intersectionMask P Q (b, (i, R b i))) +
        ((Finset.univ.filter fun i => P b i ≠ Q b i).card : ℝ)) := by
      simp only [score, disagreementCount, Nat.cast_sum, Finset.sum_add_distrib]
    _ ≤ ∑ _ : Fin r, (n : ℝ) := Finset.sum_le_sum fun b _ => block b
    _ = _ := by simp [nsmul_eq_mul]

/-- A single maximizing choice of maximum branches can only serve permutations
that differ in at most four times the additive approximation error. -/
theorem shared_policy_disagreement (C : Circuit (Input n r) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n r (fun w => eval C w C.output) ε)
    (P Q : BlockPermutation n r) (p : MaxPolicy C)
    (hitP : policyEval C p (permutationMask P) C.output = eval C (permutationMask P) C.output)
    (hitQ : policyEval C p (permutationMask Q) C.output = eval C (permutationMask Q) C.output) :
    (disagreementCount P Q : ℝ) ≤ 4 * ε := by
  have lowP := (approx (permutationMask P) (fun _ => real_bit _)).1 P
  have lowQ := (approx (permutationMask Q) (fun _ => real_bit _)).1 Q
  rw [own_score] at lowP lowQ
  obtain ⟨RI, highI⟩ := (approx (intersectionMask P Q) (fun _ => real_bit _)).2
  obtain ⟨RU, highU⟩ := (approx (unionMask P Q) (fun _ => real_bit _)).2
  have intersection := intersection_score_le P Q RI
  have union := union_score_le P Q RU
  have belowI := policyEval_le C maxOnly p (intersectionMask P Q) C.output
  have belowU := policyEval_le C maxOnly p (unionMask P Q) C.output
  have modular := policyEval_modular C p C.output (masks_add P Q)
  rw [hitP, hitQ] at modular
  linarith only [lowP, lowQ, highI, highU, intersection, union, belowI, belowU, modular]

end PEqualNP.ResolutionCover.Assignment
