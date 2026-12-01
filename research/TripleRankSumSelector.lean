import EndpointPivotMean

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {m p s t : ℕ} {V W : PairVerifier m}

private theorem tripleMeanProbeRank (R : Fin 3 → PivotInput m p → ℕ) (X : PivotInput m p) :
    meanProbeRank R (fun _ => (1/3 : ℝ)) X =
      (1/3 : ℝ)*((∑ j, R j X : ℕ) : ℝ) := by
  simp only [meanProbeRank, Nat.cast_sum, Finset.mul_sum]

/-- On conflict-free inputs with a witness on either side, the three
transcript ranks at the same pivot recover the accepted side. -/
theorem checkpoint_triple_rank_sum_selector (positive : 0 < m)
    (shape : 6*m+p+1 = 6*(2^t-1))
    (D : Fin 3 → Circuit) (fit : ∀ j, Admissible (6*m+p) s (D j))
    (limit : ∀ j, notCount (D j) ≤ t)
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W (fun j X => (D j).eval (input X)) (fun _ => (1/3 : ℝ)) X ≤ 1/3)
    (perfect : checkpointPointError (p:=p) V W (fun j X => (D j).eval (input X))
      (fun _ => (1/3 : ℝ)) (fun _ => false) = 0) :
    SeparatesConflictFree V W (fun z => decide (
      (3*m+1)/2 < ∑ j, notTranscriptRank (6*m+p) (D j) (pivotWord p z))) := by
  let K := 2^t-1
  let M := 3*K
  let R (j : Fin 3) := notTranscriptRank (6*m+p) (D j)
  let q := (3*m+1)/2
  have padded : 6*m+p+1 = 2*M := by dsimp [M,K]; omega
  have Kpos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have third : (K : ℝ)/(M : ℝ) = 1/3 := by
    push_cast [M]
    field_simp
  have cap (j : Fin 3) (X : PivotInput m p) : R j X ≤ K := by
    have bound := (notTranscriptRank_lt (D j) X).trans_le
      (Nat.pow_le_pow_right (by decide) (limit j))
    change R j X < 2^t at bound
    omega
  have total : (∑ _ : Fin 3, (1/3 : ℝ)) = 1 := by
    norm_num [Finset.sum_const,nsmul_eq_mul]
  obtain ⟨positiveBound,negativeBound⟩ := checkpoint_capacity_mean_bounds K positive padded
    (fun j X => (D j).eval (input X)) R
    (fun j => (notTranscriptRank_order (D j) (fit j)).1)
    (fun j => (notTranscriptRank_order (D j) (fit j)).2) cap
    (fun _ => (1/3 : ℝ)) (by intro; positivity) total (1/3)
    (by rw [third]; norm_num) error (by rw [perfect,third,sub_self])
  constructor
  · intro z u free accepted
    have lower := positiveBound z free ⟨u,accepted⟩
    rw [tripleMeanProbeRank,third] at lower
    have strict : (q : ℝ) < ((∑ j, R j (pivotWord p z) : ℕ) : ℝ) := by linarith
    exact decide_eq_true (by exact_mod_cast strict)
  · intro z v free accepted
    have upper := negativeBound z free ⟨v,accepted⟩
    rw [tripleMeanProbeRank,third] at upper
    have bound : ((∑ j, R j (pivotWord p z) : ℕ) : ℝ) ≤ (q : ℝ) := by linarith
    exact decide_eq_false (not_lt_of_ge (by exact_mod_cast bound))

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
