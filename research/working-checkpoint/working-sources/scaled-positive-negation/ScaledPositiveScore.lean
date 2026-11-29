import ScaledPositiveWires
import PositiveIntegerObjectives

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (perfectCNF matchingCopies copyRows satisfies_matchingCopies_iff)
open Polytope (point weightedScore selectedCoordinates)
open BinaryWeights (PositiveRelativeApproximates markedZeroProjection)
open MonotoneReal (binary)
open scoped BigOperators

variable {k c m h : ℕ} {N : Fin k → Finset (Fin c)}

private theorem score_add_one_scale {V : Type} [Fintype V] (w v : V → ℝ) (scale : ℝ) :
    weightedScore (fun t => 1+scale*w t) v = (∑ t,v t)+scale*weightedScore w v := by
  simp only [weightedScore, add_mul, one_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private theorem compact_mark_score (B : PartiteMarkedBoard (pairs N m) h) (x : Test N m → Bool)
    (b : ↥B.board → Bool) (choice : Fin k → Fin m)
    (reads : ∀ e, b (B.mark e) = fill (pairs N m) choice (signal e)) :
    weightedScore (compactMarkWeight B x) (point b) =
      (collisionPairCount N : ℝ)-((lostTests (pairs N m) x choice).card : ℝ) := by
  change weightedScore (fun t => (markedZeroProjection B.mark t).elim id (binary x)) (point b) = _
  exact zero_projected_partite_score N m B x b choice reads

private theorem compact_full_score (B : PartiteMarkedBoard (pairs N m) h) (b : ↥B.board → Bool)
    (valid : Satisfies b (perfectCNF B.board)) :
    weightedScore (compactMarkWeight B (fun _ => true)) (point b) = (collisionPairCount N : ℝ) := by
  obtain ⟨choice, reads⟩ := B.reads b valid
  simp [compact_mark_score B (fun _ => true) b choice reads, lostTests]

theorem scaled_positive_score (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (j : Fin r)
    (x : Test N m → Bool) (b : ↥(matchingCopies r B.board) → Bool)
    (valid : Satisfies b (perfectCNF (matchingCopies r B.board))) (choice : Fin k → Fin m)
    (reads : ∀ e, b (copyRows r B.board (j,B.mark e)) = fill (pairs N m) choice (signal e)) :
    weightedScore (positiveActiveWeight B r j x) (point b) =
      scaledPrefixMass (r*B.q) (collisionPairCount N) j -
        (positiveCopyScale (r*B.q) j : ℝ)*((lostTests (pairs N m) x choice).card : ℝ) := by
  let flags (i : Fin r) (t : ↥B.board) := b (copyRows r B.board (i,t))
  let loss : ℝ := ((lostTests (pairs N m) x choice).card : ℝ)
  let I : ℝ := (collisionPairCount N : ℝ)
  let scale (i : Fin r) : ℝ := (positiveCopyScale (r*B.q) i : ℝ)
  have validCopy (i : Fin r) : Satisfies (flags i) (perfectCNF B.board) :=
    (satisfies_matchingCopies_iff r B.board b).mp valid i
  have baseMass (i : Fin r) : (∑ t, point (flags i) t) = (B.q : ℝ) := by
    have selected : (selectedCoordinates (flags i)).card = B.q :=
      (card_selected_eq_of_perfect B.board (flags i) (validCopy i)).trans (B.balanced 0)
    rw [← selected]
    unfold point selectedCoordinates
    rw [← Finset.sum_filter]
    simp
  have perCopy (i : Fin r) :
      weightedScore (fun t => positiveActiveWeight B r j x (copyRows r B.board (i,t))) (point (flags i)) =
        (B.q : ℝ)+I*(if i.val ≤ j.val then scale i else 0)-(if i=j then scale j*loss else 0) := by
    by_cases before : i.val < j.val
    · have different : i ≠ j := by
        intro same
        subst i
        exact (lt_irrefl _) before
      simp only [positiveActiveWeight_at, ite_eq_left before, ite_eq_left before.le,
        ite_eq_right different, sub_zero, score_add_one_scale, baseMass]
      rw [compact_full_score B (flags i) (validCopy i)]
      change (B.q : ℝ)+scale i*I = (B.q : ℝ)+I*scale i
      ring
    · by_cases active : i = j
      · subst i
        simp only [positiveActiveWeight_at, lt_self_iff_false, eq_self, ite_false, ite_true, le_refl,
          score_add_one_scale, baseMass]
        rw [compact_mark_score B x (flags j) choice reads]
        change (B.q : ℝ)+scale j*(I-loss) = (B.q : ℝ)+I*scale j-scale j*loss
        ring
      · have later : ¬ i.val ≤ j.val := fun le => active (Fin.ext (le_antisymm le (le_of_not_gt before)))
        simp only [positiveActiveWeight_at, ite_eq_right before, ite_eq_right active,
          ite_eq_right later, mul_zero, add_zero, sub_zero, weightedScore, one_mul, baseMass]
  have allBase : (∑ _ : Fin r, (B.q : ℝ)) = ((r*B.q : ℕ) : ℝ) := by
    simp [nsmul_eq_mul]
  have activeLoss : (∑ i : Fin r, if i=j then scale j*loss else 0) = scale j*loss := by simp
  calc
    _ = ∑ i : Fin r, weightedScore (fun t => positiveActiveWeight B r j x (copyRows r B.board (i,t)))
        (point (flags i)) := by
      unfold weightedScore
      rw [← Equiv.sum_comp (copyRows r B.board), Fintype.sum_prod_type]
      rfl
    _ = ∑ i : Fin r, ((B.q : ℝ)+I*(if i.val ≤ j.val then scale i else 0)-(if i=j then scale j*loss else 0)) :=
      Finset.sum_congr rfl (fun i _ => perCopy i)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, allBase, ← Finset.mul_sum, activeLoss]
      rfl

theorem scaled_positive_color_caps_at (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (j : Fin r)
    (F : (↥(matchingCopies r B.board) → ℝ) → ℝ) (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (x : Test N m → Bool)
    (accuracy :
      (∀ b : ↥(matchingCopies r B.board) → Bool, Satisfies b (perfectCNF (matchingCopies r B.board)) →
        (1-η)*weightedScore (positiveActiveWeight B r j x) (point b) ≤ F (positiveActiveWeight B r j x)) ∧
      ∃ b : ↥(matchingCopies r B.board) → Bool, Satisfies b (perfectCNF (matchingCopies r B.board)) ∧
        F (positiveActiveWeight B r j x) ≤ (1+η)*weightedScore (positiveActiveWeight B r j x) (point b)) :
    let value := F (positiveActiveWeight B r j x)
    let mass := scaledPrefixMass (r*B.q) (collisionPairCount N) j
    (Feasible (pairs N m) x → (1-η)*mass ≤ value) ∧
    (ColorObstruction (pairs N m) c x →
      value ≤ (1+η)*(mass-(positiveCopyScale (r*B.q) j : ℝ)*CliqueValue.colorDeficit k c)) := by
  obtain ⟨lower, upper⟩ := accuracy
  constructor
  · intro yes
    obtain ⟨choice, none⟩ := feasible_lostTests_zero (pairs N m) x yes
    obtain ⟨localFlags, localValid, read⟩ := B.lifts choice
    let b : ↥(matchingCopies r B.board) → Bool := fun row => localFlags ((copyRows r B.board).symm row).2
    have copyFlag (i : Fin r) (t : ↥B.board) : b (copyRows r B.board (i,t)) = localFlags t := by simp [b]
    have valid : Satisfies b (perfectCNF (matchingCopies r B.board)) :=
      (satisfies_matchingCopies_iff r B.board b).mpr (fun i => by simpa only [copyFlag] using localValid)
    have score := scaled_positive_score B r j x b valid choice (fun e => (copyFlag j (B.mark e)).trans (read e))
    simpa only [score, none, Nat.cast_zero, mul_zero, sub_zero] using lower b valid
  · intro no
    obtain ⟨b, valid, bounded⟩ := upper
    have validActive := (satisfies_matchingCopies_iff r B.board b).mp valid j
    obtain ⟨choice, reads⟩ := B.reads _ validActive
    rw [scaled_positive_score B r j x b valid choice reads] at bounded
    have loss := color_lostTests_lower (pairs N m) x choice no cPos
    have lossScaled := mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg (positiveCopyScale (r*B.q) j))
    exact bounded.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left lossScaled _) (by linarith only [etaNonneg]))

theorem scaled_positive_color_caps (B : PartiteMarkedBoard (pairs N m) h) (r : ℕ) (j : Fin r)
    (limit : ℕ) (top : 1+(r*B.q)*2^r ≤ limit) (F : (↥(matchingCopies r B.board) → ℝ) → ℝ)
    (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (approx : PositiveRelativeApproximates (matchingCopies r B.board) limit F η) (x : Test N m → Bool) :
    let value := F (positiveActiveWeight B r j x)
    let mass := scaledPrefixMass (r*B.q) (collisionPairCount N) j
    (Feasible (pairs N m) x → (1-η)*mass ≤ value) ∧
    (ColorObstruction (pairs N m) c x →
      value ≤ (1+η)*(mass-(positiveCopyScale (r*B.q) j : ℝ)*CliqueValue.colorDeficit k c)) :=
  scaled_positive_color_caps_at B r j F η etaNonneg cPos x
    (approx _ (positiveActiveWeight_legal B r j x limit top))

end PEqualNP.SparsePartite.Collision
