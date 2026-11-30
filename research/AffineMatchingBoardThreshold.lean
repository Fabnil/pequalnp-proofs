import MatchingSwitchAffineBoards
import IntegralMatchingCoverWeights
import BalancedMinPlusBooleanLift

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.Outside.L_meta_61145 (Switch)
open PEqualNP.ProofComplexity (Satisfies)
open ConnectedGap (FixedCoverExtension)
open PerfectCover (Triple occurrenceBoard perfectCNF)
open Polytope (matchingPolytope point weightedScore)
open scoped BigOperators

/-- A cover of score at most a given threshold exists exactly when one of
the perfect matching vertices of the affine source has score at most that
threshold. -/
theorem affine_matching_threshold_iff {m : ℕ} {B : Finset Triple}
    (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ))
    (image : A '' PerfectMatchingPolytope m = matchingPolytope B)
    (lifts : ∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b)
    (w : ↥B → ℝ) (k : ℝ) :
    (∃ b, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) ≤ k) ↔
      ∃ x, PerfectFlag x ∧ weightedScore w (A (point x)) ≤ k := by
  classical
  constructor
  · rintro ⟨b, fit, low⟩
    have member : point b ∈ matchingPolytope B :=
      subset_convexHull ℝ _ ⟨b,fit,rfl⟩
    rw [← image] at member
    obtain ⟨z, hz, hzImage⟩ := member
    by_contra! none
    let L : (↥B → ℝ) →ₗ[ℝ] ℝ := ∑ t, w t • LinearMap.proj t
    have eval (y : ↥B → ℝ) : L y = weightedScore w y := by
      simp [L, weightedScore, LinearMap.sum_apply]
    let objective := L.toAffineMap.comp A
    have convex : Convex ℝ (objective ⁻¹' Set.Ioi k) :=
      (convex_Ioi k).affine_preimage objective
    have subset : Set.range (fun x : {x : Edge (m+1) → Bool // PerfectFlag x} =>
        point x.val) ⊆ objective ⁻¹' Set.Ioi k := by
      rintro _ ⟨x,rfl⟩
      change k < L (A (point x.val))
      rw [eval]
      exact none x.val x.property
    have above := convexHull_min subset convex hz
    change k < L (A z) at above
    rw [eval, hzImage] at above
    exact (not_lt_of_ge low) above
  · rintro ⟨x, perfect, low⟩
    obtain ⟨b, fit, maps⟩ := lifts x perfect
    exact ⟨b, fit, maps ▸ low⟩

/-- The input-dependent offset after pulling a board objective back to
ordinary perfect matching. -/
def boardMatchingOffset {B : Finset Triple} (bias w : ↥B → ℤ) : ℤ :=
  ∑ t, w t * bias t

/-- The input-dependent, signed integer edge weights of the pulled-back
perfect matching objective. -/
def boardMatchingWeights {m : ℕ} {B : Finset Triple}
    (coefficient : ↥B → Edge (m+1) → ℤ) (w : ↥B → ℤ) (e : Edge (m+1)) : ℤ :=
  ∑ t, w t * coefficient t e

def integerMatchingScore {m : ℕ} (w : Edge (m+1) → ℤ) (x : Edge (m+1) → Bool) : ℤ :=
  ∑ e, if x e then w e else 0

theorem weightedScore_eq_integer_pullback {m : ℕ} {B : Finset Triple}
    (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ))
    {bias : ↥B → ℤ} {coefficient : ↥B → Edge (m+1) → ℤ}
    (expansion : ∀ z t, A z t = (bias t : ℝ) + ∑ e, (coefficient t e : ℝ) * z e)
    (w : ↥B → ℤ) (x : Edge (m+1) → Bool) :
    weightedScore (fun t => (w t : ℝ)) (A (point x)) =
      (boardMatchingOffset bias w : ℝ) + (integerMatchingScore (boardMatchingWeights coefficient w) x : ℝ) := by
  classical
  simp only [weightedScore, boardMatchingOffset, integerMatchingScore, boardMatchingWeights,
    Int.cast_sum, Int.cast_mul]
  simp_rw [expansion, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  cases value : x e <;> simp [point, value, Int.cast_sum, Int.cast_mul]

private theorem natAbs_sum_le {I : Type} (S : Finset I) (f : I → ℤ) :
    (∑ i ∈ S, f i).natAbs ≤ ∑ i ∈ S, (f i).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- When the row coefficients are polynomially bounded, the integer
instance and the arithmetic that produces it have polynomial bit size. -/
theorem boardMatchingWeights_bound {m : ℕ} {B : Finset Triple}
    {coefficient : ↥B → Edge (m+1) → ℤ} {w : ↥B → ℤ} {M W : ℕ}
    (coeffBound : ∀ t e, (coefficient t e).natAbs ≤ M) (costBound : ∀ t, (w t).natAbs ≤ W)
    (e : Edge (m+1)) :
    (boardMatchingWeights coefficient w e).natAbs ≤ B.card * (W*M) := by
  classical
  unfold boardMatchingWeights
  calc
    _ ≤ ∑ t : ↥B, (w t * coefficient t e).natAbs := natAbs_sum_le _ _
    _ ≤ ∑ _t : ↥B, W*M := Finset.sum_le_sum fun t _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (costBound t) (coeffBound t e)
    _ = _ := by simp

theorem boardMatchingOffset_bound {B : Finset Triple} {bias w : ↥B → ℤ} {W : ℕ}
    (biasBound : ∀ t, bias t = 0 ∨ bias t = 1) (costBound : ∀ t, (w t).natAbs ≤ W) :
    (boardMatchingOffset bias w).natAbs ≤ B.card * W := by
  classical
  unfold boardMatchingOffset
  calc
    _ ≤ ∑ t : ↥B, (w t * bias t).natAbs := natAbs_sum_le _ _
    _ ≤ ∑ _t : ↥B, W := Finset.sum_le_sum fun t _ => by
      rcases biasBound t with h | h
      · simp [h]
      · simpa only [h, mul_one] using costBound t
    _ = _ := by simp

/-- Reduce any integer threshold on a board's objective to one weighted
perfect matching comparison. This applies to all binary assignments of
row costs, including zero-cost tests for arbitrary row deletions. -/
theorem integer_board_matching_threshold_iff {m : ℕ} {B : Finset Triple}
    (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ))
    (image : A '' PerfectMatchingPolytope m = matchingPolytope B)
    (lifts : ∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b)
    {bias : ↥B → ℤ} {coefficient : ↥B → Edge (m+1) → ℤ}
    (expansion : ∀ z t, A z t = (bias t : ℝ) + ∑ e, (coefficient t e : ℝ) * z e)
    (w : ↥B → ℤ) (k : ℤ) :
    (∃ b, Satisfies b (perfectCNF B) ∧ weightedScore (fun t => (w t : ℝ)) (point b) ≤ (k:ℝ)) ↔
      ∃ x, PerfectFlag x ∧
        integerMatchingScore (boardMatchingWeights coefficient w) x ≤ k - boardMatchingOffset bias w := by
  rw [affine_matching_threshold_iff A image lifts]
  apply exists_congr
  intro x
  rw [weightedScore_eq_integer_pullback A expansion, ← Int.cast_add, Int.cast_le]
  apply and_congr_right
  intro _
  omega

/-- Row deletion is the zero threshold with a charge on each deleted row. -/
theorem row_deletion_iff_perfect_matching {m : ℕ} {B : Finset Triple}
    (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ))
    (image : A '' PerfectMatchingPolytope m = matchingPolytope B)
    (lifts : ∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b)
    {bias : ↥B → ℤ} {coefficient : ↥B → Edge (m+1) → ℤ}
    (expansion : ∀ z t, A z t = (bias t : ℝ) + ∑ e, (coefficient t e : ℝ) * z e)
    (allow : ↥B → Bool) :
    let w (t : ↥B) : ℤ := if allow t then 0 else 1
    (∃ b, Satisfies b (perfectCNF B) ∧ ∀ t, b t = true → allow t = true) ↔
      ∃ x, PerfectFlag x ∧ integerMatchingScore (boardMatchingWeights coefficient w) x ≤
        0 - boardMatchingOffset bias w := by
  classical
  intro w
  rw [← integer_board_matching_threshold_iff A image lifts expansion w]
  norm_num only [Int.cast_zero]
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  constructor
  · intro keep
    have zero (t : ↥B) : (w t : ℝ) * point b t = 0 := by
      cases value : b t with
      | false => simp [point,value]
      | true => simp [w,keep t value]
    simp only [weightedScore, zero, Finset.sum_const_zero, le_refl]
  · intro low t picked
    cases allowed : allow t with
    | true => rfl
    | false =>
      have nonneg (u : ↥B) : 0 ≤ (w u : ℝ) * point b u := by
        cases hu : allow u <;> cases hb : b u <;> simp [w,point,hu,hb]
      have term : (w t : ℝ) * point b t = 1 := by simp [w,point,allowed,picked]
      have leSum : (w t : ℝ) * point b t ≤ weightedScore (fun u => (w u : ℝ)) (point b) :=
        Finset.single_le_sum (fun u _ => nonneg u) (Finset.mem_univ t)
      linarith

/-- The exact upper compiler's threshold predicates on the full Boolean
cube are instances of the integer matching comparison. -/
theorem boardThresholdBit_iff_perfect_matching {m : ℕ} {B : Finset Triple}
    (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ))
    (image : A '' PerfectMatchingPolytope m = matchingPolytope B)
    (lifts : ∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b)
    {bias : ↥B → ℤ} {coefficient : ↥B → Edge (m+1) → ℤ}
    (expansion : ∀ z t, A z t = (bias t : ℝ) + ∑ e, (coefficient t e : ℝ) * z e)
    (X : Fin (Fintype.card ↥B) → Bool) (k : ℕ) :
    let w (t : ↥B) : ℤ := -(if X (Fintype.equivFin ↥B t) then 2 else 1)
    RationalSimulation.boardThresholdBit B k X = true ↔
      ∃ x, PerfectFlag x ∧ integerMatchingScore (boardMatchingWeights coefficient w) x ≤
        -((k+1 : ℕ) : ℤ) - boardMatchingOffset bias w := by
  classical
  intro w
  rw [← integer_board_matching_threshold_iff A image lifts expansion w, RationalSimulation.boardThresholdBit,
    decide_eq_true_eq]
  apply exists_congr
  intro b
  have negative : weightedScore (fun t => (w t : ℝ)) (point b) =
      -(RationalSimulation.ThresholdCNF.boardScore B (fun t => X (Fintype.equivFin ↥B t)) b : ℝ) := by
    rw [RationalSimulation.ThresholdCNF.boardScore_cast, weightedScore, weightedScore,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    cases value : X (Fintype.equivFin ↥B t) <;> norm_num [w, value]
  rw [negative, Int.cast_neg, Int.cast_natCast, neg_le_neg_iff]
  exact and_congr_right fun _ => by exact_mod_cast Iff.rfl

/-- This is the affine lift used when a fixed cover is appended to the
occurrence board. Its integral coefficients follow the existing raw-flag
and switch-coordinate calculation. -/
theorem matching_extended_affine_objective (m : ℕ) (even : Even (m+1))
    {h s : ℕ} (hs : 0 < s) (S : Switch h s) {B : Finset Triple}
    (extension : FixedCoverExtension (occurrenceBoard hs S (formula m)) B) :
    let A := extension.flagAffine.comp (matchingOccurrenceAffine m hs S)
    A '' PerfectMatchingPolytope m = matchingPolytope B ∧
    (∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b) ∧
    ∃ (bias : ↥B → ℤ) (coefficient : ↥B → Edge (m+1) → ℤ),
      (∀ t, bias t = 0 ∨ bias t = 1) ∧
      (∀ t e, (coefficient t e).natAbs ≤ PEqualNP.SparseDegree.count ∅ (formula m)+1) ∧
      ∀ z t, A z t = (bias t : ℝ) + ∑ e, (coefficient t e : ℝ) * z e := by
  intro A
  refine ⟨?_, ?_, matching_extended_affine_integral m hs S extension⟩
  · calc
      _ = extension.flagAffine '' (matchingOccurrenceAffine m hs S '' PerfectMatchingPolytope m) :=
        (Set.image_image extension.flagAffine (matchingOccurrenceAffine m hs S) _).symm
      _ = extension.flagAffine '' matchingPolytope (occurrenceBoard hs S (formula m)) :=
        congrArg (Set.image extension.flagAffine) (matchingOccurrenceAffine_image m even hs S)
      _ = _ := extension.flagAffine_image_matchingPolytope
  · intro x hx
    obtain ⟨b, fit, maps⟩ := matchingOccurrenceAffine_lifts m hs S x hx
    refine ⟨extension.extend b, extension.extend_satisfies fit, ?_⟩
    change extension.flagAffine (matchingOccurrenceAffine m hs S (point x)) = _
    rw [maps]
    exact extension.flagAffine_apply_point b

end PEqualNP.ResolutionCover.MatchingStarCNF
