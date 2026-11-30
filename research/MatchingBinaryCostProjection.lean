import MatchingSwitchAffineBoards

namespace PEqualNP.ResolutionCover.Polytope

/-- A convex combination of indicators supported on allowed coordinates has a
generator supported there. A single term of positive weight works at every
forbidden coordinate, since all summands are nonnegative. -/
theorem exists_point_supported_of_convexHull {I : Type} {S : Set (I → Bool)}
    (allowed : I → Bool) {x : I → ℝ} (member : x ∈ convexHull ℝ (point '' S))
    (forbidden : ∀ i, allowed i = false → x i = 0) :
    ∃ b ∈ S, ∀ i, b i = true → allowed i = true := by
  classical
  obtain ⟨J, inst, weight, vertices, nonneg, total, within, center⟩ :=
    mem_convexHull_iff_exists_fintype.mp member
  obtain ⟨j, _, positive⟩ := (Finset.sum_pos_iff_of_nonneg (fun k _ => nonneg k)).mp
    (show 0 < ∑ k, weight k by rw [total]; exact zero_lt_one)
  obtain ⟨b, fit, value⟩ := within j
  refine ⟨b, fit, fun i marked => ?_⟩
  cases bit : allowed i with
  | true => rfl
  | false =>
    have termsNonneg (k : J) : 0 ≤ weight k * vertices k i := by
      obtain ⟨c, _, value⟩ := within k
      rw [← value]
      exact mul_nonneg (nonneg k) (by cases h : c i <;> simp [point, h])
    have zero : (∑ k, weight k * vertices k i) = 0 := by
      have atCoord := congrFun center i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, forbidden i bit] using atCoord
    have termZero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => termsNonneg k)).mp
      zero j (Finset.mem_univ j)
    have bc : vertices j i = 0 := (mul_eq_zero.mp termZero).resolve_left positive.ne'
    rw [← value] at bc
    simp [point, marked] at bc

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point matchingPolytope readCoordinates exists_point_supported_of_convexHull)

/-- The row carrying an edge reads its input bit. All other rows stay allowed. -/
noncomputable def matchingWires {B : Finset Triple} {m : ℕ} (tap : Edge (m+1) ↪ ↥B)
    (t : ↥B) : Bool ⊕ Fin (Fintype.card (Edge (m+1))) := by
  classical
  exact if h : ∃ e, tap e = t then .inr (Fintype.equivFin (Edge (m+1)) (Classical.choose h))
    else .inl true

@[simp] theorem matchingWires_at_tap {B : Finset Triple} {m : ℕ} (tap : Edge (m+1) ↪ ↥B)
    (e : Edge (m+1)) : matchingWires tap (tap e) = .inr (Fintype.equivFin (Edge (m+1)) e) := by
  classical
  have hit : ∃ f, tap f = tap e := ⟨e, rfl⟩
  unfold matchingWires
  rw [dite_eq_left hit, tap.injective (Classical.choose_spec hit)]

private theorem perfectMatchingPolytope_eq_convexHull_image (m : ℕ) :
    PerfectMatchingPolytope m = convexHull ℝ (point '' {x | PerfectFlag x}) := by
  unfold PerfectMatchingPolytope
  congr 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.val, b.property, rfl⟩
  · rintro ⟨b, fit, rfl⟩
    exact ⟨⟨b, fit⟩, rfl⟩

private theorem point_eq_zero_of_disallowed {I : Type} {b allowed : I → Bool}
    (respects : ∀ i, b i = true → allowed i = true) (i : I) (off : allowed i = false) :
    point b i = 0 := by
  cases chosen : b i with
  | false => simp [point, chosen]
  | true =>
    have bad := respects i chosen
    simp [off] at bad

/-- An exact coordinate projection transfers the decision problem on any
subgraph of the complete graph to restricted perfect covers of the board. -/
theorem matching_cover_allowed_iff {B : Finset Triple} {m : ℕ} (tap : Edge (m+1) ↪ ↥B)
    (projects : readCoordinates tap '' matchingPolytope B = PerfectMatchingPolytope m)
    (X : Fin (Fintype.card (Edge (m+1))) → Bool) :
    (∃ b : ↥B → Bool, Satisfies b (perfectCNF B) ∧
      ∀ t, b t = true → (matchingWires tap t).elim id X = true) ↔
    ∃ x : Edge (m+1) → Bool, PerfectFlag x ∧
      ∀ e, x e = true → X (Fintype.equivFin (Edge (m+1)) e) = true := by
  classical
  let edgeAllowed (e : Edge (m+1)) := X (Fintype.equivFin (Edge (m+1)) e)
  let rowAllowed (t : ↥B) := (matchingWires tap t).elim id X
  have rowAtTap (e : Edge (m+1)) : rowAllowed (tap e) = edgeAllowed e := by
    simp [rowAllowed, edgeAllowed]
  have image := projects.trans (perfectMatchingPolytope_eq_convexHull_image m)
  constructor
  · rintro ⟨b, fit, respects⟩
    have boardPoint : point b ∈ matchingPolytope B :=
      subset_convexHull ℝ _ ⟨b, fit, rfl⟩
    have edgePoint : readCoordinates tap (point b) ∈ convexHull ℝ (point '' {x | PerfectFlag x}) := by
      rw [← image]
      exact ⟨point b, boardPoint, rfl⟩
    apply exists_point_supported_of_convexHull edgeAllowed edgePoint
    intro e off
    change point b (tap e) = 0
    exact point_eq_zero_of_disallowed respects (tap e) ((rowAtTap e).trans off)
  · rintro ⟨x, fit, respects⟩
    have edgePoint : point x ∈ readCoordinates tap '' matchingPolytope B := by
      rw [image]
      exact subset_convexHull ℝ _ ⟨x, fit, rfl⟩
    obtain ⟨z, boardPoint, reads⟩ := edgePoint
    change z ∈ convexHull ℝ (point '' {b | Satisfies b (perfectCNF B)}) at boardPoint
    apply exists_point_supported_of_convexHull rowAllowed boardPoint
    intro t off
    by_cases hit : ∃ e, tap e = t
    · obtain ⟨e, rfl⟩ := hit
      calc
        z (tap e) = point x e := congrFun reads e
        _ = 0 := point_eq_zero_of_disallowed respects e ((rowAtTap e).symm.trans off)
    · have untapped : matchingWires tap t = .inl true := by
        unfold matchingWires
        rw [dite_eq_right hit]
      simp [rowAllowed, untapped] at off

end PEqualNP.ResolutionCover.MatchingStarCNF
