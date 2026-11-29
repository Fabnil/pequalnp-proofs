import PerfectCoverTropicalOptimization

/-!
# Linear relaxation lower bounds from ternary matching queries

The correlation rectangle argument needs the prescribed vertices and valid
inequalities. It therefore applies to a set between the correlation polytope
and the intersection of those halfspaces.

On the sparse balanced perfect 3DM boards, assign weight two to read diagonal
coordinates, zero to read off-diagonal coordinates, and one elsewhere. On the
slice of the common matching cardinality, the upper bounds on these objectives
give the correlation inequalities after coordinate projection. Adding the
slice keeps the number of inequalities.

Matching indicators can be required directly. They are also forced by the
unit box, a cap on total mass, and attainment on each matching's binary mask.
-/
namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.PolyhedralFace (feasible exists_tight_constraint)
open PEqualNP.ResolutionCover.DisjointRectangles (cross Valid covering_count)

private def leftIndicator {n : Nat} (a : DisjointRectangles.Pair n) : Fin n → Bool :=
  fun i => decide (a i = 1)

private def rightIndicator {n : Nat} (a : DisjointRectangles.Pair n) : Fin n → Bool :=
  fun i => decide (a i = 2)

private theorem slack_on_indicators {n : Nat} (a b : DisjointRectangles.Pair n) :
    slack (leftIndicator a) (correlationVertex (rightIndicator b)) =
      ((cross a b).card - (1 : ℝ))^2 := by
  have same : Finset.univ.filter (fun i => leftIndicator a i && rightIndicator b i) = cross a b := by
    ext i
    simp [leftIndicator, rightIndicator, cross]
  rw [slack_vertex, same]

private theorem cross_of_empty_left {n : Nat} (a b : DisjointRectangles.Pair n)
    (empty : ¬ ∃ i, a i = 1) : cross a b = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hit
  exact empty ⟨i, (Finset.mem_filter.mp hit).2.1⟩

private theorem cross_same_pair {n : Nat} (a : DisjointRectangles.Pair n) : cross a a = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hit
  have both := (Finset.mem_filter.mp hit).2
  exact (by decide : (1 : Fin 3) ≠ 2) (both.1.symm.trans both.2)

private theorem slack_zero_for_nonempty_left {n : Nat} {a : DisjointRectangles.Pair n}
    (hit : ∃ i, a i = 1) :
    ∃ b : Fin n → Bool, slack (leftIndicator a) (correlationVertex b) = 0 := by
  obtain ⟨i, one⟩ := hit
  let b (j : Fin n) := decide (j = i)
  have same : Finset.univ.filter (fun j => leftIndicator a j && b j) = {i} := by
    ext j
    by_cases equal : j = i
    · subst j
      simp [leftIndicator, b, one]
    · simp [leftIndicator, b, equal]
  refine ⟨b, ?_⟩
  rw [slack_vertex, same, Finset.card_singleton]
  norm_num

/-- Correlation vertices and nonnegative correlation slacks suffice for the rectangle bound. -/
theorem correlation_sandwich_inequality_bound {n r : Nat}
    {Q : Set (CorrelationTrace.Pair n → ℝ)} (E : LinearFormulation Q r)
    (vertices : ∀ b, correlationVertex b ∈ Q)
    (valid : ∀ a x, x ∈ Q → 0 ≤ slack a x) : 3^n ≤ (r+1)*2^n := by
  classical
  let P := feasible E.le E.eq
  have projects : E.projection '' P = Q := E.projects
  have existsLift (b : Fin n → Bool) : ∃ z ∈ P, E.projection z = correlationVertex b := by
    change correlationVertex b ∈ E.projection '' P
    rw [projects]
    exact vertices b
  choose lift admissible projection using existsLift
  let pulled (a : DisjointRectangles.Pair n) := (slack (leftIndicator a)).comp E.projection
  have pullEval (a : DisjointRectangles.Pair n) (b : Fin n → Bool) :
      pulled a (lift b) = slack (leftIndicator a) (correlationVertex b) := by
    change slack (leftIndicator a) (E.projection (lift b)) = _
    rw [projection]
  have pullCross (a b : DisjointRectangles.Pair n) :
      pulled a (lift (rightIndicator b)) = ((cross a b).card - (1 : ℝ))^2 := by
    rw [pullEval, slack_on_indicators]
  have nonnegative (a : DisjointRectangles.Pair n) : ∀ z ∈ P, 0 ≤ pulled a z := by
    intro z hz
    have mem := (congrArg (fun S : Set _ => E.projection z ∈ S) projects).mp
      (show E.projection z ∈ E.projection '' P from ⟨z, hz, rfl⟩)
    exact valid _ _ mem
  have existsZero {a : DisjointRectangles.Pair n} (nonempty : ∃ i, a i = 1) :
      ∃ z ∈ P, pulled a z = 0 := by
    obtain ⟨b, hb⟩ := slack_zero_for_nonempty_left nonempty
    exact ⟨lift b, admissible b, (pullEval a b).trans hb⟩
  let rectangles (i : Fin r) : Finset (DisjointRectangles.Pair n) :=
    Finset.univ.filter (fun a => E.le i (lift (rightIndicator a)) < 0 ∧
      ∀ z ∈ P, pulled a z = 0 → E.le i z = 0)
  let emptyLeft : Finset (DisjointRectangles.Pair n) := Finset.univ.filter (fun a => ¬ ∃ i, a i = 1)
  let R : Fin (r+1) → Finset (DisjointRectangles.Pair n) := Fin.cases emptyLeft rectangles
  have validInequality (i : Fin r) : Valid (rectangles i) := by
    intro a ha b hb one
    have negative := (Finset.mem_filter.mp hb).2.1
    have tight := (Finset.mem_filter.mp ha).2.2
    have zero : pulled a (lift (rightIndicator b)) = 0 := by
      rw [pullCross, one]
      norm_num
    exact negative.ne (tight _ (admissible _) zero)
  have validEmpty : Valid emptyLeft := by
    intro a ha b _ one
    rw [cross_of_empty_left a b (Finset.mem_filter.mp ha).2, Finset.card_empty] at one
    exact Nat.zero_ne_one one
  apply covering_count R
  · intro i
    exact Fin.cases (motive := fun j => Valid (R j)) validEmpty validInequality i
  · intro a
    by_cases hasLeft : ∃ i, a i = 1
    · have positive : 0 < pulled a (lift (rightIndicator a)) := by
        rw [pullCross, cross_same_pair, Finset.card_empty]
        norm_num
      obtain ⟨i, negative, tight⟩ := exists_tight_constraint E.le E.eq (pulled a)
        (nonnegative a) (existsZero hasLeft) (lift (rightIndicator a)) (admissible _) positive
      refine ⟨i.succ, ?_⟩
      change a ∈ rectangles i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, negative, tight⟩
    · refine ⟨0, ?_⟩
      change a ∈ emptyLeft
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasLeft⟩

theorem correlation_sandwich_inequality_bound_real {n r : Nat}
    {Q : Set (CorrelationTrace.Pair n → ℝ)} (E : LinearFormulation Q r)
    (vertices : ∀ b, correlationVertex b ∈ Q)
    (valid : ∀ a x, x ∈ Q → 0 ≤ slack a x) : (3/2 : ℝ)^n ≤ (r : ℝ)+1 := by
  have bound : (3 : ℝ)^n ≤ ((r : ℝ)+1)*(2 : ℝ)^n := by
    exact_mod_cast correlation_sandwich_inequality_bound E vertices valid
  rw [div_pow]
  exact (div_le_iff₀ (by positivity)).mpr bound

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open scoped BigOperators

noncomputable def weightedScore {V : Type} [Fintype V] (w x : V → ℝ) : ℝ :=
  ∑ t, w t * x t

private def ternaryIndices {n : Nat} (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i = true)

private def ternaryDiag {n : Nat} {V : Type} (tap : Pair n ↪ V) (a : Fin n → Bool) :
    Finset V :=
  (ternaryIndices a).diag.map tap

private def ternaryOffDiag {n : Nat} {V : Type} (tap : Pair n ↪ V) (a : Fin n → Bool) :
    Finset V :=
  (ternaryIndices a).offDiag.map tap

/-- Double the selected diagonal coordinates, zero the selected off-diagonal ones, and
keep weight one on the remaining coordinates. -/
noncomputable def ternaryWeight {n : Nat} {V : Type} (tap : Pair n ↪ V)
    (a : Fin n → Bool) : V → ℝ := by
  classical
  exact fun t => if t ∈ ternaryDiag tap a then 2 else if t ∈ ternaryOffDiag tap a then 0 else 1

theorem ternaryWeight_values {n : Nat} {V : Type} (tap : Pair n ↪ V) (a : Fin n → Bool)
    (t : V) : ternaryWeight tap a t = 0 ∨ ternaryWeight tap a t = 1 ∨
      ternaryWeight tap a t = 2 := by
  classical
  by_cases hd : t ∈ ternaryDiag tap a
  · simp [ternaryWeight, hd]
  · by_cases ho : t ∈ ternaryOffDiag tap a <;> simp [ternaryWeight, hd, ho]

theorem weightedScore_ternaryWeight {n : Nat} {V : Type} [Fintype V]
    (tap : Pair n ↪ V) (a : Fin n → Bool) (x : V → ℝ) :
    weightedScore (ternaryWeight tap a) x =
      weightedScore (fun _ => 1) x + 1 - slack a (readCoordinates tap x) := by
  classical
  let A := ternaryIndices a
  let D := ternaryDiag tap a
  let O := ternaryOffDiag tap a
  have disjoint : Disjoint D O :=
    (Finset.disjoint_map tap).2 (Finset.disjoint_diag_offDiag A)
  have weight_term (t : V) : ternaryWeight tap a t * x t =
      1 * x t + (if t ∈ D then x t else 0) - (if t ∈ O then x t else 0) := by
    change (if t ∈ D then (2 : ℝ) else if t ∈ O then 0 else 1) * x t = _
    by_cases hd : t ∈ D
    · have ho : t ∉ O := fun h => Finset.disjoint_left.mp disjoint hd h
      simp only [ite_eq_left hd, ite_eq_right ho, one_mul, sub_zero]
      ring
    · by_cases ho : t ∈ O <;> simp [hd, ho]
  have score : weightedScore (ternaryWeight tap a) x =
      weightedScore (fun _ => 1) x + (∑ t ∈ D, x t) - (∑ t ∈ O, x t) := by
    unfold weightedScore
    simp only [weight_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_univ_mem]
  have diag : (∑ t ∈ D, x t) = ∑ i ∈ A, x (tap (i, i)) := by
    change (∑ t ∈ A.diag.map tap, x t) = _
    rw [Finset.sum_map, Finset.sum_diag]
  have square : (∑ t ∈ D, x t) + (∑ t ∈ O, x t) = ∑ i ∈ A, ∑ j ∈ A, x (tap (i, j)) := by
    change (∑ t ∈ A.diag.map tap, x t) + (∑ t ∈ A.offDiag.map tap, x t) = _
    simp only [Finset.sum_map]
    rw [← Finset.sum_union (Finset.disjoint_diag_offDiag A), Finset.diag_union_offDiag,
      Finset.sum_product]
  have slack_eq : slack a (readCoordinates tap x) =
      1 - 2 * (∑ i ∈ A, x (tap (i, i))) + (∑ i ∈ A, ∑ j ∈ A, x (tap (i, j))) := rfl
  rw [score, slack_eq, ← diag, ← square]
  ring

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open scoped BigOperators

variable {V : Type}

theorem LinearFormulation.convex {P : Set (V → ℝ)} {r : Nat}
    (E : LinearFormulation P r) : Convex ℝ P := by
  rw [← E.projects]
  apply Convex.affine_image
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  change (∀ i, E.le i x ≤ 0) ∧ (∀ j, E.eq j x = 0) at hx
  change (∀ i, E.le i y ≤ 0) ∧ (∀ j, E.eq j y = 0) at hy
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [(E.le i).apply_lineMap, AffineMap.lineMap_apply_ring]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (hx.1 i))
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (hy.1 i))
  · rw [(E.eq j).apply_lineMap, AffineMap.lineMap_apply_ring, hx.2 j, hy.2 j]
    simp

def selectedCoordinates [Fintype V] (b : V → Bool) : Finset V :=
  Finset.univ.filter fun i => b i = true

noncomputable def maskedScore [Fintype V] (b : V → Bool) (x : V → ℝ) : ℝ :=
  ∑ i ∈ selectedCoordinates b, x i

/-- The weight and score bounds force each selected coordinate to one and each other
coordinate to zero. -/
theorem eq_point_of_sum_score [Fintype V] (b : V → Bool) (x : V → ℝ)
    (bounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (total : (∑ i, x i) ≤ ((selectedCoordinates b).card : ℝ))
    (score : ((selectedCoordinates b).card : ℝ) ≤ maskedScore b x) : x = point b := by
  let rest : Finset V := Finset.univ.filter fun i => ¬ b i = true
  have split : maskedScore b x + (∑ i ∈ rest, x i) = ∑ i, x i :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => b i = true) x
  have rest_nonneg : 0 ≤ ∑ i ∈ rest, x i := Finset.sum_nonneg fun i _ => (bounds i).1
  have rest_zero : (∑ i ∈ rest, x i) = 0 := by linarith
  have deficit_nonneg : ∀ i ∈ selectedCoordinates b, 0 ≤ 1 - x i :=
    fun i _ => sub_nonneg.mpr (bounds i).2
  have deficit_eq : (∑ i ∈ selectedCoordinates b, (1 - x i)) =
      ((selectedCoordinates b).card : ℝ) - maskedScore b x := by
    simp [Finset.sum_sub_distrib, maskedScore]
  have deficit_zero : (∑ i ∈ selectedCoordinates b, (1 - x i)) = 0 := by
    have nonneg := Finset.sum_nonneg deficit_nonneg
    linarith
  funext i
  by_cases hi : b i = true
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg deficit_nonneg).mp deficit_zero i
      (by simp [selectedCoordinates, hi])
    simpa [point, hi] using (show x i = 1 by linarith)
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (bounds j).1)).mp rest_zero i
      (by simp [rest, hi])
    simpa [point, hi] using hz

theorem point_mem_of_score [Fintype V] {P : Set (V → ℝ)} {b : V → Bool}
    {x : V → ℝ} (hx : x ∈ P) (bounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (total : (∑ i, x i) ≤ ((selectedCoordinates b).card : ℝ))
    (score : ((selectedCoordinates b).card : ℝ) ≤ maskedScore b x) : point b ∈ P :=
  eq_point_of_sum_score b x bounds total score ▸ hx

/-- A convex relaxation containing a score witness for every feasible Boolean assignment
contains their entire convex hull. -/
theorem convexHull_points_subset_of_score [Fintype V] {P : Set (V → ℝ)}
    (convex : Convex ℝ P) (S : Set (V → Bool)) (k : Nat)
    (bounds : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (total : ∀ x ∈ P, (∑ i, x i) ≤ (k : ℝ))
    (card : ∀ b ∈ S, (selectedCoordinates b).card = k)
    (attain : ∀ b ∈ S, ∃ x ∈ P, (k : ℝ) ≤ maskedScore b x) :
    convexHull ℝ (point '' S) ⊆ P := by
  apply convexHull_min _ convex
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨x, hx, hscore⟩ := attain b hb
  apply point_mem_of_score hx (bounds x hx)
  · simpa only [card b hb] using total x hx
  · simpa only [card b hb] using hscore

theorem satPolytope_subset_of_score [Fintype V] {P : Set (V → ℝ)} {r : Nat}
    (E : LinearFormulation P r) (F : Set (Clause V)) (k : Nat)
    (bounds : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (total : ∀ x ∈ P, (∑ i, x i) ≤ (k : ℝ))
    (card : ∀ b, Satisfies b F → (selectedCoordinates b).card = k)
    (attain : ∀ b, Satisfies b F → ∃ x ∈ P, (k : ℝ) ≤ maskedScore b x) :
    satPolytope F ⊆ P :=
  convexHull_points_subset_of_score E.convex {b | Satisfies b F} k bounds total card attain

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open scoped BigOperators

variable {V : Type} [Fintype V] {n r : ℕ}

private noncomputable def totalMap : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : V, LinearMap.proj i

private theorem totalMap_eq (x : V → ℝ) :
    totalMap x = weightedScore (fun _ => 1) x := by
  simp [totalMap, weightedScore, LinearMap.sum_apply]

/-- Bounds on the indicated ternary objectives are required only at total mass k. -/
def TernaryUpper (tap : Pair n ↪ V) (k : ℝ) (P : Set (V → ℝ)) : Prop :=
  ∀ a x, x ∈ P → weightedScore (fun _ => 1) x = k →
    weightedScore (ternaryWeight tap a) x ≤ k+1

/-- Extra feasible points can be present, provided the ternary tests hold on
the slice containing the given witnesses. The slice adds only an equation. -/
theorem ternary_relaxation_inequality_bound (tap : Pair n ↪ V) (k : ℝ)
    {M P : Set (V → ℝ)} (E : LinearFormulation P r) (contains : M ⊆ P)
    (level : ∀ x ∈ M, weightedScore (fun _ => 1) x = k)
    (projects : readCoordinates tap '' M = correlationPolytope n)
    (upper : TernaryUpper tap k P) : (3/2 : ℝ)^n ≤ (r : ℝ)+1 := by
  let Q := P ∩ {x | weightedScore (fun _ => 1) x = k}
  let R := readCoordinates tap '' Q
  have slice : LinearFormulation Q r := by
    have form := E.cut totalMap.toAffineMap k
    change LinearFormulation (P ∩ {x | totalMap x = k}) r at form
    simpa only [totalMap_eq, Q] using form
  have Rform : LinearFormulation R r := slice.project (readCoordinates tap).toAffineMap rfl
  apply correlation_sandwich_inequality_bound_real Rform
  · intro b
    have member := correlationVertex_mem b
    rw [← projects] at member
    obtain ⟨x, hx, same⟩ := member
    exact ⟨x, ⟨contains hx, level x hx⟩, same⟩
  · intro a z hz
    obtain ⟨x, ⟨hx, atLevel⟩, rfl⟩ := hz
    have test := upper a x hx atLevel
    rw [weightedScore_ternaryWeight, atLevel] at test
    linarith

private theorem point_total (b : V → Bool) :
    weightedScore (fun _ => 1) (point b) = ((NewtonFlow.selected b).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp [weightedScore, point, NewtonFlow.selected]

theorem matching_total (B : Finset Triple) (x : ↥B → ℝ) (hx : x ∈ matchingPolytope B) :
    weightedScore (fun _ => 1) x = ((B.image (fun t => t 0)).card : ℝ) := by
  let k : ℝ := (B.image (fun t => t 0)).card
  have convex : Convex ℝ {y : ↥B → ℝ | totalMap y = k} := by
    simpa only [Set.preimage_singleton] using (convex_singleton k).linear_preimage totalMap
  have points : satPoints (perfectCNF B) ⊆ {y : ↥B → ℝ | totalMap y = k} := by
    rintro _ ⟨b, valid, rfl⟩
    have size : (NewtonFlow.selected b).card = (B.image (fun t => t 0)).card :=
      card_selected_eq_of_perfect B b valid
    change totalMap (point b) = k
    rw [totalMap_eq, point_total, size]
  have value := convexHull_min points convex hx
  exact totalMap_eq x ▸ value

/-- The matching polytope itself satisfies every ternary cap. -/
theorem ternaryUpper_matching (B : Finset Triple) (tap : Pair n ↪ ↥B) (k : ℕ)
    (reads : readCoordinates tap '' matchingPolytope B = correlationPolytope n) :
    TernaryUpper tap (k : ℝ) (matchingPolytope B) := by
  intro a x hx level
  have readMem : readCoordinates tap x ∈ correlationPolytope n := by
    rw [← reads]
    exact ⟨x, hx, rfl⟩
  rw [weightedScore_ternaryWeight, level]
  linarith [slack_nonnegative a _ readMem]

/-- Every nonempty subset test attains its stated bound on the matching polytope. -/
theorem ternary_matching_attains (B : Finset Triple) (tap : Pair n ↪ ↥B) (k : ℕ)
    (bank : (B.image (fun t => t 0)).card = k)
    (reads : readCoordinates tap '' matchingPolytope B = correlationPolytope n)
    (a : Fin n → Bool) (nonempty : ∃ i, a i = true) :
    ∃ x ∈ matchingPolytope B, weightedScore (ternaryWeight tap a) x = (k : ℝ)+1 := by
  obtain ⟨i, on⟩ := nonempty
  let b (j : Fin n) : Bool := decide (j = i)
  have common : Finset.univ.filter (fun j => a j && b j) = {i} := by
    ext j
    by_cases same : j = i
    · subst j
      simp [b, on]
    · simp [b, same]
  have atZero : slack a (correlationVertex b) = 0 := by
    rw [slack_vertex, common, Finset.card_singleton]
    norm_num
  have member := correlationVertex_mem b
  rw [← reads] at member
  obtain ⟨x, hx, same⟩ := member
  refine ⟨x, hx, ?_⟩
  rw [weightedScore_ternaryWeight, matching_total B x hx, bank, same, atZero, sub_zero]

/-- The box and total caps, together with the matching indicator queries, force
the relaxation to contain the matching polytope. -/
def MatchingMaskTests (B : Finset Triple) (k : ℕ) (P : Set (↥B → ℝ)) : Prop :=
  (∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
  (∀ x ∈ P, weightedScore (fun _ => 1) x ≤ (k : ℝ)) ∧
  ∀ b, Satisfies b (perfectCNF B) → ∃ x ∈ P, (k : ℝ) ≤ maskedScore b x

theorem matching_subset_of_mask_tests (B : Finset Triple) (k : ℕ)
    (bank : (B.image (fun t => t 0)).card = k) {P : Set (↥B → ℝ)}
    (E : LinearFormulation P r) (tests : MatchingMaskTests B k P) : matchingPolytope B ⊆ P := by
  have total : ∀ x ∈ P, (∑ i, x i) ≤ (k : ℝ) := by
    intro x hx
    simpa [weightedScore] using tests.2.1 x hx
  have card : ∀ b, Satisfies b (perfectCNF B) → (selectedCoordinates b).card = k := by
    intro b hb
    exact (card_selected_eq_of_perfect B b hb).trans bank
  exact satPolytope_subset_of_score E (perfectCNF B) k tests.1 total card tests.2.2

theorem matchingMaskTests_matching (B : Finset Triple) (k : ℕ)
    (bank : (B.image (fun t => t 0)).card = k) :
    MatchingMaskTests B k (matchingPolytope B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx i
    have convex : Convex ℝ {y : ↥B → ℝ | 0 ≤ y i ∧ y i ≤ 1} := by
      let coordinate : (↥B → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
      change Convex ℝ (coordinate ⁻¹' Set.Icc (0 : ℝ) 1)
      exact (convex_Icc (0 : ℝ) 1).linear_preimage coordinate
    have subset : satPoints (perfectCNF B) ⊆ {y : ↥B → ℝ | 0 ≤ y i ∧ y i ≤ 1} := by
      rintro _ ⟨b, hb, rfl⟩
      change 0 ≤ point b i ∧ point b i ≤ 1
      cases h : b i <;> norm_num [point, h]
    exact convexHull_min subset convex hx
  · intro x hx
    rw [matching_total B x hx, bank]
  · intro b hb
    refine ⟨point b, subset_convexHull ℝ _ ⟨b, hb, rfl⟩, ?_⟩
    have value : maskedScore b (point b) = ((selectedCoordinates b).card : ℝ) := by
      calc
        _ = ∑ i ∈ selectedCoordinates b, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have on : b i = true := (Finset.mem_filter.mp hi).2
          simp [point, on]
        _ = _ := by simp
    have size : (selectedCoordinates b).card = k :=
      (card_selected_eq_of_perfect B b hb).trans bank
    rw [value, size]

/-- On sparse balanced degree-three boards, an outer relaxation must have
exponentially many inequalities if it validates these ternary tests. -/
theorem matching_ternary_relaxation_lower_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ) (tap : Pair n ↪ ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      TernaryUpper tap (k : ℝ) (matchingPolytope B) ∧
      MatchingMaskTests B k (matchingPolytope B) ∧
      ∀ (r : ℕ) (P : Set (↥B → ℝ)), LinearFormulation P r →
        (matchingPolytope B ⊆ P ∨ MatchingMaskTests B k P) → TernaryUpper tap (k : ℝ) P →
        (3/2 : ℝ)^n ≤ (r : ℝ)+1 := by
  obtain ⟨B, k, read, lower, upper, girth, kpos, banks, degree, injective, reads⟩ :=
    correlation_polytope_projection n h nPos hTwo
  let tap : Pair n ↪ ↥B := ⟨read, injective⟩
  refine ⟨B, k, tap, lower, upper, girth, kpos, banks, degree,
    matching_sat_of_projection B read reads, ternaryUpper_matching B tap k reads,
    matchingMaskTests_matching B k (banks 0), ?_⟩
  intro r P E data tests
  have contains := data.elim id (matching_subset_of_mask_tests B k (banks 0) E)
  apply ternary_relaxation_inequality_bound tap (k : ℝ) E contains ?_ reads tests
  intro x hx
  rw [matching_total B x hx, banks 0]

end PEqualNP.ResolutionCover.Polytope
