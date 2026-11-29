import PerfectCoverPolytopes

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
