import CorrelationSlack
import DisjointRectangles
import PolyhedralFace

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.PolyhedralFace (feasible exists_tight_constraint)
open PEqualNP.ResolutionCover.DisjointRectangles (cross Valid covering_count)

private def leftBits {n : Nat} (a : DisjointRectangles.Pair n) : Fin n → Bool :=
  fun i => decide (a i = 1)

private def rightBits {n : Nat} (a : DisjointRectangles.Pair n) : Fin n → Bool :=
  fun i => decide (a i = 2)

private theorem slack_cross {n : Nat} (a b : DisjointRectangles.Pair n) :
    slack (leftBits a) (correlationVertex (rightBits b)) = ((cross a b).card - (1 : ℝ))^2 := by
  have same : Finset.univ.filter (fun i => leftBits a i && rightBits b i) = cross a b := by
    ext i
    simp [leftBits,rightBits,cross]
  rw [slack_vertex,same]

private theorem cross_empty_left {n : Nat} (a b : DisjointRectangles.Pair n)
    (empty : ¬ ∃ i, a i = 1) : cross a b = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hit
  exact empty ⟨i,(Finset.mem_filter.mp hit).2.1⟩

private theorem cross_self_empty {n : Nat} (a : DisjointRectangles.Pair n) : cross a a = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hit
  have both := (Finset.mem_filter.mp hit).2
  exact (by decide : (1 : Fin 3) ≠ 2) (both.1.symm.trans both.2)

private theorem slack_zero_for_nonempty {n : Nat} {a : DisjointRectangles.Pair n}
    (hit : ∃ i, a i = 1) : ∃ b : Fin n → Bool, slack (leftBits a) (correlationVertex b) = 0 := by
  obtain ⟨i,one⟩ := hit
  let b (j : Fin n) := decide (j = i)
  have same : Finset.univ.filter (fun j => leftBits a j && b j) = {i} := by
    ext j
    by_cases equal : j = i
    · subst j
      simp [leftBits,b,one]
    · simp [leftBits,b,equal]
  refine ⟨b,?_⟩
  rw [slack_vertex,same,Finset.card_singleton]
  norm_num

/-- Cover the disjoint pairs by one family per inequality and one for the empty left set. -/
theorem correlation_inequality_bound {n r : Nat}
    (E : LinearFormulation (correlationPolytope n) r) : 3^n ≤ (r+1)*2^n := by
  classical
  let P := feasible E.le E.eq
  have projects : E.projection '' P = correlationPolytope n := E.projects
  have existsLift (b : Fin n → Bool) : ∃ z ∈ P, E.projection z = correlationVertex b := by
    change correlationVertex b ∈ E.projection '' P
    rw [projects]
    exact correlationVertex_mem b
  choose lift admissible projection using existsLift
  let pulled (a : DisjointRectangles.Pair n) := (slack (leftBits a)).comp E.projection
  have pullEval (a : DisjointRectangles.Pair n) (b : Fin n → Bool) :
      pulled a (lift b) = slack (leftBits a) (correlationVertex b) := by
    change slack (leftBits a) (E.projection (lift b)) = _
    rw [projection]
  have pullCross (a b : DisjointRectangles.Pair n) :
      pulled a (lift (rightBits b)) = ((cross a b).card - (1 : ℝ))^2 := by
    rw [pullEval,slack_cross]
  have nonnegative (a : DisjointRectangles.Pair n) : ∀ z ∈ P, 0 ≤ pulled a z := by
    intro z hz
    have mem := (congrArg (fun Q : Set _ => E.projection z ∈ Q) projects).mp
      (show E.projection z ∈ E.projection '' P from ⟨z,hz,rfl⟩)
    exact slack_nonnegative _ _ mem
  have existsZero {a : DisjointRectangles.Pair n} (nonempty : ∃ i, a i = 1) :
      ∃ z ∈ P, pulled a z = 0 := by
    obtain ⟨b,hb⟩ := slack_zero_for_nonempty nonempty
    exact ⟨lift b,admissible b,(pullEval a b).trans hb⟩
  let rectangles (i : Fin r) : Finset (DisjointRectangles.Pair n) :=
    Finset.univ.filter (fun a => E.le i (lift (rightBits a)) < 0 ∧
      ∀ z ∈ P, pulled a z = 0 → E.le i z = 0)
  let emptyLeft : Finset (DisjointRectangles.Pair n) := Finset.univ.filter (fun a => ¬ ∃ i, a i = 1)
  let R : Fin (r+1) → Finset (DisjointRectangles.Pair n) := Fin.cases emptyLeft rectangles
  have validInequality (i : Fin r) : Valid (rectangles i) := by
    intro a ha b hb one
    have negative := (Finset.mem_filter.mp hb).2.1
    have tight := (Finset.mem_filter.mp ha).2.2
    have zero : pulled a (lift (rightBits b)) = 0 := by
      rw [pullCross,one]
      norm_num
    exact negative.ne (tight _ (admissible _) zero)
  have validEmpty : Valid emptyLeft := by
    intro a ha b _ one
    rw [cross_empty_left a b (Finset.mem_filter.mp ha).2,Finset.card_empty] at one
    exact Nat.zero_ne_one one
  apply covering_count R
  · intro i
    refine Fin.cases validEmpty (fun j => validInequality j) i
  · intro a
    by_cases hasLeft : ∃ i, a i = 1
    · have positive : 0 < pulled a (lift (rightBits a)) := by
        rw [pullCross,cross_self_empty,Finset.card_empty]
        norm_num
      obtain ⟨i,negative,tight⟩ := exists_tight_constraint E.le E.eq (pulled a)
        (nonnegative a) (existsZero hasLeft) (lift (rightBits a)) (admissible _) positive
      refine ⟨i.succ,?_⟩
      change a ∈ rectangles i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,negative,tight⟩
    · refine ⟨0,?_⟩
      change a ∈ emptyLeft
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hasLeft⟩

theorem correlation_inequality_bound_real {n r : Nat}
    (E : LinearFormulation (correlationPolytope n) r) : (3/2 : ℝ)^n ≤ (r : ℝ)+1 := by
  have bound : (3 : ℝ)^n ≤ ((r : ℝ)+1)*(2 : ℝ)^n := by
    exact_mod_cast correlation_inequality_bound E
  rw [div_pow]
  exact (div_le_iff₀ (by positivity)).mpr bound

end PEqualNP.ResolutionCover.Polytope
