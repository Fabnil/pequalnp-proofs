import PerfectCoverTropicalOptimization
import CorrelationSandwich
import TernaryWeights
import RelaxationVertices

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
