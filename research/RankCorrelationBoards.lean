import MonotoneRealBinaryMatching

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PerfectCover (Triple perfectCNF matchingCopies copyRows card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies
  satisfies_matchingCopies_iff)
open CorrelationTrace (Pair)

/-- Any one copy carries the full matching polytope of the original board. -/
theorem matchingCopies_read_projection (r : ℕ) (B : Finset Triple) (i : Fin r) :
    readCoordinates (fun t => copyRows r B (i,t)) '' matchingPolytope (matchingCopies r B) =
      matchingPolytope B := by
  apply satPolytope_reads
  · intro flags fit
    exact (satisfies_matchingCopies_iff r B flags).mp fit i
  · intro flags fit
    let copied : ↥(matchingCopies r B) → Bool := fun t => flags ((copyRows r B).symm t).2
    have same (j : Fin r) (t : ↥B) : copied (copyRows r B (j,t)) = flags t := by
      simp only [copied, Equiv.symm_apply_apply]
    refine ⟨copied,(satisfies_matchingCopies_iff r B copied).mpr ?_,same i⟩
    intro j
    rwa [show (fun t => copied (copyRows r B (j,t))) = flags from funext (same j)]

/-- A nontrivial correlation projection requires more rows than the fixed cover rank. -/
theorem shore_lt_card_of_correlation_projection {n : ℕ} (nPos : 0 < n)
    (B : Finset Triple) (tap : Pair n → ↥B)
    (projects : readCoordinates tap '' matchingPolytope B = correlationPolytope n) :
    (B.image (fun t => t 0)).card < B.card := by
  classical
  by_contra notLt
  have rank_eq : (B.image (fun t => t 0)).card = B.card :=
    le_antisymm Finset.card_image_le (Nat.le_of_not_lt notLt)
  let top : ↥B → ℝ := point (fun _ => true)
  have point_eq (flags : ↥B → Bool) (fit : Satisfies flags (perfectCNF B)) : point flags = top := by
    have count := (card_selected_eq_of_perfect B flags fit).trans rank_eq
    have all : Finset.univ.filter (fun t : ↥B => flags t = true) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      simpa only [Finset.card_univ,Fintype.card_coe] using count.ge
    have every (t : ↥B) : flags t = true := by
      have member : t ∈ Finset.univ.filter (fun t : ↥B => flags t = true) := by
        rw [all]
        exact Finset.mem_univ _
      exact (Finset.mem_filter.mp member).2
    rw [show flags = fun _ => true from funext every]
  have points : satPoints (perfectCNF B) ⊆ {top} := by
    rintro _ ⟨flags,fit,rfl⟩
    exact Set.mem_singleton_iff.mpr (point_eq flags fit)
  have hull : matchingPolytope B ⊆ {top} := convexHull_min points (convex_singleton top)
  have zero := correlationVertex_mem (fun _ : Fin n => false)
  rw [← projects] at zero
  obtain ⟨x,hx,image⟩ := zero
  have same := Set.mem_singleton_iff.mp (hull hx)
  let j : Fin n := ⟨0,nPos⟩
  have diagonal := congrFun image (j,j)
  rw [same] at diagonal
  simp [top,readCoordinates,point,correlationVertex] at diagonal

/-- A balanced high-girth correlation board with at least three rows outside each cover. -/
theorem rank_correlation_polytope_projection (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (q : ℕ) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 882*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ q+3 ≤ B.card ∧
      Function.Injective tap ∧
      readCoordinates tap '' matchingPolytope B = correlationPolytope n := by
  obtain ⟨A,r,tap,lower,upper,long,rpos,parts,degree,injective,projects⟩ :=
    correlation_polytope_projection n h nPos hTwo
  let B := matchingCopies 3 A
  let row (t : ↥A) : ↥B := copyRows 3 A (0,t)
  have row_injective : Function.Injective row := by
    intro t u same
    exact congrArg Prod.snd ((copyRows 3 A).injective same)
  have size : B.card = 3*A.card := card_matchingCopies 3 A
  have slack := shore_lt_card_of_correlation_projection nPos A tap projects
  rw [parts 0] at slack
  refine ⟨B,3*r,row ∘ tap,?_,?_,noShort_matchingCopies 3 long,by omega,?_,
    degree_matchingCopies 3 A degree,?_,row_injective.comp injective,?_⟩
  · rw [size]
    omega
  · calc
      B.card = 3*A.card := size
      _ ≤ 3*(294*2^h*(n+10*n*n)) := Nat.mul_le_mul_left 3 upper
      _ = 882*2^h*(n+10*n*n) := by ring
  · intro i
    rw [card_matchingCopies_shore, parts]
  · rw [size]
    omega
  · have compose : readCoordinates (row ∘ tap) '' matchingPolytope B =
        readCoordinates tap '' (readCoordinates row '' matchingPolytope B) := by
      rw [Set.image_image]
      rfl
    rw [compose, show readCoordinates row '' matchingPolytope B = matchingPolytope A from
      matchingCopies_read_projection 3 A 0, projects]

end PEqualNP.ResolutionCover.Polytope
