import PerfectCoverMonotoneArithmetic

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF matchingFiber incident)
open scoped BigOperators

/-- Every perfect matching selects one row per label in each part. We count the first part. -/
theorem card_selected_eq_of_perfect (B : Finset Triple) (b : ↥B → Bool)
    (sat : Satisfies b (perfectCNF B)) :
    (Finset.univ.filter (fun t : ↥B => b t = true)).card = (B.image (fun t => t 0)).card := by
  classical
  let selected : Finset ↥B := Finset.univ.filter (fun t => b t = true)
  let labels := B.image (fun t => t 0)
  have maps : (selected : Set ↥B).MapsTo (fun t => t.val 0) labels := by
    intro t _
    exact Finset.mem_image_of_mem (fun u : Triple => u 0) t.property
  have valid := (satisfies_cover_iff b (matchingFiber B) (incident B)).mp sat
  change selected.card = labels.card
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ = ∑ _ ∈ labels, 1 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨t,ht,hit⟩ := Finset.mem_image.mp hj
      have present : incident B (0,j) := ⟨t,ht,hit⟩
      have count := valid (0,j)
      rw [ite_eq_left present] at count
      simpa only [selected,matchingFiber,Finset.filter_filter,and_comm] using count
    _ = labels.card := by simp

/-- A matching polytope with a correlation-polytope projection has a matching. -/
theorem matching_sat_of_projection {n : Nat} (B : Finset Triple)
    (tap : CorrelationTrace.Pair n → ↥B)
    (projection : Polytope.readCoordinates tap '' Polytope.matchingPolytope B =
      Polytope.correlationPolytope n) : Satisfiable (perfectCNF B) := by
  have vertex := Polytope.correlationVertex_mem (fun _ : Fin n => false)
  rw [← projection] at vertex
  obtain ⟨x,hx,_⟩ := vertex
  have nonempty : (Polytope.matchingPolytope B).Nonempty := ⟨x,hx⟩
  unfold Polytope.matchingPolytope Polytope.satPolytope at nonempty
  have points := convexHull_nonempty_iff.mp nonempty
  unfold Polytope.satPoints at points
  rw [Set.image_nonempty] at points
  exact points

end PEqualNP.ResolutionCover
