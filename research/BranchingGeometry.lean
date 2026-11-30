import BoardConnectivity
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace PEqualNP.ResolutionCover.ConnectedGap

open PerfectCover (Triple incident matchingFiber mem_matchingFiber)

private def rowGraph (B : Finset Triple) : SimpleGraph ↥B where
  Adj x y := x ≠ y ∧ ∃ i, x.val i = y.val i
  symm := ⟨by
    intro x y edge
    obtain ⟨different,i,hit⟩ := edge
    exact ⟨Ne.symm different,i,hit.symm⟩⟩
  loopless := ⟨fun _ self => self.1 rfl⟩

private theorem rowReach_to_graph {B : Finset Triple} (start : ↥B) {y : Triple}
    (path : RowReach B start.val y) (hy : y ∈ B) :
    (rowGraph B).Reachable start ⟨y,hy⟩ := by
  induction path with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail u v _ step earlier =>
    obtain ⟨hu,_,i,hit⟩ := step
    by_cases same : u = v
    · subst v
      exact earlier hu
    · have adj : (rowGraph B).Adj ⟨u,hu⟩ ⟨v,hy⟩ :=
        ⟨fun eq => same (congrArg (fun r : ↥B => r.val) eq),i,hit⟩
      exact (earlier hu).trans adj.reachable

private theorem rowGraph_connected {B : Finset Triple} (connected : BoardConnected B) :
    (rowGraph B).Connected := by
  obtain ⟨t,ht⟩ := connected.1
  let : Nonempty ↥B := ⟨⟨t,ht⟩⟩
  exact ⟨fun x y => rowReach_to_graph x (connected.2 _ x.property _ y.property) y.property⟩

/-- Distance from a row to the chosen starting row in the row adjacency graph. -/
noncomputable def rowRank {B : Finset Triple} (base t : ↥B) : ℕ :=
  (rowGraph B).dist t base

@[simp] theorem rowRank_base {B : Finset Triple} (base : ↥B) : rowRank base base = 0 :=
  SimpleGraph.dist_self

theorem rowRank_eq_zero_iff {B : Finset Triple} (connected : BoardConnected B) (base t : ↥B) :
    rowRank base t = 0 ↔ t = base :=
  (rowGraph_connected connected).dist_eq_zero_iff

/-- The first step of a shortest walk toward the base meets a row of smaller rank. -/
theorem rowRank_predecessor {B : Finset Triple} (connected : BoardConnected B) (base t : ↥B)
    (different : t ≠ base) : ∃ (u : ↥B) (i : Fin 3), t.val i = u.val i ∧
      rowRank base u < rowRank base t := by
  have reached := rowGraph_connected connected t base
  obtain ⟨walk,length⟩ := reached.exists_walk_length_eq_dist
  obtain ⟨u,edge,tail,rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne different walk
  obtain ⟨i,hit⟩ := edge.2
  refine ⟨u,i,hit,?_⟩
  change (rowGraph B).dist u base < (rowGraph B).dist t base
  rw [← length,SimpleGraph.Walk.length_cons]
  exact Nat.lt_succ_of_le ((rowGraph B).dist_le tail)

private theorem nearest_row_exists {B : Finset Triple} (base : ↥B) (p : Label)
    (appears : incident B p) : ∃ t ∈ matchingFiber B p, ∀ u ∈ matchingFiber B p,
      rowRank base t ≤ rowRank base u := by
  obtain ⟨t,ht,hit⟩ := appears
  exact Finset.exists_min_image (matchingFiber B p) (rowRank base)
    ⟨⟨t,ht⟩,mem_matchingFiber.mpr hit⟩

/-- Choose one row of minimum rank among the rows incident to this label. -/
noncomputable def nearestRow {B : Finset Triple} (base : ↥B) (p : Label) (appears : incident B p) :
    ↥B := Classical.choose (nearest_row_exists base p appears)

theorem nearestRow_mem_matchingFiber {B : Finset Triple} (base : ↥B) (p : Label)
    (appears : incident B p) : nearestRow base p appears ∈ matchingFiber B p :=
  (Classical.choose_spec (nearest_row_exists base p appears)).1

theorem nearestRow_incident {B : Finset Triple} (base : ↥B) (p : Label) (appears : incident B p) :
    (nearestRow base p appears).val p.1 = p.2 :=
  mem_matchingFiber.mp (nearestRow_mem_matchingFiber base p appears)

theorem nearestRow_min {B : Finset Triple} (base : ↥B) (p : Label) (appears : incident B p)
    (u : ↥B) (hit : u.val p.1 = p.2) : rowRank base (nearestRow base p appears) ≤ rowRank base u :=
  (Classical.choose_spec (nearest_row_exists base p appears)).2 u (mem_matchingFiber.mpr hit)

/-- Each nonbase row is incident to a label whose chosen row has smaller rank. -/
theorem exists_earlier_nearestRow {B : Finset Triple} (connected : BoardConnected B) (base t : ↥B)
    (different : t ≠ base) : ∃ i : Fin 3,
      rowRank base (nearestRow base (i,t.val i) ⟨t.val,t.property,rfl⟩) < rowRank base t := by
  obtain ⟨u,i,hit,earlier⟩ := rowRank_predecessor connected base t different
  exact ⟨i,(nearestRow_min base (i,t.val i) ⟨t.val,t.property,rfl⟩ u hit.symm).trans_lt earlier⟩

end PEqualNP.ResolutionCover.ConnectedGap
