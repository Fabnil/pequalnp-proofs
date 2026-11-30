import BoardConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace PEqualNP.ResolutionCover.ConnectedGap

open PerfectCover (Triple incident)

abbrev IncidentLabel (B : Finset Triple) := {p : Label // incident B p}
abbrev IncidenceVertex (B : Finset Triple) := ↥B ⊕ IncidentLabel B

/-- The bipartite graph has one vertex per row and one per appearing label. -/
def incidenceGraph (B : Finset Triple) : SimpleGraph (IncidenceVertex B) where
  Adj
    | .inl x, .inr p => x.val p.val.1=p.val.2
    | .inr p, .inl x => x.val p.val.1=p.val.2
    | _,_ => False
  symm := ⟨by intro x y edge; cases x <;> cases y <;> exact edge⟩
  loopless := ⟨by intro x self; cases x <;> exact self⟩

private noncomputable def rowAtVertex (B : Finset Triple) : IncidenceVertex B → ↥B
  | .inl x => x
  | .inr p => ⟨Classical.choose p.property,(Classical.choose_spec p.property).1⟩

private theorem rowAtLabel (B : Finset Triple) (p : IncidentLabel B) :
    (rowAtVertex B (.inr p)).val p.val.1=p.val.2 :=
  (Classical.choose_spec p.property).2

private theorem incident_edge_to_rows {B : Finset Triple} {u v : IncidenceVertex B}
    (edge : (incidenceGraph B).Adj u v) : RowReach B (rowAtVertex B u).val (rowAtVertex B v).val := by
  cases u with
  | inl x =>
    cases v with
    | inl y => exact False.elim edge
    | inr p =>
      exact rowReach_of_shared x.property (rowAtVertex B (.inr p)).property
        (edge.trans (rowAtLabel B p).symm)
  | inr p =>
    cases v with
    | inl x =>
      have label : x.val p.val.1=p.val.2 := edge
      exact rowReach_of_shared (rowAtVertex B (.inr p)).property x.property
        ((rowAtLabel B p).trans label.symm)
    | inr q => exact False.elim edge

private theorem incident_path_to_rows {B : Finset Triple} {u v : IncidenceVertex B}
    (path : (incidenceGraph B).Reachable u v) : RowReach B (rowAtVertex B u).val (rowAtVertex B v).val := by
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => exact Relation.ReflTransGen.refl
  | cons edge _ rest => exact (incident_edge_to_rows edge).trans rest

private theorem row_path_to_incidence {B : Finset Triple} (x : ↥B) {y : Triple}
    (path : RowReach B x.val y) (hy : y∈B) :
    (incidenceGraph B).Reachable (.inl x) (.inl ⟨y,hy⟩) := by
  induction path with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail u v _ step earlier =>
    obtain ⟨hu,hv,i,eq⟩ := step
    let label : IncidentLabel B := ⟨(i,u i),u,hu,rfl⟩
    have left : (incidenceGraph B).Adj (.inl ⟨u,hu⟩) (.inr label) := rfl
    have right : (incidenceGraph B).Adj (.inr label) (.inl ⟨v,hy⟩) := eq.symm
    exact (earlier hu).trans (left.reachable.trans right.reachable)

/-- The row-path predicate used in the construction is ordinary
connectedness of the bipartite incidence graph. -/
theorem incidence_connected_iff (B : Finset Triple) :
    (incidenceGraph B).Connected ↔ BoardConnected B := by
  constructor
  · intro connected
    obtain ⟨u⟩ := connected.nonempty
    refine ⟨⟨(rowAtVertex B u).val,(rowAtVertex B u).property⟩, ?_⟩
    intro x hx y hy
    exact incident_path_to_rows (connected (.inl ⟨x,hx⟩) (.inl ⟨y,hy⟩))
  · rintro ⟨⟨x,hx⟩, paths⟩
    have attaches (u : IncidenceVertex B) :
        (incidenceGraph B).Reachable u (.inl (rowAtVertex B u)) := by
      cases u with
      | inl x => exact SimpleGraph.Reachable.refl _
      | inr p =>
        exact (show (incidenceGraph B).Adj (.inr p) (.inl (rowAtVertex B (.inr p)))
          from rowAtLabel B p).reachable
    let : Nonempty (IncidenceVertex B) := ⟨.inl ⟨x,hx⟩⟩
    refine ⟨?_⟩
    intro u v
    let a := rowAtVertex B u
    let b := rowAtVertex B v
    have rows : RowReach B a.val b.val := paths _ a.property _ b.property
    exact (attaches u).trans ((row_path_to_incidence a rows b.property).trans (attaches v).symm)

end PEqualNP.ResolutionCover.ConnectedGap
