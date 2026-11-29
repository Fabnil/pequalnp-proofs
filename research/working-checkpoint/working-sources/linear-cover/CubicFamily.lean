import ResolutionWidthTripleCover
import PEqualNP.Outside.L_pcx_409
import Expansion

namespace PEqualNP.ResolutionCover.CubicFamily

open PEqualNP.Search.Helpers
open PEqualNP.ResolutionCover.Expansion
open PEqualNP.Outside.L_pcx_409_aux
open scoped BigOperators

private abbrev Bank (N : Nat) := Bool × Fin N
private abbrev Vertex (N : Nat) := Bool × Bank N
private abbrev Edge (N : Nat) := Fin 3 × Bank N

/-- The red, blue, and cross perfect matchings in the accepted L-pcx-409 construction. -/
private def route {N : Nat} (p0 p1 : Equiv.Perm (Fin N)) : Fin 3 → Equiv.Perm (Bank N) :=
  ![Equiv.refl _, Equiv.prodCongr (Equiv.refl _) (finRotate N), mkCrossPerm N p0 p1]

private def ends {N : Nat} (p0 p1 : Equiv.Perm (Fin N)) (e : Edge N) : Vertex N × Vertex N :=
  ((false, e.2), (true, route p0 p1 e.1 e.2))

private theorem loopless {N : Nat} (p0 p1 : Equiv.Perm (Fin N)) (e : Edge N) :
    (ends p0 p1 e).1 ≠ (ends p0 p1 e).2 := by
  intro eq
  have bad : false = true := congrArg Prod.fst eq
  cases bad

private noncomputable def vertexEquiv (N : Nat) : Vertex N ≃ Fin (4 * N) :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega)

private noncomputable def edgeEquiv (N : Nat) : Edge N ≃ Fin (6 * N) :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega)

private noncomputable def graph {N : Nat} (p0 p1 : Equiv.Perm (Fin N)) : EdgeGraph (4 * N) (6 * N) :=
  EdgeGraph.ofEquiv (vertexEquiv N) (edgeEquiv N) (ends p0 p1) (loopless p0 p1)

private theorem degree_le {N : Nat} (p0 p1 : Equiv.Perm (Fin N)) (v : Fin (4 * N)) :
    ((graph p0 p1).incident v).card ≤ 3 := by
  have bound := EdgeGraph.ofEquiv_incident_card (vertexEquiv N) (edgeEquiv N)
    (ends p0 p1) (loopless p0 p1) v
  apply bound.trans
  let x := (vertexEquiv N).symm v
  let incident := Finset.univ.filter (fun e : Edge N => (ends p0 p1 e).1 = x ∨ (ends p0 p1 e).2 = x)
  change incident.card ≤ 3
  have color_injective : Set.InjOn (fun e : Edge N => e.1) (↑incident : Set (Edge N)) := by
    rintro ⟨c,i⟩ hi ⟨d,j⟩ hj eq
    change c = d at eq
    subst d
    have left : (ends p0 p1 (c,i)).1 = x ∨ (ends p0 p1 (c,i)).2 = x :=
      (Finset.mem_filter.mp (show (c,i) ∈ incident from hi)).2
    have right : (ends p0 p1 (c,j)).1 = x ∨ (ends p0 p1 (c,j)).2 = x :=
      (Finset.mem_filter.mp (show (c,j) ∈ incident from hj)).2
    generalize hx : x = z at left right
    rcases z with ⟨side,k⟩
    cases side with
    | false =>
      have hi' : i = k := by simpa [ends] using left
      have hj' : j = k := by simpa [ends] using right
      exact Prod.ext rfl (hi'.trans hj'.symm)
    | true =>
      have hi' : route p0 p1 c i = k := by simpa [ends] using left
      have hj' : route p0 p1 c j = k := by simpa [ends] using right
      exact Prod.ext rfl ((route p0 p1 c).injective (hi'.trans hj'.symm))
  calc
    incident.card ≤ (Finset.univ : Finset (Fin 3)).card :=
      Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) color_injective
    _ = 3 := by simp

private theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ a : α, (Finset.univ.filter (fun b : β => p (a,b))).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]

private theorem count_matchings {N : Nat} [NeZero N] (p0 p1 : Equiv.Perm (Fin N))
    (y : Vertex N → Bool) :
    (Finset.univ.filter (fun e : Edge N => y (ends p0 p1 e).1 ≠ y (ends p0 p1 e).2)).card =
      railRed N y + railBlue N y + railCross0 N y p0 + railCross1 N y p1 := by
  rw [card_filter_prod, Fin.sum_univ_three]
  have red : (Finset.univ.filter (fun i : Bank N =>
      y (ends p0 p1 (0,i)).1 ≠ y (ends p0 p1 (0,i)).2)).card = railRed N y := rfl
  have blue : (Finset.univ.filter (fun i : Bank N =>
      y (ends p0 p1 (1,i)).1 ≠ y (ends p0 p1 (1,i)).2)).card = railBlue N y := by
    change (Finset.univ.filter (fun i : Bank N =>
      y (false,i) ≠ y (true,(i.1,finRotate N i.2)))).card = railBlue N y
    simp only [finRotate_apply, railBlue]
  have cross : (Finset.univ.filter (fun i : Bank N =>
      y (ends p0 p1 (2,i)).1 ≠ y (ends p0 p1 (2,i)).2)).card =
      railCross0 N y p0 + railCross1 N y p1 := by
    change (Finset.univ.filter (fun i : Bank N =>
      y (false,i) ≠ y (true,mkCrossPerm N p0 p1 i))).card = _
    rw [card_filter_prod, Fintype.sum_bool]
    simp [mkCrossPerm, railCross0, railCross1, Nat.add_comm]
  simp only [red, blue, cross, Nat.add_assoc]

private theorem mass_count {N : Nat} (U : Finset (Fin (4 * N))) :
    railMass N (fun v => decide (vertexEquiv N v ∈ U)) = U.card := by
  classical
  unfold railMass
  have equal : (Finset.univ.filter (fun v : Vertex N => decide (vertexEquiv N v ∈ U) = true)) =
      U.map (vertexEquiv N).symm.toEmbedding := by
    ext v
    simp [Finset.mem_map_equiv]
  rw [equal, Finset.card_map]

private theorem boundary_count {N : Nat} [NeZero N] (p0 p1 : Equiv.Perm (Fin N))
    (U : Finset (Fin (4 * N))) :
    let y : Vertex N → Bool := fun v => decide (vertexEquiv N v ∈ U)
    (boundary (graph p0 p1) U).card =
      railRed N y + railBlue N y + railCross0 N y p0 + railCross1 N y p1 := by
  classical
  let y : Vertex N → Bool := fun v => decide (vertexEquiv N v ∈ U)
  change _ = railRed N y + railBlue N y + railCross0 N y p0 + railCross1 N y p1
  have equal : (boundary (graph p0 p1) U).map (edgeEquiv N).symm.toEmbedding =
      Finset.univ.filter (fun e : Edge N => y (ends p0 p1 e).1 ≠ y (ends p0 p1 e).2) := by
    ext e
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, mem_boundary, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have endpoint : (graph p0 p1).ends (edgeEquiv N e) =
        (vertexEquiv N (ends p0 p1 e).1, vertexEquiv N (ends p0 p1 e).2) := by
      simp [graph, EdgeGraph.ofEquiv]
    rw [endpoint]
    by_cases first : vertexEquiv N (ends p0 p1 e).1 ∈ U <;>
      by_cases second : vertexEquiv N (ends p0 p1 e).2 ∈ U <;> simp [y, first, second]
  rw [← Finset.card_map (f := (edgeEquiv N).symm.toEmbedding), equal]
  exact count_matchings p0 p1 y

/-- An accepted expansion theorem on the three matchings, with every edge separately numbered. -/
theorem exists_expands (N : Nat) (positive : 0 < N) :
    ∃ G : EdgeGraph (4 * N) (6 * N), (∀ v, (G.incident v).card ≤ 3) ∧ Expands G 128 := by
  letI : NeZero N := ⟨Nat.ne_of_gt positive⟩
  obtain ⟨p0,p1,expand⟩ := exists_expander_perms N positive
  refine ⟨graph p0 p1, degree_le p0 p1, ?_⟩
  intro U half
  let y : Vertex N → Bool := fun v => decide (vertexEquiv N v ∈ U)
  have mass : railMass N y = U.card := mass_count U
  have cut : (boundary (graph p0 p1) U).card =
      railRed N y + railBlue N y + railCross0 N y p0 + railCross1 N y p1 :=
    boundary_count p0 p1 U
  simpa only [mass, ← cut] using expand y (by rwa [mass])

end PEqualNP.ResolutionCover.CubicFamily
