import MatchingSwitchAffineBoards

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open Polytope (point)

private theorem incident_join_iff {n : ℕ} (u v : Fin n) (different : u ≠ v) (a : Fin n) :
    Incident a (joinEdge u v different) ↔ u = a ∨ v = a := by
  by_cases order : u < v <;> simp [Incident, joinEdge, order, or_comm]

private theorem edge_eq_of_incidence {n : ℕ} {e f : Edge n}
    (same : ∀ v, Incident v e ↔ Incident v f) : e = f := by
  have ascending : e.val.1 < e.val.2 := e.property
  have otherAscending : f.val.1 < f.val.2 := f.property
  have first : f.val.1 = e.val.1 ∨ f.val.2 = e.val.1 := (same e.val.1).mp (Or.inl rfl)
  have second : f.val.1 = e.val.2 ∨ f.val.2 = e.val.2 := (same e.val.2).mp (Or.inr rfl)
  rcases first with left | right <;> rcases second with low | high
  · exact (ascending.ne (left.symm.trans low)).elim
  · exact Subtype.ext (Prod.ext left.symm high.symm)
  · have opposite : e.val.2 < e.val.1 := by simpa only [low, right] using otherAscending
    exact (not_lt_of_ge ascending.le opposite).elim
  · exact (ascending.ne (right.symm.trans high)).elim

private def mapEdge {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  joinEdge (π e.val.1) (π e.val.2) (π.injective.ne e.property.ne)

private theorem incident_mapEdge {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Edge n) (v : Fin n) :
    Incident (π v) (mapEdge π e) ↔ Incident v e := by
  rw [mapEdge, incident_join_iff]
  simp only [Incident, Equiv.apply_eq_iff_eq]

private theorem mapEdge_inverse {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Edge n) :
    mapEdge π.symm (mapEdge π e) = e := by
  apply edge_eq_of_incidence
  intro v
  have preserved := incident_mapEdge π.symm (mapEdge π e) (π v)
  rw [Equiv.symm_apply_apply] at preserved
  exact preserved.trans (incident_mapEdge π e v)

private theorem perfectFlag_pullback {n : ℕ} (π : Equiv.Perm (Fin n)) {x : Edge n → Bool}
    (perfect : PerfectFlag x) : PerfectFlag (fun e => x (mapEdge π e)) := by
  intro v
  obtain ⟨f, ⟨incident, selected⟩, only⟩ := perfect (π v)
  let g := mapEdge π.symm f
  have maps : mapEdge π g = f := by simpa only [g, Equiv.symm_symm] using mapEdge_inverse π.symm f
  refine ⟨g, ⟨(incident_mapEdge π g v).mp (maps.symm ▸ incident), ?_⟩, ?_⟩
  · simpa only [maps] using selected
  · rintro e ⟨atVertex, chosen⟩
    have same := only (mapEdge π e) ⟨(incident_mapEdge π e v).mpr atVertex, chosen⟩
    simpa only [mapEdge_inverse] using congrArg (mapEdge π.symm) same

private theorem mapEdge_swap_other {n : ℕ} (e : Edge n) (c : Fin n) (away : e.val.1 ≠ c)
    (v : Fin n) :
    Incident v (mapEdge (Equiv.swap e.val.2 c) e) ↔ e.val.1 = v ∨ c = v := by
  have fixed := Equiv.swap_apply_of_ne_of_ne e.property.ne away
  rw [mapEdge, incident_join_iff]
  simp only [fixed, Equiv.swap_apply_left]

private theorem exists_pullback_value {n : ℕ} {x : Edge n → Bool} (perfect : PerfectFlag x)
    {e f : Edge n} (incident : Incident e.val.1 f) :
    ∃ y : Edge n → Bool, PerfectFlag y ∧ y e = x f := by
  suffices ∃ π : Equiv.Perm (Fin n), mapEdge π e = f by
    obtain ⟨π, same⟩ := this
    exact ⟨fun t => x (mapEdge π t), perfectFlag_pullback π perfect, congrArg x same⟩
  have order : f.val.1 < f.val.2 := f.property
  rcases incident with first | second
  · have away : e.val.1 ≠ f.val.2 := first ▸ order.ne
    refine ⟨Equiv.swap e.val.2 f.val.2, edge_eq_of_incidence fun v => ?_⟩
    rw [mapEdge_swap_other e f.val.2 away v]
    simp only [Incident, first]
  · have away : e.val.1 ≠ f.val.1 := second ▸ order.ne.symm
    refine ⟨Equiv.swap e.val.2 f.val.1, edge_eq_of_incidence fun v => ?_⟩
    rw [mapEdge_swap_other e f.val.1 away v]
    simp only [Incident, second, or_comm]

private theorem exists_distinct_vertex {n : ℕ} (large : 4 ≤ n) (a b : Fin n) :
    ∃ c, c ≠ a ∧ c ≠ b := by
  have proper : ¬ (Finset.univ : Finset (Fin n)) ⊆ {a,b} := by
    intro all
    have tooFew := (Finset.card_le_card all).trans Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin] at tooFew
    omega
  obtain ⟨c, _, away⟩ := Finset.not_subset.mp proper
  exact ⟨c, by simpa using away⟩

/-- Each edge of a complete even graph of order at least four appears in
one perfect matching and is absent from another. -/
theorem perfectFlag_edge_choices {n : ℕ} (even : Even n) (large : 4 ≤ n) (e : Edge n) :
    ∃ x y : Edge n → Bool, PerfectFlag x ∧ PerfectFlag y ∧ x e = false ∧ y e = true := by
  obtain ⟨z, perfect⟩ := perfectFlag_exists_even even
  obtain ⟨g, ⟨atVertex, chosen⟩, _⟩ := perfect e.val.1
  obtain ⟨y, fitY, yesY⟩ := exists_pullback_value (e := e) perfect atVertex
  have selectedY : y e = true := yesY.trans chosen
  obtain ⟨c, awayLeft, awayRight⟩ := exists_distinct_vertex large e.val.1 e.val.2
  let f := joinEdge e.val.1 c awayLeft.symm
  have fIncident : Incident e.val.1 f := joinEdge_incident_left _ _ _
  have different : f ≠ e := by
    intro equal
    have occurs : Incident c f := joinEdge_incident_right _ _ _
    rw [equal] at occurs
    exact occurs.elim (fun h => awayLeft h.symm) (fun h => awayRight h.symm)
  obtain ⟨u, _, only⟩ := fitY e.val.1
  have chosenE : e = u := only e ⟨Or.inl rfl,selectedY⟩
  have off : y f = false := Bool.eq_false_of_not_eq_true fun on =>
    different ((only f ⟨fIncident,on⟩).trans chosenE.symm)
  obtain ⟨x, fitX, noX⟩ := exists_pullback_value (e := e) fitY fIncident
  exact ⟨x, y, fitX, fitY, noX.trans off, selectedY⟩

private theorem point_mem_perfectMatchingPolytope {m : ℕ} {x : Edge (m+1) → Bool}
    (perfect : PerfectFlag x) : point x ∈ PerfectMatchingPolytope m := by
  unfold PerfectMatchingPolytope
  exact subset_convexHull ℝ _ ⟨⟨x,perfect⟩,rfl⟩

theorem perfectMatching_coordinate_endpoints (m : ℕ) (even : Even (m+1))
    (nLarge : 4 ≤ m+1) (e : Edge (m+1)) :
    ∃ x y : Edge (m+1) → ℝ,
      x ∈ PerfectMatchingPolytope m ∧ y ∈ PerfectMatchingPolytope m ∧ x e = 0 ∧ y e = 1 := by
  obtain ⟨x,y,perfectX,perfectY,off,on⟩ := perfectFlag_edge_choices even nLarge e
  exact ⟨point x,point y,point_mem_perfectMatchingPolytope perfectX,
    point_mem_perfectMatchingPolytope perfectY,by simp [point,off],by simp [point,on]⟩

end PEqualNP.ResolutionCover.MatchingStarCNF
