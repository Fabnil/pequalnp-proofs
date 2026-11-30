import MatchingGapCostCore

namespace PEqualNP.ResolutionCover.MatchingStarCNF

private theorem selected_edge_unique_at_vertex {n : ℕ} {flags : Edge n → Bool}
    (perfect : PerfectFlag flags) {v : Fin n} {e f : Edge n}
    (atE : Incident v e) (atF : Incident v f) (pickE : flags e = true) (pickF : flags f = true) :
    e = f := by
  obtain ⟨_, _, unique⟩ := perfect v
  exact (unique e ⟨atE, pickE⟩).trans (unique f ⟨atF, pickF⟩).symm

/-- The two distinct endpoints of every selected edge account for each
vertex exactly once. -/
theorem perfectFlag_selected_card {n : ℕ} {flags : Edge n → Bool} (perfect : PerfectFlag flags) :
    ((Finset.univ : Finset (Edge n)).filter (fun e => flags e = true)).card = n / 2 := by
  classical
  let picked := (Finset.univ : Finset (Edge n)).filter (fun e => flags e = true)
  let ends : ↥picked ⊕ ↥picked → Fin n
    | .inl e => e.val.val.1
    | .inr e => e.val.val.2
  have selected (e : ↥picked) : flags e.val = true := (Finset.mem_filter.mp e.property).2
  have same_edge {e f : ↥picked} {v : Fin n} (he : Incident v e.val) (hf : Incident v f.val) : e = f :=
    Subtype.ext (selected_edge_unique_at_vertex perfect he hf (selected e) (selected f))
  have injective : Function.Injective ends := by
    rintro (e | e) (f | f) equal
    · exact congrArg Sum.inl (same_edge (Or.inl rfl) (Or.inl equal.symm))
    · have same : e = f := same_edge (Or.inl rfl) (Or.inr equal.symm)
      subst f
      exact ((ne_of_lt e.val.property) equal).elim
    · have same : e = f := same_edge (Or.inr rfl) (Or.inl equal.symm)
      subst f
      exact ((ne_of_lt e.val.property) equal.symm).elim
    · exact congrArg Sum.inr (same_edge (Or.inr rfl) (Or.inr equal.symm))
  have surjective : Function.Surjective ends := by
    intro v
    obtain ⟨e, ⟨hit, used⟩, _⟩ := perfect v
    let tagged : ↥picked := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, used⟩⟩
    rcases hit with left | right
    · exact ⟨.inl tagged, left⟩
    · exact ⟨.inr tagged, right⟩
  have card := Fintype.card_congr (Equiv.ofBijective ends ⟨injective, surjective⟩)
  have count : picked.card + picked.card = n := by
    simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using card
  change picked.card = n / 2
  omega

/-- The selected edges that are present in the input. -/
noncomputable def matchingAllowedEdges {m : ℕ} (flags : Edge (m + 1) → Bool)
    (X : Fin (Fintype.card (Edge (m + 1))) → Bool) : Finset (Edge (m + 1)) :=
  Finset.univ.filter fun e => flags e = true ∧ X (Fintype.equivFin (Edge (m + 1)) e) = true

theorem matchingMissingEdgesAtLeast_of_allowed_bound {m d a : ℕ}
    (X : Fin (Fintype.card (Edge (m + 1))) → Bool) (room : d + a ≤ (m + 1) / 2)
    (bound : ∀ flags : Edge (m + 1) → Bool, PerfectFlag flags → (matchingAllowedEdges flags X).card ≤ a) :
    MatchingMissingEdgesAtLeast m d X := by
  classical
  intro flags perfect
  let picked := (Finset.univ : Finset (Edge (m + 1))).filter (fun e => flags e = true)
  let allowed (e : Edge (m + 1)) : Prop := X (Fintype.equivFin (Edge (m + 1)) e) = true
  have keep : picked.filter allowed = matchingAllowedEdges flags X := by
    ext e
    simp [picked, allowed, matchingAllowedEdges]
  have drop : picked.filter (fun e => ¬ allowed e) = matchingMissingEdges flags X := by
    ext e
    cases bit : X (Fintype.equivFin (Edge (m + 1)) e) <;>
      simp [picked, allowed, matchingMissingEdges, bit]
  have partition := Finset.card_filter_add_card_filter_not (s := picked) allowed
  have total : picked.card = (m + 1) / 2 := perfectFlag_selected_card perfect
  rw [keep, drop, total] at partition
  have cap := bound flags perfect
  omega

/-- When all allowed edges meet `U`, at most `U.card` of the edges of any
perfect matching can be allowed. The remaining edges are charged. -/
theorem matchingMissingEdgesAtLeast_of_vertexCover {m d : ℕ}
    (X : Fin (Fintype.card (Edge (m + 1))) → Bool) (U : Finset (Fin (m + 1)))
    (room : d + U.card ≤ (m + 1) / 2)
    (covers : ∀ e : Edge (m + 1), X (Fintype.equivFin (Edge (m + 1)) e) = true →
      ∃ v ∈ U, Incident v e) : MatchingMissingEdgesAtLeast m d X := by
  classical
  apply matchingMissingEdgesAtLeast_of_allowed_bound X room
  intro flags perfect
  let picked := matchingAllowedEdges flags X
  have selected (e : ↥picked) :
      flags e.val = true ∧ X (Fintype.equivFin (Edge (m + 1)) e.val) = true :=
    (Finset.mem_filter.mp e.property).2
  have witness (e : ↥picked) := covers e.val (selected e).2
  let endpoint (e : ↥picked) : ↥U := ⟨Classical.choose (witness e), (Classical.choose_spec (witness e)).1⟩
  have touches (e : ↥picked) : Incident (endpoint e).val e.val := (Classical.choose_spec (witness e)).2
  have injective : Function.Injective endpoint := by
    intro e f equal
    have atF : Incident (endpoint e).val f.val := equal.symm ▸ touches f
    exact Subtype.ext (selected_edge_unique_at_vertex perfect (touches e) atF (selected e).1 (selected f).1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective endpoint injective

end PEqualNP.ResolutionCover.MatchingStarCNF
