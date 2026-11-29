import SmallStarRestriction
import FiveStarCases

namespace PnpResearch.PG3Maximal

/-- Every local response other than the eight uncovered cases is forced. -/
theorem five_star_exact_off_optional (f : Assignment → Bool) (mono : PreservesTrue f)
    (positive : ∀ p l : Label, incident p l → f (assignment {p} {l}) = true)
    (negative : ∀ Q, closed Q → CardThin Q → f (assignment Q (avoidingLines Q)) = false)
    (P L : Finset Label) (points : P ⊆ fiveStarCenters) (lines : L ⊆ starLines fiveStarCenters)
    (mandatory : (P, L) ∉ uncoveredFiveStarCases) :
    f (assignment P L) = edgeFunction (assignment P L) := by
  cases status : edgeFunction (assignment P L) with
  | true => exact accept_edge_of_tests f mono positive status
  | false =>
    have independent := independent_of_false status
    have covered : ∃ Q, closed Q ∧ CardThin Q ∧ P ⊆ Q ∧ L ⊆ avoidingLines Q := by
      by_contra uncovered
      exact mandatory ((mem_uncoveredFiveStarCases_iff P L).mpr
        ⟨points, lines, independent, uncovered⟩)
    exact reject_thin_negative f mono negative P L independent
      ((covered_by_cardThin_iff P L independent).mp covered)

private theorem subsets_of_below {P Q L M : Finset Label}
    (below : ∀ i, assignment P L i = true → assignment Q M i = true) : P ⊆ Q ∧ L ⊆ M := by
  refine ⟨fun p hp => ?_, fun l hl => ?_⟩
  · exact (assignment_point_true Q M p).mp (below _ ((assignment_point_true P L p).mpr hp))
  · exact (assignment_line_true Q M l).mp (below _ ((assignment_line_true P L l).mpr hl))

/-- The eight cases are independently optional for monotone functions.
Selecting a case adds its six-variable conjunction to the incidence function. -/
theorem five_star_optional_values (chosen : Finset (Finset Label × Finset Label))
    (valid : chosen ⊆ uncoveredFiveStarCases) :
    ∃ f : Assignment → Bool, PreservesTrue f ∧
      (∀ p l : Label, incident p l → f (assignment {p} {l}) = true) ∧
      (∀ Q, closed Q → CardThin Q → f (assignment Q (avoidingLines Q)) = false) ∧
      ∀ P L : Finset Label, (P, L) ∈ uncoveredFiveStarCases →
        f (assignment P L) = decide ((P, L) ∈ chosen) := by
  let contains (x : Assignment) := ∃ t ∈ chosen, ∀ i, assignment t.1 t.2 i = true → x i = true
  classical
  let f (x : Assignment) : Bool := edgeFunction x || decide (contains x)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x y below hit
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp hit with edge | selected
    · obtain ⟨p, l, il, hp, hl⟩ := of_decide_eq_true edge
      exact Or.inl (decide_eq_true ⟨p, l, il, below _ hp, below _ hl⟩)
    · obtain ⟨t, ct, ht⟩ := of_decide_eq_true selected
      exact Or.inr (decide_eq_true ⟨t, ct, fun i on => below i (ht i on)⟩)
  · intro p l il
    exact Bool.or_eq_true_iff.mpr (Or.inl (edgeFunction_pair_eq_true il))
  · intro Q closedQ thinQ
    apply Bool.eq_false_iff.mpr
    intro hit
    rcases Bool.or_eq_true_iff.mp hit with edge | selected
    · rw [edgeFunction_assignment_eq_false (Finset.Subset.rfl : avoidingLines Q ⊆ avoidingLines Q)] at edge
      exact Bool.false_ne_true edge
    · obtain ⟨⟨P, L⟩, ht, below⟩ := of_decide_eq_true selected
      obtain ⟨points, lines⟩ := subsets_of_below below
      exact ((mem_uncoveredFiveStarCases_iff P L).mp (valid ht)).2.2.2
        ⟨Q, closedQ, thinQ, points, lines⟩
  · intro P L optional
    change (edgeFunction (assignment P L) || decide (contains (assignment P L))) = _
    rw [edgeFunction_assignment_eq_false ((mem_uncoveredFiveStarCases_iff P L).mp optional).2.2.1]
    simp only [Bool.false_or]
    by_cases selected : (P, L) ∈ chosen
    · have contained : contains (assignment P L) := ⟨(P, L), selected, fun _ on => on⟩
      simp only [selected, contained, decide_true]
    · simp only [selected, decide_false]
      apply decide_eq_false_iff_not.mpr
      rintro ⟨⟨P', L'⟩, member, below⟩
      obtain ⟨ps, ls⟩ := subsets_of_below below
      obtain ⟨p3, l3⟩ := uncoveredFiveStarCases_sizes (P, L) optional
      obtain ⟨p3', l3'⟩ := uncoveredFiveStarCases_sizes (P', L') (valid member)
      have pointsEq : P' = P := Finset.eq_of_subset_of_card_le ps
        (by simpa only [p3, p3'] using (le_rfl : (3 : ℕ) ≤ 3))
      have linesEq : L' = L := Finset.eq_of_subset_of_card_le ls
        (by simpa only [l3, l3'] using (le_rfl : (3 : ℕ) ≤ 3))
      rw [pointsEq, linesEq] at member
      exact selected member

theorem uncoveredFiveStarPatterns_card : uncoveredFiveStarCases.powerset.card = 256 := by
  rw [Finset.card_powerset, uncoveredFiveStarCases_card]
  decide +kernel

end PnpResearch.PG3Maximal
