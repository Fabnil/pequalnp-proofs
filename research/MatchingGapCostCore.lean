import MatchingMinPlusSeparation
import OccurrenceSparePorts

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.SparseTriples (slots)
open PEqualNP.SparseDegree (count)
open BinaryWeights (enabled)
open ConnectedGap (HasSpareComponents occurrence_has_spare_components)
open MinPlus (zeroCosts)
open PerfectCover (Triple occurrenceBoard occurrence_board_geometry occurrence_board_satisfiable
  perfectCNF perfect_reads_source_of_sat source_lifts_perfect)
open Polytope (point weightedScore)
open scoped BigOperators

/-- The selected edges of a perfect flag that are absent from the input. -/
noncomputable def matchingMissingEdges {m : ℕ} (flags : Edge (m + 1) → Bool)
    (X : Fin (Fintype.card (Edge (m + 1))) → Bool) : Finset (Edge (m + 1)) :=
  Finset.univ.filter fun e => flags e = true ∧ X (Fintype.equivFin (Edge (m + 1)) e) = false

def MatchingMissingEdgesAtLeast (m d : ℕ) (X : Fin (Fintype.card (Edge (m + 1))) → Bool) : Prop :=
  ∀ flags : Edge (m + 1) → Bool, PerfectFlag flags → d ≤ (matchingMissingEdges flags X).card

private theorem sum_charged_taps {B : Finset Triple} {m : ℕ} (tap : Edge (m + 1) ↪ ↥B)
    (X : Fin (Fintype.card (Edge (m + 1))) → Bool) (f : ↥B → ℝ) :
    (∑ t : ↥B, zeroCosts (enabled (matchingWires tap) X) t * f t) =
      ∑ e : Edge (m + 1), zeroCosts X (Fintype.equivFin (Edge (m + 1)) e) * f (tap e) := by
  classical
  let taps := (Finset.univ : Finset (Edge (m + 1))).map tap
  let term (t : ↥B) := zeroCosts (enabled (matchingWires tap) X) t * f t
  have keep : (∑ t ∈ taps, term t) = ∑ t : ↥B, term t := by
    apply Finset.sum_subset (Finset.subset_univ taps)
    intro t _ absent
    have missed : ¬ ∃ e, tap e = t := fun ⟨e, eq⟩ =>
      absent (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, eq⟩)
    have wire : matchingWires tap t = .inl true := by
      unfold matchingWires
      rw [dite_eq_right missed]
    simp [term, zeroCosts, enabled, wire]
  change (∑ t : ↥B, term t) = _
  rw [← keep]
  unfold taps
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun e _ => by
    simp [term, zeroCosts, enabled]

/-- The only rows potentially charged are the distinct edge taps. -/
theorem sum_matching_wire_costs_le {B : Finset Triple} {m : ℕ} (tap : Edge (m + 1) ↪ ↥B)
    (X : Fin (Fintype.card (Edge (m + 1))) → Bool) :
    (∑ t : ↥B, zeroCosts (enabled (matchingWires tap) X) t) ≤ (Fintype.card (Edge (m + 1)) : ℝ) := by
  have same := sum_charged_taps tap X (fun _ => 1)
  simp only [mul_one] at same
  rw [same]
  calc
    _ ≤ ∑ _ : Edge (m + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      cases bit : X (Fintype.equivFin (Edge (m + 1)) e) <;> simp [zeroCosts, bit]
    _ = _ := by simp

/-- The cost of a flag vector is exactly the number of charged marked edges. -/
theorem matching_wire_score_eq_missing {B : Finset Triple} {m : ℕ} (tap : Edge (m + 1) ↪ ↥B)
    (X : Fin (Fintype.card (Edge (m + 1))) → Bool) (flags : ↥B → Bool) :
    weightedScore (zeroCosts (enabled (matchingWires tap) X)) (point flags) =
      ((matchingMissingEdges (fun e => flags (tap e)) X).card : ℝ) := by
  classical
  unfold weightedScore matchingMissingEdges
  rw [sum_charged_taps]
  have score (e : Edge (m + 1)) :
      zeroCosts X (Fintype.equivFin (Edge (m + 1)) e) * point flags (tap e) =
      if flags (tap e) = true ∧ X (Fintype.equivFin (Edge (m + 1)) e) = false then (1 : ℝ) else 0 := by
    cases flag : flags (tap e) <;> cases allowed : X (Fintype.equivFin (Edge (m + 1)) e) <;>
      simp [zeroCosts, point, flag, allowed]
  simp_rw [score]
  rw [← Finset.sum_filter]
  simp

theorem matching_occurrence_raw_count_le (m : ℕ) : count ∅ (formula m) ≤ 66 * (m+1)^2 := calc
  _ ≤ 6 * slots (Fintype.card (Var m)) (lengths m) := PEqualNP.SparseTriples.board_card ∅ (formula m)
  _ ≤ 6 * (11 * (m+1)^2) := Nat.mul_le_mul_left 6 (slot_count_le m)
  _ = _ := by ring

/-- A fixed degree-three board realizes perfect matching by allowing one
distinguished row per input edge. On any cover, its cost counts the
disallowed selected edges of the decoded perfect matching. -/
theorem exists_matching_occurrence_gap_wires (m : ℕ) (even : Even (m + 1)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (s : ℕ) (hs : 0 < s) (K : PEqualNP.Outside.L_meta_61145.Switch h s)
      (σ : ↥(occurrenceBoard hs K (formula m)) → Bool ⊕ Fin (Fintype.card (Edge (m + 1)))),
      let A := occurrenceBoard hs K (formula m)
      0 < A.card ∧ A.card ≤ 3234 * 2 ^ h * (m + 1) ^ 2 ∧ NoShort h A ∧ HasSpareComponents A ∧
      (∀ i j, (degreeFiber A i j).card ≤ 3) ∧ Satisfiable (perfectCNF A) ∧
      (∀ X, (∑ t : ↥A, zeroCosts (enabled σ X) t) ≤ (Fintype.card (Edge (m + 1)) : ℝ)) ∧
      (∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF A) ∧
        weightedScore (zeroCosts (enabled σ X)) (point flags) = 0) ∧
      ∀ d X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF A) →
        (d : ℝ) ≤ weightedScore (zeroCosts (enabled σ X)) (point flags) := by
  classical
  obtain ⟨s, hs, switchBound, ⟨K⟩⟩ := switch_exists h hTwo
  let F := formula m
  let A := occurrenceBoard hs K F
  let tap : Edge (m + 1) ↪ ↥A := ⟨fun e => PerfectCover.tap hs K F (edgeIndex m e),
    (PerfectCover.tap_injective hs K F).comp (edgeIndex m).injective⟩
  have variablePos : 0 < Fintype.card (Var m) := by rw [variable_count]; positivity
  have nonempty : 0 < A.card :=
    Finset.card_pos.mpr ⟨_, (PerfectCover.tap hs K F ⟨0, variablePos⟩).property⟩
  have sat := source_satisfiable_even m even
  obtain ⟨girth, degree, geometryCap⟩ := occurrence_board_geometry hs K F
  have rawCap : count ∅ F ≤ 66 * (m + 1) ^ 2 := matching_occurrence_raw_count_le m
  have blockCap : 6 * s + 1 ≤ 49 * 2 ^ h := by
    have powPos : 0 < (2 : ℕ) ^ h := by positivity
    omega
  have rows : A.card ≤ 3234 * 2 ^ h * (m + 1) ^ 2 := calc
    _ ≤ (6*s+1) * count ∅ F := geometryCap
    _ ≤ (49 * 2 ^ h) * (66 * (m + 1) ^ 2) := Nat.mul_le_mul blockCap rawCap
    _ = _ := by ring
  refine ⟨s, hs, K, matchingWires tap, nonempty, rows, girth, occurrence_has_spare_components hs K F,
    degree, occurrence_board_satisfiable hs K F sat, sum_matching_wire_costs_le tap, ?_, ?_⟩
  · rintro X ⟨chosen, perfect, permits⟩
    obtain ⟨flags, valid, readBits⟩ := source_lifts_perfect hs K F (fillEncoded m chosen)
      (fillEncoded_satisfies perfect)
    change ↥A → Bool at flags
    have tracks (e : Edge (m + 1)) : flags (tap e) = chosen e :=
      (readBits (edgeIndex m e)).trans (congrFun (read_fillEncoded m chosen) e)
    have none : matchingMissingEdges (fun e => flags (tap e)) X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e hit
      obtain ⟨picked, off⟩ := (Finset.mem_filter.mp hit).2
      exact Bool.noConfusion ((permits e ((tracks e).symm.trans picked)).symm.trans off)
    refine ⟨flags, valid, ?_⟩
    rw [matching_wire_score_eq_missing, none]
    simp
  · intro d X missing flags valid
    let α := fun i => flags (PerfectCover.tap hs K F i)
    have source := perfect_reads_source_of_sat hs K F sat flags valid
    have perfect : PerfectFlag (read m α) := ((source_satisfies_iff m α).mp source).1
    have bound := missing (read m α) perfect
    rw [matching_wire_score_eq_missing]
    have same : (fun e => flags (tap e)) = read m α := rfl
    rw [same]
    exact_mod_cast bound

/-- The occurrence wire construction phrased using only its resulting board. -/
theorem exists_matching_gap_cost_core (m : ℕ) (even : Even (m + 1)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (A : Finset Triple) (σ : ↥A → Bool ⊕ Fin (Fintype.card (Edge (m + 1)))),
      0 < A.card ∧ A.card ≤ 3234 * 2 ^ h * (m + 1) ^ 2 ∧ NoShort h A ∧ HasSpareComponents A ∧
      (∀ i j, (degreeFiber A i j).card ≤ 3) ∧ Satisfiable (perfectCNF A) ∧
      (∀ X, (∑ t : ↥A, zeroCosts (enabled σ X) t) ≤ (Fintype.card (Edge (m + 1)) : ℝ)) ∧
      (∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF A) ∧
        weightedScore (zeroCosts (enabled σ X)) (point flags) = 0) ∧
      ∀ d X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF A) →
        (d : ℝ) ≤ weightedScore (zeroCosts (enabled σ X)) (point flags) := by
  obtain ⟨s, hs, K, σ, core⟩ := exists_matching_occurrence_gap_wires m even h hTwo
  exact ⟨occurrenceBoard hs K (formula m), σ, core⟩

end PEqualNP.ResolutionCover.MatchingStarCNF
