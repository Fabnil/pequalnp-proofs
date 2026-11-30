import BoundedComplementPrecision

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.MonotoneMatching (Edge IsClique clique_weight_board)
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open Polytope (point selectedCoordinates weightedScore)
open scoped BigOperators

/-- Additive approximation of the maximum perfect-cover score on weights 1 and 2. -/
def ApproximatesOneTwo (B : Finset Triple) (F : (↥B → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ w, (∀ t, w t = 1 ∨ w t = 2) →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ F w + ε) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ weightedScore w (point b) + ε

noncomputable def oneTwoProbe {U V : Type} (wires : V → Bool ⊕ U) (x : U → Bool) : V → ℝ :=
  fun t => 1 + point (enabled wires x) t

theorem oneTwoProbe_range {U V : Type} (wires : V → Bool ⊕ U) (x : U → Bool) (t : V) :
    oneTwoProbe wires x t = 1 ∨ oneTwoProbe wires x t = 2 := by
  cases h : enabled wires x t <;> norm_num [oneTwoProbe, point, h]

theorem one_add_score_of_perfect (B : Finset Triple) (q : ℕ)
    (bank : (B.image (fun t => t 0)).card = q) (w : ↥B → ℝ) (b : ↥B → Bool)
    (valid : Satisfies b (perfectCNF B)) :
    weightedScore (fun t => 1 + w t) (point b) = (q : ℝ) + weightedScore w (point b) := by
  have card : (selectedCoordinates b).card = q := (card_selected_eq_of_perfect B b valid).trans bank
  have mass : (∑ t, point b t) = (q : ℝ) := by
    calc
      _ = ∑ t ∈ selectedCoordinates b, (1 : ℝ) := by
        rw [selectedCoordinates, Finset.sum_filter]
        exact Finset.sum_congr rfl fun t _ => rfl
      _ = _ := by simp [card]
  simp only [weightedScore, add_mul, one_mul, Finset.sum_add_distrib, mass]

/-- Shifting every row weight by one shifts the optimum on r copies by r times
the common cardinality of a perfect cover on the original board. -/
theorem copied_one_two_score_threshold {U : Type} (r : ℕ) (B : Finset Triple) (q : ℕ)
    (bank : (B.image (fun t => t 0)).card = q) (wires : ↥B → Bool ⊕ U)
    (F : (↥(matchingCopies r B) → ℝ) → ℝ) (ε : ℝ) (gap : 2 * ε < (r : ℝ))
    (approx : ApproximatesOneTwo (matchingCopies r B) F ε) (x : U → Bool) :
    2 * (r : ℝ) * (q : ℝ) - (r : ℝ) / 2 ≤ F (oneTwoProbe (copyWires r B wires) x) ↔
      FullyEnabled B (enabled wires x) := by
  let G (w : ↥(matchingCopies r B) → ℝ) : ℝ := F (fun t => 1 + w t) - (r : ℝ) * (q : ℝ)
  have bankCopies : ((matchingCopies r B).image (fun t => t 0)).card = r * q := by
    rw [card_matchingCopies_shore, bank]
  have approxG : Approximates (matchingCopies r B) G ε := by
    intro w hw
    have range : ∀ t, 1 + w t = 1 ∨ 1 + w t = 2 := by
      intro t
      rcases hw t with h | h <;> norm_num [h]
    have score (b : ↥(matchingCopies r B) → Bool) (valid : Satisfies b (perfectCNF (matchingCopies r B))) :
        weightedScore (fun t => 1 + w t) (point b) = (r : ℝ) * (q : ℝ) + weightedScore w (point b) := by
      simpa only [Nat.cast_mul] using
        one_add_score_of_perfect (matchingCopies r B) (r * q) bankCopies w b valid
    obtain ⟨lower, b, valid, upper⟩ := approx (fun t => 1 + w t) range
    constructor
    · intro b hb
      have bound := lower b hb
      rw [score b hb] at bound
      change weightedScore w (point b) ≤ F (fun t => 1 + w t) - (r : ℝ) * (q : ℝ) + ε
      linarith only [bound]
    · refine ⟨b, valid, ?_⟩
      rw [score b valid] at upper
      change F (fun t => 1 + w t) - (r : ℝ) * (q : ℝ) ≤ weightedScore w (point b) + ε
      linarith only [upper]
  have binary := copied_score_threshold r B q bank wires G ε gap approxG x
  change (r : ℝ) * (q : ℝ) - (r : ℝ) / 2 ≤
      F (oneTwoProbe (copyWires r B wires) x) - (r : ℝ) * (q : ℝ) ↔
        FullyEnabled B (enabled wires x) at binary
  rw [← binary]
  constructor <;> intro bound <;> linarith only [bound]

/-- A fixed satisfiable degree-three board decides k-CLIQUE from its approximate
maximum score on positive weights 1 and 2. The threshold is strictly between
the two possible score ranges when the additive error is below one half. -/
theorem clique_one_two_threshold_board {n : ℕ} (k : Fin (n+1)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (wires : ↥B → Bool ⊕ Edge n) (q : ℕ),
      Fintype.card (Edge n) ≤ B.card ∧ B.card ≤ 5880 * 2 ^ h * (n+1) ^ 2 ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧ 0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (F : (↥B → ℝ) → ℝ) (ε : ℝ), ε < (1 : ℝ) / 2 → ApproximatesOneTwo B F ε →
        ∀ x : Edge n → Bool, 2 * (q : ℝ) - 1 / 2 ≤ F (oneTwoProbe wires x) ↔
          ∃ S, IsClique k x S := by
  obtain ⟨P, wires, q, inputCard, size, long, degree, sat, qPos, balanced, reads⟩ :=
    clique_weight_board k h hTwo
  have card : (matchingCopies 1 P).card = P.card := by rw [card_matchingCopies, one_mul]
  refine ⟨matchingCopies 1 P, copyWires 1 P wires, q, card.symm ▸ inputCard, card.symm ▸ size,
    noShort_matchingCopies 1 long, degree_matchingCopies 1 P degree,
    copies_satisfiable 1 P sat, qPos, ?_, ?_⟩
  · intro i
    rw [card_matchingCopies_shore, balanced i, one_mul]
  · intro F ε small approx x
    have scaled : 2 * ε < ((1 : ℕ) : ℝ) := by
      have bound : 2 * ε < (1 : ℝ) := by linarith only [small]
      simpa only [Nat.cast_one] using bound
    simpa only [Nat.cast_one, mul_one, one_mul] using
      (copied_one_two_score_threshold 1 P q (balanced 0) wires F ε scaled approx x).trans (reads x)

end PEqualNP.ResolutionCover.BinaryWeights
