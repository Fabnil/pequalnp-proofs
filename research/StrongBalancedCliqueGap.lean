import BalancedBinaryCost
import BalancedConnectedExtension
import BalancedWeights
import CodeBoardGap
import OccurrenceSparePorts

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823 (Cmp)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.MonotoneMatching (Edge)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open BinaryWeights (oneTwoProbe oneTwoProbe_range cliqueDecision)
open ConnectedGap (BoardConnected HasSpareComponents occurrence_has_spare_components)
open BalancedSlice (BalancedInput exists_balanced_connected_extension half_padding_count)
open Polynomial
open scoped BigOperators

noncomputable def strongBalancedRows : Polynomial ℕ :=
  32 * (strongEncodingRows + 1) * strongEncodingRows

/-- A fixed connected board and a balanced probe for each input graph. -/
structure StrongBalancedCliqueGap {n : ℕ} (k : Fin (n+1)) where
  Ports : Type
  board : Finset Triple
  wires : ↥board → Bool ⊕ Ports
  prepare : (Edge n → Bool) → Ports → Bool
  baseline : ℕ
  bonus : ℕ
  baseline_le : baseline ≤ 2 * board.card
  bonus_pos : 0 < bonus
  bonus_le : bonus ≤ board.card
  rows_le_bonus : board.card ≤ 121 * bonus
  rows : board.card ≤ strongBalancedRows.eval n
  connected : BoardConnected board
  girth : NoShort (board.card.log2 / 2) board
  even : Even board.card
  degree : ∀ i j, (degreeFiber board i j).card ≤ 3
  possible : Satisfiable (perfectCNF board)
  preprocessing : Cmp (Edge n) Ports (strongEncodingGates.eval n) prepare
  balanced : ∀ x, BalancedInput board (oneTwoProbe wires (prepare x))
  yes : ∀ x, cliqueDecision k x = true → ∃ flags, Satisfies flags (perfectCNF board) ∧
    (baseline : ℝ) + bonus ≤ weightedScore (oneTwoProbe wires (prepare x)) (point flags)
  no : ∀ x, cliqueDecision k x = false → ∀ flags, Satisfies flags (perfectCNF board) →
    weightedScore (oneTwoProbe wires (prepare x)) (point flags) ≤
      (baseline : ℝ) + 33 * (bonus : ℝ) / 64

theorem exists_strong_balanced_clique_gap (n : ℕ) (k : Fin (n+1)) :
    Nonempty (StrongBalancedCliqueGap k) := by
  classical
  let L := (strongEncodingRows.eval n + 1).log2
  let h := 3 + L
  obtain ⟨E, spare, sourceCap, bonusFour, sourceTotal, sourceNo⟩ :=
    strong_code_clique_gap_encodings_with_total HasSpareComponents occurrence_has_spare_components
      n k h (by dsimp [h]; omega)
  have sourceNonempty := E.gap.nonzero.trans_le E.gap.bonus_le
  obtain ⟨D, ⟨extension⟩, lower, upper, even, connected, long, degree⟩ :=
    exists_balanced_connected_extension E.board sourceNonempty spare E.degree E.girth
  have original_le : E.board.card ≤ D.card := Finset.card_le_card extension.included
  have nonempty : D.card ≠ 0 := by omega
  have four : D.card ≤ 4 * E.board.card := by have := E.gap.bonus_le; omega
  have rowCap : D.card ≤ 4 * (2^h * strongEncodingRows.eval n) :=
    four.trans (Nat.mul_le_mul_left 4 E.rows)
  have rowsLt : strongEncodingRows.eval n < 2^(L+1) := (Nat.lt_succ_self _).trans Nat.lt_log2_self
  have power : D.card ≤ 2^(2*h) := calc
    _ ≤ 4 * (2^h * strongEncodingRows.eval n) := rowCap
    _ ≤ 4 * (2^h * 2^(L+1)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ rowsLt.le)
    _ = 2^(2*h) := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_add 2 h (L+1), ← pow_add 2 2 (h+(L+1))]
      congr 1
      dsimp [h]
      omega
  have girth := noShort_of_card_le_pow nonempty (by decide : 0<2) power long
  have cap : D.card ≤ strongBalancedRows.eval n := calc
    _ ≤ 4 * (2^h * strongEncodingRows.eval n) := rowCap
    _ = 32 * 2^L * strongEncodingRows.eval n := by
      dsimp only [h]
      rw [pow_add, show (2:ℕ)^3 = 8 by decide]
      ring
    _ ≤ 32 * (strongEncodingRows.eval n + 1) * strongEncodingRows.eval n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.log2_self_le (by omega)))
    _ = _ := by simp [strongBalancedRows, Polynomial.eval_mul]
  have available := half_padding_count (T := E.board.card) (D := D.card) lower even E.gap.bonus_le
  have room : D.card/2 - E.bonus ≤ (D \ E.board).card := by
    rw [Finset.card_sdiff_of_subset extension.included]
    exact available.1
  obtain ⟨H, subset, card⟩ := Finset.exists_subset_card_eq room
  let wires := extension.probeWires H E.wires
  let baseline := E.q + extension.addedScore H
  have baseline_le : baseline ≤ 2 * D.card := by
    have weight_le := extension.addedScore_le H
    have base := E.gap.base_le
    dsimp [baseline]
    omega
  refine ⟨⟨E.Ports, D, wires, E.prepare, baseline, E.bonus, baseline_le, E.gap.nonzero,
    E.gap.bonus_le.trans original_le, by omega, cap, connected, girth, even, degree,
    extension.satisfiable E.possible, E.preprocessing, ?_, ?_, ?_⟩⟩
  · intro x
    refine ⟨oneTwoProbe_range wires (E.prepare x), ?_⟩
    change (∑ t : ↥D, oneTwoProbe (extension.probeWires H E.wires) (E.prepare x) t) =
      ((D.card + D.card / 2 : ℕ) : ℝ)
    rw [extension.probe_sum_extend H subset E.wires (E.prepare x), sourceTotal x]
    have half : E.bonus + H.card = D.card/2 := by omega
    have mass : E.board.card + E.bonus + (D.card - E.board.card) + H.card = D.card + D.card/2 := by omega
    exact_mod_cast mass
  · intro x accepted
    obtain ⟨flags, valid, score⟩ := E.gap.yes x accepted
    refine ⟨extension.extend flags, extension.extend_satisfies valid, ?_⟩
    dsimp [wires]
    rw [extension.probe_score_extend H E.wires (E.prepare x) _ (extension.extend_satisfies valid),
      extension.restrict_extend]
    dsimp [baseline]
    push_cast
    linarith only [score]
  · intro x rejected flags valid
    have score := sourceNo x rejected (extension.restrict flags) (extension.restrict_satisfies valid)
    dsimp [wires]
    rw [extension.probe_score_extend H E.wires (E.prepare x) flags valid]
    dsimp [baseline]
    push_cast
    linarith only [score]

end PEqualNP.ResolutionCover.RationalSimulation
