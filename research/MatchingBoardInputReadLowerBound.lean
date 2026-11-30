import MatchingBoardUnusedProbes
import BalancedMinPlusRepairLowerBound
import MatchingUnusedRadius

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.MonotoneMatching (Edge)
open BinaryWeights (enabled)
open MinPlus (zeroCosts)

/-- Below the matching size bound, exact balanced optimization leaves fewer
than one probe width of the globally unused rows unread. -/
theorem MatchingBoardUnusedProbes.exact_min_plus_read_tradeoff {m r d L s : ℕ}
    (Q : MatchingBoardUnusedProbes m r) (C : MinPlus.Circuit ↥Q.board s)
    (dPos : 1 ≤ d) (hard : ∀ a, MatchingGapMonotone m d a → L ≤ a)
    (exact : ExactBalancedCost Q.board (fun x => C.eval x C.output)) :
    L ≤ 2*s*(d+1)^2 ∨
      (Q.unusedRows \ C.inputRows).card < Fintype.card (Edge (m+1))+1 ∧
      Q.board.card ≤ 1440*(Q.unusedRows ∩ C.inputRows).card := by
  by_cases enough : L ≤ 2*s*(d+1)^2
  · exact Or.inl enough
  have room : Fintype.card (Edge (m+1))+1 ≤ Q.unusedRows.card := by
    have wide := Q.widthRoom
    have unused := Q.unusedLower
    omega
  obtain ⟨_,e,_,eLe,_,_,_,all⟩ := balanced_min_plus_overestimate_on_unused_rows Q.wires Q.unusedRows
    Q.band room Q.charged Q.unused Q.positive Q.yes (Q.no d) hard C exact.positive_on_zero_band
    (lt_of_not_ge enough)
  have threshold : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast dPos
  have read := card_inputRows_inter_of_subset_load C Q.unusedRows (e := e) (fun S sub size => by
    have load := (all S sub size).2.2.2.2
    exact Nat.cast_pos.mp ((sub_nonneg.mpr threshold).trans_lt load))
  have split := Finset.card_sdiff_add_card_inter Q.unusedRows C.inputRows
  have upper := Q.rowUpper
  have unused := Q.unusedLower
  have wide := Q.widthRoom
  exact Or.inr ⟨by omega, by omega⟩

/-- A small total multiplicity on the globally unused coordinates also
forces the exponential matching bound, even with the exact half promise. -/
theorem MatchingBoardUnusedProbes.exact_min_plus_lower_of_unused_load {m r d L s : ℕ}
    (Q : MatchingBoardUnusedProbes m r) (C : MinPlus.Circuit ↥Q.board s)
    (hard : ∀ a, MatchingGapMonotone m d a → L ≤ a)
    (exact : ExactBalancedCost Q.board (fun x => C.eval x C.output))
    (cap : C.inputLoad (fun t => decide (t ∈ Q.unusedRows)) C.output < d) : L ≤ 2*s*(d+1)^2 := by
  by_contra! small
  have room : Fintype.card (Edge (m+1))+1 ≤ Q.unusedRows.card := by
    have wide := Q.widthRoom
    have unused := Q.unusedLower
    omega
  obtain ⟨X,e,_,_,overshoot,_,⟨S,sub,size⟩,all⟩ := balanced_min_plus_overestimate_on_unused_rows
    Q.wires Q.unusedRows Q.band room Q.charged Q.unused Q.positive Q.yes (Q.no d) hard C
    exact.positive_on_zero_band small
  have near := (all S sub size).2.2.2.1
  have diff := C.eval_le_eval_add_inputLoad (fun t => decide (t ∈ Q.unusedRows))
    (x := zeroCosts (enabled Q.wires X)) (y := zeroCosts (allowOnRows S (enabled Q.wires X)))
    (fun t => by
      by_cases hit : t ∈ S
      · have mem := sub hit
        simp [zeroCosts, allowOnRows, hit, mem, Q.charged X t mem]
      · have same : allowOnRows S (enabled Q.wires X) t = enabled Q.wires X t := by
          simp [allowOnRows, hit]
        by_cases mem : t ∈ Q.unusedRows <;> simp [zeroCosts, same, mem]) C.output
  have capReal : (C.inputLoad (fun t => decide (t ∈ Q.unusedRows)) C.output : ℝ)+1 ≤ (d:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt cap
  linarith only [near, diff, capReal, overshoot]

/-- A polynomial-size board suffices for the unused-row lower bounds. The
Boolean matching promise lower bound remains an explicit hypothesis. -/
theorem exists_polynomial_board_with_unused_read_lower (m d L : ℕ) (even : Even (m+1))
    (dPos : 1 ≤ d) (hard : ∀ a, MatchingGapMonotone m d a → L ≤ a) :
    ∃ (r : ℕ) (Q : MatchingBoardUnusedProbes m r),
      Q.board.card ≤ (720*12^24)*(m+1)^5 ∧
      ∀ s (C : MinPlus.Circuit ↥Q.board s), ExactBalancedCost Q.board (fun x => C.eval x C.output) →
        (L ≤ 2*s*(d+1)^2 ∨ (Q.unusedRows \ C.inputRows).card < Fintype.card (Edge (m+1))+1 ∧
          Q.board.card ≤ 1440*(Q.unusedRows ∩ C.inputRows).card) ∧
        (C.inputLoad (fun t => decide (t ∈ Q.unusedRows)) C.output < d → L ≤ 2*s*(d+1)^2) := by
  obtain ⟨r,large,fits,upper⟩ := exists_polynomial_matching_radius (m+1) (Nat.succ_pos _)
  obtain ⟨Q⟩ := exists_matching_board_unused_probes m r even large fits
  exact ⟨r,Q,Q.rowUpper.trans upper,fun _ C exact =>
    ⟨Q.exact_min_plus_read_tradeoff C dPos hard exact, Q.exact_min_plus_lower_of_unused_load C hard exact⟩⟩

end PEqualNP.ResolutionCover.RationalSimulation
