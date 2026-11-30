import MinPlusRepairBranchCount
import MatchingBoardInputReadLowerBound

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.MonotoneMatching (Edge)
open MinPlus (Branch zeroCosts)
open BinaryWeights (enabled)

/-- Below the Boolean matching bound, a bounded coefficient on the unused
rows forces many global choices at the minimum gates. -/
theorem MatchingBoardUnusedProbes.balanced_min_gate_repair_tradeoff {m r d L s K q : ℕ}
    (Q : MatchingBoardUnusedProbes m r) (C : MinPlus.Circuit ↥Q.board s)
    (hard : ∀ a, MatchingGapMonotone m d a → L ≤ a)
    (exact : ExactBalancedCost Q.board (fun x => C.eval x C.output))
    (qPos : 0 < q) (need : K*(q-1) < d)
    (cap : ∀ b : Branch C, ∀ t ∈ Q.unusedRows, (C.branchForm b C.output).coeff t ≤ K) :
    L ≤ 2*s*(d+1)^2 ∨ ∃ e : ℕ, q ≤ e ∧ e ≤ Fintype.card (Edge (m+1))+1 ∧
      Q.unusedRows.card.choose e ≤ 2^C.minimumCount*(q+1)*(Q.unusedRows.card-q).choose (e-q) ∧
      Q.unusedRows.card^q ≤ 2^C.minimumCount*(q+1)*e^q := by
  by_cases enough : L ≤ 2*s*(d+1)^2
  · exact Or.inl enough
  have room : Fintype.card (Edge (m+1))+1 ≤ Q.unusedRows.card := by
    have wide := Q.widthRoom
    have unused := Q.unusedLower
    omega
  obtain ⟨X,e,_,eLe,overshot,_,_,restore⟩ := balanced_min_plus_overestimate_on_unused_rows
    Q.wires Q.unusedRows Q.band room Q.charged Q.unused Q.positive Q.yes (Q.no d) hard C
    exact.positive_on_zero_band (lt_of_not_ge enough)
  have repaired (R : Finset ↥Q.board) (sub : R ⊆ Q.unusedRows) (size : R.card = e) :
      C.eval (zeroCosts (allowOnRows R (enabled Q.wires X))) C.output = 1 := by
    have h := restore R sub size
    exact le_antisymm h.2.2.2.1 h.2.2.1
  have eFits := eLe.trans room
  obtain ⟨qe, count⟩ := min_plus_minimum_count_of_repairs C (enabled Q.wires X) Q.unusedRows
    qPos need eFits (Q.charged X) overshot repaired cap
  exact Or.inr ⟨e,qe,eLe,count,repair_pow_le_of_choose_bound qe eFits count⟩

/-- The first power already forces a logarithmic bound without a per-row
coefficient hypothesis. -/
theorem MatchingBoardUnusedProbes.balanced_min_gate_log_tradeoff {m r d L s : ℕ}
    (Q : MatchingBoardUnusedProbes m r) (C : MinPlus.Circuit ↥Q.board s)
    (hard : ∀ a, MatchingGapMonotone m d a → L ≤ a)
    (exact : ExactBalancedCost Q.board (fun x => C.eval x C.output)) (dPos : 0 < d) :
    L ≤ 2*s*(d+1)^2 ∨ Q.unusedRows.card ≤ 2^(C.minimumCount+1)*(Fintype.card (Edge (m+1))+1) := by
  let K := Q.unusedRows.sup (fun t => C.inputLoad (fun v => decide (v=t)) C.output)
  have cap (b : Branch C) (t) (hit : t ∈ Q.unusedRows) : (C.branchForm b C.output).coeff t ≤ K :=
    (C.branchCoeff_le_inputLoad b t C.output).trans
      (Finset.le_sup (f := fun a => C.inputLoad (fun v => decide (v=a)) C.output) hit)
  rcases Q.balanced_min_gate_repair_tradeoff C hard exact (q := 1) (by decide)
    (by simpa only [Nat.sub_self, Nat.mul_zero] using dPos) cap with lower | ⟨e,_,eLe,_,power⟩
  · exact Or.inl lower
  · apply Or.inr
    rw [pow_succ]
    have simpler : Q.unusedRows.card ≤ 2^C.minimumCount*2*e := by simpa only [pow_one, Nat.reduceAdd] using power
    exact simpler.trans (Nat.mul_le_mul_left _ eLe)

/-- A polynomial-size high-girth family supports the quantitative bound on
the number of minimum gates on the exact half layer. -/
theorem exists_polynomial_board_with_minimum_count_lower (m d L : ℕ) (even : Even (m+1))
    (hard : ∀ a, MatchingGapMonotone m d a → L ≤ a) :
    ∃ (r : ℕ) (Q : MatchingBoardUnusedProbes m r),
      Q.board.card ≤ (720*12^24)*(m+1)^5 ∧
      ∀ s (C : MinPlus.Circuit ↥Q.board s), ExactBalancedCost Q.board (fun x => C.eval x C.output) →
        ∀ K q, 0 < q → K*(q-1) < d →
          (∀ b : Branch C, ∀ t ∈ Q.unusedRows, (C.branchForm b C.output).coeff t ≤ K) →
          L ≤ 2*s*(d+1)^2 ∨ ∃ e : ℕ, q ≤ e ∧ e ≤ Fintype.card (Edge (m+1))+1 ∧
            Q.unusedRows.card.choose e ≤ 2^C.minimumCount*(q+1)*(Q.unusedRows.card-q).choose (e-q) ∧
            Q.unusedRows.card^q ≤ 2^C.minimumCount*(q+1)*e^q := by
  obtain ⟨r,large,fits,upper⟩ := exists_polynomial_matching_radius (m+1) (Nat.succ_pos _)
  obtain ⟨Q⟩ := exists_matching_board_unused_probes m r even large fits
  exact ⟨r,Q,Q.rowUpper.trans upper,fun _ C exact _ _ qPos need cap =>
    Q.balanced_min_gate_repair_tradeoff C hard exact qPos need cap⟩

end PEqualNP.ResolutionCover.RationalSimulation
