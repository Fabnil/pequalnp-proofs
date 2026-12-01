import ClockPulseGeometry
import ThirdRankProfile

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

open scoped BigOperators

variable {n M K w : ℕ} {I : Type*} [Fintype I]
variable {h : (Fin n → Bool) → Bool}
variable {F : I → ClockPulseWord n M → Bool} {R : I → ClockPulseWord n M → ℕ} {mass : I → ℝ}

theorem clockPulse_mean_anchors (prof : ThirdRankProfile (clockPulseTarget h) F R mass K)
    (shape : M = 3*K) (large : 3 ≤ M) (positive : 0 < w) (within : w ≤ 2*M-5)
    {C : Word n 1} (pulse : target h C = true) :
    let q := clockPulsePairCount w
    meanRank R mass (clockPulseA n M w) = ((q : ℝ)+1)/3 ∧
    meanRank R mass (clockPulseB n M w) = ((q : ℝ)+2)/3 := by
  let q := clockPulsePairCount w
  have qpos : 0 < q := by unfold q clockPulsePairCount; omega
  have qcap : q ≤ M-2 := clockPulsePairCount_le large within
  obtain ⟨bounds,ordered,first⟩ := clockPulseBefore_data h within
  have beforeGap := prof.mean_gap_of_bottom_drops qpos (clockPulseA n M w)
    (clockPulseBeforeLeft n M w) (clockPulseBeforeRight n M w)
    (fun i => (bounds i).2.1) (fun i => (bounds i).2.2.1) ordered
    (fun i => (bounds i).2.2.2.1) (fun i => (bounds i).2.2.2.2) first
  have suffix := prof.mean_gap_of_drops (clockPulseAfter h large within)
  have casts : ((M-2-q : ℕ) : ℝ)+(q : ℝ)+2 = (M : ℝ) := by
    exact_mod_cast (show M-2-q+q+2=M by omega)
  have cap := prof.mean_le_cap (fun _ => true)
  have min := prof.mean_nonneg (fun _ => false)
  have middle : 1/3 ≤ meanRank R mass (clockPulseB n M w)-meanRank R mass (clockPulseA n M w) := by
    rcases Nat.mod_two_eq_zero_or_one w with even | odd
    · exact prof.mean_gap_of_one_drop le_rfl (clockPulseA_le_at C) (clockPulseAt_le_B C)
        ((clockPulseTarget_A h within).trans (decide_eq_true even))
        ((clockPulseTarget_of_pulse within pulse).trans (decide_eq_false (by omega)))
    · exact prof.mean_gap_of_one_drop (clockPulseA_le_at C) (clockPulseAt_le_B C) le_rfl
        ((clockPulseTarget_of_pulse within pulse).trans (decide_eq_true odd))
        ((clockPulseTarget_B h within).trans (decide_eq_false (by omega)))
  have realShape : (M : ℝ) = 3*(K : ℝ) := by exact_mod_cast shape
  change ((q : ℝ)+1)/3 ≤ _ at beforeGap
  change ((M-2-q : ℕ) : ℝ)/3 ≤ _ at suffix
  constructor <;> linarith

/-- Each block has a unit rank rise with mass one third. At the
pulse itself the rank matches the right anchor on even clocks and the
left anchor on odd clocks. -/
theorem clockPulse_saturation (prof : ThirdRankProfile (clockPulseTarget h) F R mass K)
    (shape : M = 3*K) (large : 3 ≤ M) (positive : 0 < w) (within : w ≤ 2*M-5)
    {C : Word n 1} (pulse : target h C = true) :
    (∑ j, if R j (clockPulseA n M w) < R j (clockPulseB n M w) then mass j else 0) = 1/3 ∧
    ∀ j, 0 < mass j →
      R j (clockPulseAt M w C) = (if w % 2 = 0 then R j (clockPulseB n M w) else R j (clockPulseA n M w)) ∧
      R j (clockPulseB n M w) ≤ R j (clockPulseA n M w)+1 := by
  obtain ⟨a,b⟩ := clockPulse_mean_anchors prof shape large positive within pulse
  have maximal : meanRank R mass (clockPulseB n M w)-meanRank R mass (clockPulseA n M w) ≤
      1-(1/3 : ℝ)-1/3 := by linarith
  rcases Nat.mod_two_eq_zero_or_one w with even | odd
  · obtain ⟨frequency,rank⟩ := prof.saturation_of_drop le_rfl (clockPulseA_le_at C) (clockPulseAt_le_B C)
      ((clockPulseTarget_A h within).trans (decide_eq_true even))
      ((clockPulseTarget_of_pulse within pulse).trans (decide_eq_false (by omega)))
      (prof.error _) (prof.error _) maximal
    refine ⟨by linarith,fun j live => ?_⟩
    simpa only [even,ite_true] using (rank j live).2
  · obtain ⟨frequency,rank⟩ := prof.saturation_of_drop (clockPulseA_le_at C) (clockPulseAt_le_B C) le_rfl
      ((clockPulseTarget_of_pulse within pulse).trans (decide_eq_true odd))
      ((clockPulseTarget_B h within).trans (decide_eq_false (by omega)))
      (prof.error _) (prof.error _) maximal
    refine ⟨by linarith,fun j live => ?_⟩
    have notEven : w % 2 ≠ 0 := by omega
    exact ⟨by simpa only [notEven,ite_false] using (rank j live).1,(rank j live).2.2⟩

/-- A rank rise identifies one exact projection of the probe function. -/
theorem clockPulse_probe_of_rise (prof : ThirdRankProfile (clockPulseTarget h) F R mass K)
    (shape : M = 3*K) (large : 3 ≤ M) (positive : 0 < w) (within : w ≤ 2*M-5)
    {C : Word n 1} (pulse : target h C = true) {j : I} (live : 0 < mass j)
    (crosses : R j (clockPulseA n M w) < R j (clockPulseB n M w)) (z : Fin n → Bool) :
    decide (R j (clockPulseA n M w) < R j (clockPulsePivot M w z)) = h z := by
  obtain ⟨a,b⟩ := clockPulse_mean_anchors prof shape large positive within pulse
  have above : clockPulseA n M w ≤ clockPulsePivot M w z := clockPulseA_le_pivot M w z
  have below : clockPulsePivot M w z ≤ clockPulseB n M w := clockPulsePivot_le_B M w z
  have le := prof.mean_mono below
  have ge := prof.mean_mono above
  cases hv : h z
  · obtain ⟨active,order⟩ := clockPulse_right_point hv
    let Y := clockPulseAt M w (rightPath 1 z 0)
    have step : clockPulsePivot M w z ≤ Y := clockPulseAt_le order le_rfl
    have final : Y ≤ clockPulseB n M w := clockPulseAt_le_B _
    have drop : 1/3 ≤ meanRank R mass (clockPulseB n M w)-meanRank R mass (clockPulsePivot M w z) := by
      rcases Nat.mod_two_eq_zero_or_one w with even | odd
      · exact prof.mean_gap_of_one_drop le_rfl step final
          ((clockPulseTarget_pivot h within z).trans (decide_eq_true even))
          ((clockPulseTarget_of_pulse within active).trans (decide_eq_false (by omega)))
      · exact prof.mean_gap_of_one_drop step final le_rfl
          ((clockPulseTarget_of_pulse within active).trans (decide_eq_true odd))
          ((clockPulseTarget_B h within).trans (decide_eq_false (by omega)))
    have equal : meanRank R mass (clockPulseA n M w) = meanRank R mass (clockPulsePivot M w z) := by
      linarith
    rw [← prof.live_rank_eq_of_mean_eq above equal live]
    exact decide_eq_false (lt_irrefl _)
  · obtain ⟨active,order⟩ := clockPulse_left_point hv
    let X := clockPulseAt M w (leftPath 1 z 0)
    have initial : clockPulseA n M w ≤ X := clockPulseA_le_at _
    have step : X ≤ clockPulsePivot M w z := clockPulseAt_le order le_rfl
    have drop : 1/3 ≤ meanRank R mass (clockPulsePivot M w z)-meanRank R mass (clockPulseA n M w) := by
      rcases Nat.mod_two_eq_zero_or_one w with even | odd
      · exact prof.mean_gap_of_one_drop le_rfl initial step
          ((clockPulseTarget_A h within).trans (decide_eq_true even))
          ((clockPulseTarget_of_pulse within active).trans (decide_eq_false (by omega)))
      · exact prof.mean_gap_of_one_drop initial step le_rfl
          ((clockPulseTarget_of_pulse within active).trans (decide_eq_true odd))
          ((clockPulseTarget_pivot h within z).trans (decide_eq_false (by omega)))
    have equal : meanRank R mass (clockPulsePivot M w z) = meanRank R mass (clockPulseB n M w) := by
      linarith
    rw [prof.live_rank_eq_of_mean_eq below equal live]
    exact decide_eq_true crosses

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
