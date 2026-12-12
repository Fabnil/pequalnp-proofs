import OrderedShiftEnvelope

namespace PEqualNP.Research.OrderedRankTwoProbeCertificates

open OrderedShiftEnvelope

/-- An always-forced top probe has a rejection certificate using the start
or one prefix peak. States are in coordinates relative to the signed walk. -/
theorem forced_bad_iff_prefix_certificate
    (width finish start probe preMin preMax sufMax fullMin : ℤ)
    (minBound : fullMin ≤ preMin) (endBound : finish ≤ sufMax)
    (nonconstant : -fullMin < width - max preMax sufMax)
    (safe : clip (-fullMin) (width - max preMax sufMax) start + finish < width)
    (forced : clip (-preMin) (width - preMax) start = probe ∨
      sufMax = finish ∧ width - finish ≤ probe) :
    (sufMax = finish ∧ width - finish ≤ probe) ↔
      width - finish ≤ probe ∧ (start < probe ∨ finish < preMax) := by
  constructor
  · rintro ⟨peak, clearance⟩
    refine ⟨clearance, ?_⟩
    by_cases low : start < probe
    · exact Or.inl low
    · right
      by_contra! bounded
      have upper : max preMax sufMax = finish := by
        rw [peak, max_eq_right bounded]
      have result : clip (-fullMin) (width - finish) start = width - finish := by
        apply min_eq_left
        exact (show width - finish ≤ start by omega).trans (le_max_right _ _)
      rw [upper, result] at safe
      omega
  · rintro ⟨clearance, before | above⟩
    · rcases forced with hit | bad
      · have cap := le_max_right preMax sufMax
        have floor : -preMin < probe := by omega
        have below : clip (-preMin) (width - preMax) start < probe :=
          lt_of_le_of_lt (min_le_right _ _) (max_lt floor before)
        omega
      · exact bad
    · rcases forced with hit | bad
      · have below : clip (-preMin) (width - preMax) start ≤ width - preMax := min_le_left _ _
        omega
      · exact bad

/-- Exactly one scan reaches the high level. Its side of the probe determines
the forced label there, while the start always finishes below the top. -/
theorem separated_peaks_safe_and_forced (width height preMax sufMax : ℤ)
    (room : height < width)
    (exclusive : (preMax = height ∧ sufMax < height) ∨
      (preMax < height ∧ sufMax = height)) :
    let probe := width - height + 1
    let reached := clip 0 (width - preMax) probe
    let finish := fun state => clip 0 (width - sufMax) state + height - 1
    finish reached = width - 1 ∧ (reached = probe ↔ sufMax = height) ∧
      (finish probe = width ↔ preMax = height) := by
  dsimp only
  have floor : 0 ≤ width - height := by omega
  have probeFloor : 0 ≤ width - height + 1 := by omega
  rcases exclusive with ⟨prefixPeak, suffixLow⟩ | ⟨prefixLow, suffixPeak⟩
  · have prefixClip : clip 0 (width - preMax) (width - height + 1) = width - height := by
      rw [prefixPeak, clip, max_eq_right probeFloor, min_eq_left (by omega)]
    have suffixClip : clip 0 (width - sufMax) (width - height) = width - height :=
      clip_eq_self floor (by omega)
    have probeClip : clip 0 (width - sufMax) (width - height + 1) = width - height + 1 :=
      clip_eq_self probeFloor (by omega)
    rw [prefixClip, suffixClip, probeClip]
    omega
  · have prefixClip : clip 0 (width - preMax) (width - height + 1) = width - height + 1 :=
      clip_eq_self probeFloor (by omega)
    have suffixClip : clip 0 (width - sufMax) (width - height + 1) = width - height := by
      rw [suffixPeak, clip, max_eq_right probeFloor, min_eq_left (by omega)]
    rw [prefixClip, suffixClip]
    omega

theorem double_step_starts_even (value direction : ℤ)
    (unit : direction = 1 ∨ direction = -1)
    (start : 0 ≤ value ∧ value ≤ 2)
    (finish : 0 ≤ value + 2 * direction ∧ value + 2 * direction ≤ 2) :
    value % 2 = 0 := by
  rcases unit with up | down <;> omega

theorem height_from_parity_and_step (value next : ℤ) (up : Bool)
    (start : 0 ≤ value ∧ value ≤ 2) (finish : 0 ≤ next ∧ next ≤ 2)
    (step : next = value + (if up then 1 else -1)) :
    value = if value % 2 = 1 then 1 else if up then 0 else 2 := by
  cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
    split <;> omega

end PEqualNP.Research.OrderedRankTwoProbeCertificates

#print axioms PEqualNP.Research.OrderedRankTwoProbeCertificates.forced_bad_iff_prefix_certificate
#print axioms PEqualNP.Research.OrderedRankTwoProbeCertificates.separated_peaks_safe_and_forced
#print axioms PEqualNP.Research.OrderedRankTwoProbeCertificates.double_step_starts_even
#print axioms PEqualNP.Research.OrderedRankTwoProbeCertificates.height_from_parity_and_step
