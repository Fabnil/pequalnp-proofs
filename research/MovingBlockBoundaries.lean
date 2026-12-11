import Mathlib

namespace PEqualNP.Research.MovingBlockBoundaries

open scoped BigOperators

/-- If each clock opens at most `cap` boundaries and every boundary opened
at all is opened on at least a `1 / factor` fraction of clocks, the union
has at most `factor * cap` boundaries. -/
theorem union_card_le_of_uniform_occurrence {τ ι : Type*} [DecidableEq ι]
    (clocks : Finset τ) (opened : τ → Finset ι) (factor cap : ℕ)
    (bounded : ∀ t ∈ clocks, (opened t).card ≤ cap)
    (dense : ∀ b ∈ clocks.biUnion opened,
      clocks.card ≤ factor * (clocks.filter fun t => b ∈ opened t).card) :
    (clocks.biUnion opened).card ≤ factor * cap := by
  by_cases nonempty : clocks.Nonempty
  · let boundaries := clocks.biUnion opened
    let count (b : ι) := (clocks.filter fun t => b ∈ opened t).card
    have contained (t : τ) (ht : t ∈ clocks) : opened t ⊆ boundaries := by
      intro b hb
      exact Finset.mem_biUnion.mpr ⟨t, ht, hb⟩
    have incidence : (∑ b ∈ boundaries, count b) = ∑ t ∈ clocks, (opened t).card := by
      calc
        (∑ b ∈ boundaries, count b) =
            ∑ b ∈ boundaries, ∑ t ∈ clocks, if b ∈ opened t then 1 else 0 := by
              simp [count]
        _ = ∑ t ∈ clocks, ∑ b ∈ boundaries, if b ∈ opened t then 1 else 0 :=
          Finset.sum_comm
        _ = ∑ t ∈ clocks, (opened t).card := by
          apply Finset.sum_congr rfl
          intro t ht
          exact (Finset.card_eq_sum_ite (contained t ht)).symm
    have sum_bound : (∑ t ∈ clocks, (opened t).card) ≤ clocks.card * cap := by
      calc
        (∑ t ∈ clocks, (opened t).card) ≤ ∑ _ ∈ clocks, cap :=
          Finset.sum_le_sum bounded
        _ = clocks.card * cap := by simp
    have product_bound : clocks.card * boundaries.card ≤ clocks.card * (factor * cap) := by
      calc
        clocks.card * boundaries.card = ∑ _ ∈ boundaries, clocks.card := by
          simp [Nat.mul_comm]
        _ ≤ ∑ b ∈ boundaries, factor * count b := Finset.sum_le_sum dense
        _ = factor * (∑ t ∈ clocks, (opened t).card) := by
          rw [← Finset.mul_sum, incidence]
        _ ≤ factor * (clocks.card * cap) := Nat.mul_le_mul_left factor sum_bound
        _ = clocks.card * (factor * cap) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left product_bound nonempty.card_pos
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

/-- A single clock activates all chosen cuts exactly when some tuple of
coefficient witnesses has a nonzero product at a clock. -/
theorem exists_clock_for_all_cuts_iff {ι τ κ R : Type*} [Fintype ι] [Field R]
    (candidates : ι → Finset κ) (coeff : τ → ι → κ → R) :
    (∃ t, ∀ i, ∃ w ∈ candidates i, coeff t i w ≠ 0) ↔
      ∃ witnesses : ι → κ, (∀ i, witnesses i ∈ candidates i) ∧
        ∃ t, ∏ i, coeff t i (witnesses i) ≠ 0 := by
  classical
  constructor
  · rintro ⟨t, all⟩
    choose witnesses belongs active using all
    exact ⟨witnesses, belongs, t, Finset.prod_ne_zero_iff.mpr fun i _ => active i⟩
  · rintro ⟨witnesses, belongs, t, product⟩
    exact ⟨t, fun i => ⟨witnesses i, belongs i,
      Finset.prod_ne_zero_iff.mp product i (Finset.mem_univ i)⟩⟩

/-- Removing the low `base` part of a radix band's output only requires the
corresponding high part of the input. -/
theorem floor_band_prefix (x offset divisor base : ℕ) (positive : 0 < base) :
    ((x + base * offset) / divisor) / base = (x / base + offset) / divisor := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm divisor base, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left x offset positive]

/-- The square below `cap`, continued by its tangent line above `cap`. -/
def cappedSquare (cap x : ℚ) : ℚ := x ^ 2 - (max (x - cap) 0) ^ 2

/-- Every tangent to the capped square is a global lower bound. -/
theorem capped_square_tangent (cap x center : ℚ) :
    cappedSquare cap center + 2 * min center cap * (x - center) ≤ cappedSquare cap x := by
  by_cases hCenter : center ≤ cap
  · rw [cappedSquare, max_eq_right (sub_nonpos.mpr hCenter), min_eq_left hCenter,
      cappedSquare]
    by_cases hX : x ≤ cap
    · rw [max_eq_right (sub_nonpos.mpr hX)]
      nlinarith [sq_nonneg (x - center)]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hX))]
      have hProduct := mul_nonneg (sub_nonneg.mpr hCenter)
        (show 0 ≤ 2 * x - cap - center by linarith)
      nlinarith
  · rw [cappedSquare, max_eq_left (sub_nonneg.mpr (le_of_not_ge hCenter)),
      min_eq_right (le_of_not_ge hCenter), cappedSquare]
    by_cases hX : x ≤ cap
    · rw [max_eq_right (sub_nonpos.mpr hX)]
      nlinarith [sq_nonneg (x - cap)]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hX))]
      nlinarith

/-- The resulting size-biased potential is uniformly bounded, even when
fibre sizes are unbounded. -/
theorem capped_square_bounds (cap x : ℚ) (hcap : 0 ≤ cap) (hx : 0 ≤ x) :
    0 ≤ cappedSquare cap x ∧ cappedSquare cap x ≤ 2 * cap * x := by
  by_cases h : x ≤ cap
  · rw [cappedSquare, max_eq_right (sub_nonpos.mpr h)]
    constructor
    · nlinarith [sq_nonneg x]
    · nlinarith [mul_nonneg hx (sub_nonneg.mpr h), mul_nonneg hx hcap]
  · rw [cappedSquare, max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    constructor
    · nlinarith [mul_nonneg hcap (sub_nonneg.mpr (le_of_not_ge h)), mul_nonneg hcap hx]
    · nlinarith [sq_nonneg cap]

/-- A balanced list is the minimum of the capped potential at the prescribed
total mass. A count below a small integer parent yields an additive unit. -/
theorem capped_fibre_gap {ι : Type*} (children : Finset ι)
    (counts : ι → ℕ) (parent cap : ℕ)
    (mass : (∑ i ∈ children, (counts i : ℚ)) = (children.card : ℚ) * parent) :
    (children.card : ℚ) * cappedSquare cap parent ≤
      ∑ i ∈ children, cappedSquare cap (counts i) := by
  have centered : (∑ i ∈ children, ((counts i : ℚ) - parent)) = 0 := by
    rw [Finset.sum_sub_distrib, mass]
    simp
  calc
    (children.card : ℚ) * cappedSquare cap parent =
        ∑ i ∈ children, (cappedSquare cap parent +
          2 * min (parent : ℚ) cap * ((counts i : ℚ) - parent)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, centered]
      simp
    _ ≤ ∑ i ∈ children, cappedSquare cap (counts i) :=
      Finset.sum_le_sum fun i _ => capped_square_tangent cap (counts i) parent

theorem capped_fibre_gap_strict {ι : Type*} (children : Finset ι)
    (counts : ι → ℕ) (parent cap : ℕ)
    (mass : (∑ i ∈ children, (counts i : ℚ)) = (children.card : ℚ) * parent)
    (small : parent ≤ cap) (unbalanced : ∃ j ∈ children, counts j < parent) :
    (children.card : ℚ) * cappedSquare cap parent + 1 ≤
      ∑ i ∈ children, cappedSquare cap (counts i) := by
  obtain ⟨j, mem, lower⟩ := unbalanced
  let gap (i : ι) : ℚ :=
    cappedSquare cap (counts i) - cappedSquare cap parent -
      2 * min (parent : ℚ) (cap : ℚ) * ((counts i : ℚ) - parent)
  have nonneg (i : ι) : 0 ≤ gap i := by
    dsimp [gap]
    linarith [capped_square_tangent (cap : ℚ) (counts i) parent]
  have atLeastOne : 1 ≤ gap j := by
    have hCenter : (parent : ℚ) ≤ cap := by exact_mod_cast small
    have hX : (counts j : ℚ) ≤ cap := by exact_mod_cast lower.le.trans small
    have separated : (counts j : ℚ) + 1 ≤ parent := by
      exact_mod_cast Nat.succ_le_of_lt lower
    dsimp [gap]
    rw [min_eq_left hCenter, cappedSquare, cappedSquare,
      max_eq_right (sub_nonpos.mpr hCenter), max_eq_right (sub_nonpos.mpr hX)]
    nlinarith [mul_nonneg (show 0 ≤ (parent : ℚ) - counts j - 1 by linarith)
      (show 0 ≤ (parent : ℚ) - counts j + 1 by linarith)]
  have gapSum :
      (∑ i ∈ children, gap i) =
        (∑ i ∈ children, cappedSquare cap (counts i)) -
          (children.card : ℚ) * cappedSquare cap parent := by
    simp only [gap, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, mass, sub_self, mul_zero, sub_zero]
  have hSum := atLeastOne.trans (Finset.single_le_sum (fun i _ => nonneg i) mem)
  rw [gapSum] at hSum
  linarith

end PEqualNP.Research.MovingBlockBoundaries

#print axioms PEqualNP.Research.MovingBlockBoundaries.union_card_le_of_uniform_occurrence
#print axioms PEqualNP.Research.MovingBlockBoundaries.exists_clock_for_all_cuts_iff
#print axioms PEqualNP.Research.MovingBlockBoundaries.floor_band_prefix
#print axioms PEqualNP.Research.MovingBlockBoundaries.capped_square_tangent
#print axioms PEqualNP.Research.MovingBlockBoundaries.capped_square_bounds
#print axioms PEqualNP.Research.MovingBlockBoundaries.capped_fibre_gap
#print axioms PEqualNP.Research.MovingBlockBoundaries.capped_fibre_gap_strict

namespace PEqualNP.Research.MovingBlockBoundaries

theorem capped_fibre_gap_strict_inline {ι : Type*} (children : Finset ι)
    (counts : ι → ℕ) (parent cap : ℕ)
    (mass : (∑ i ∈ children, (counts i : ℚ)) = (children.card : ℚ) * parent)
    (small : parent ≤ cap) (unbalanced : ∃ j ∈ children, counts j < parent) :
    let value : ℚ → ℚ := fun x => x ^ 2 - (max (x - cap) 0) ^ 2
    (children.card : ℚ) * value parent + 1 ≤ ∑ i ∈ children, value (counts i) := by
  simpa only [cappedSquare] using
    capped_fibre_gap_strict children counts parent cap mass small unbalanced

#print axioms capped_fibre_gap_strict_inline

end PEqualNP.Research.MovingBlockBoundaries
