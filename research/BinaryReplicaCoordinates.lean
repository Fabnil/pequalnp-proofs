import BalancedMidpointScores

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

/-- Separating two midpoint signals requires a large value at the upper
corner, even when their required signal levels are only approximate. -/
theorem query_top_ge_of_midpoint_separation {V : Type} (query : (V → ℝ) → ℝ)
    (mono : Monotone query)
    (midConvex : ∀ w, query (halfWeight w) ≤ (query (fun _ => 1)+query w)/2)
    (w v : V → ℝ) (wCap : ∀ i, w i ≤ 2) (vFloor : ∀ i, 1 ≤ v i)
    {low high : ℝ} (small : query (halfWeight v) ≤ low) (large : high ≤ query (halfWeight w)) :
    2*high-low ≤ query (fun _ => 2) := by
  have floor : (fun _ : V => (1:ℝ)) ≤ halfWeight v := fun i => by
    unfold halfWeight
    linarith only [vFloor i]
  have bottom := mono floor
  have top := mono wCap
  linarith only [bottom, top, midConvex w, small, large]

/-- A varying binary query coordinate at two midpoint inputs reaches at
least three at the uniform upper corner. -/
theorem query_eq_at_binary_midpoints_of_top_lt_three {V : Type} (query : (V → ℝ) → ℝ)
    (mono : Monotone query)
    (midConvex : ∀ w, query (halfWeight w) ≤ (query (fun _ => 1)+query w)/2)
    (w v : V → ℝ) (wBox : ∀ i, 1 ≤ w i ∧ w i ≤ 2) (vBox : ∀ i, 1 ≤ v i ∧ v i ≤ 2)
    (upper : query (fun _ => 2) < 3)
    (wBit : query (halfWeight w) = 1 ∨ query (halfWeight w) = 2)
    (vBit : query (halfWeight v) = 1 ∨ query (halfWeight v) = 2) :
    query (halfWeight w) = query (halfWeight v) := by
  rcases wBit with wLow | wHigh <;> rcases vBit with vLow | vHigh
  · exact wLow.trans vLow.symm
  · have bound := query_top_ge_of_midpoint_separation query mono midConvex v w
      (fun i => (vBox i).2) (fun i => (wBox i).1) wLow.le vHigh.ge
    linarith only [bound, upper]
  · have bound := query_top_ge_of_midpoint_separation query mono midConvex w v
      (fun i => (wBox i).2) (fun i => (vBox i).1) vLow.le wHigh.ge
    linarith only [bound, upper]
  · exact wHigh.trans vHigh.symm

/-- The bound also rules out distinct near-binary codes with error less
than one third and a correctly bounded upper corner. -/
theorem query_no_approximate_binary_separation {V : Type} (query : (V → ℝ) → ℝ)
    (mono : Monotone query)
    (midConvex : ∀ w, query (halfWeight w) ≤ (query (fun _ => 1)+query w)/2)
    (w v : V → ℝ) (wCap : ∀ i, w i ≤ 2) (vFloor : ∀ i, 1 ≤ v i)
    {ε : ℝ} (error : 3*ε < 1) (upper : query (fun _ => 2) ≤ 2)
    (small : query (halfWeight v) ≤ 1+ε) (large : 2-ε ≤ query (halfWeight w)) : False := by
  have bound := query_top_ge_of_midpoint_separation query mono midConvex w v wCap vFloor small large
  linarith only [bound, upper, error]

end PEqualNP.ResolutionCover.ScaledMaxPlus
