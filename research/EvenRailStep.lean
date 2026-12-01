import LayeredRailCut

namespace PEqualNP.ResolutionCover.SliceComparator

variable {m L p : ℕ} {G : LayeredCutGraph m L}

private theorem stateWeight_even (even : m % 2 = 0) (i : ℕ) :
    railStateWeight m i % 2 = 0 := by
  rw [railStateWeight_form, Nat.mul_mod, even, Nat.mul_zero]

/-- At an odd weight between legal even endpoints of weight difference
two, the live banks are shared by both endpoints and no edge test applies. -/
theorem layerRailLegal_of_even_interval (even : m % 2 = 0)
    {X U Y : LayerRailWord m L p} (lower : X ≤ U) (upper : U ≤ Y)
    (first : layerRailLegal G X) (last : layerRailLegal G Y)
    (gap : hammingWeight Y = hammingWeight X + 2) (evenX : hammingWeight X % 2 = 0) :
    layerRailLegal G U := by
  have lo := hammingWeight_mono lower
  have hi := hammingWeight_mono upper
  by_cases atX : hammingWeight U = hammingWeight X
  · simpa only [← eq_of_le_of_hammingWeight_eq lower atX.symm] using first
  by_cases atY : hammingWeight U = hammingWeight Y
  · simpa only [eq_of_le_of_hammingWeight_eq upper atY] using last
  have mid : hammingWeight U = hammingWeight X + 1 := by omega
  have oddU : hammingWeight U % 2 = 1 := by omega
  have evenEnd := stateWeight_even even L
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro j bandLo bandHi live
    have evenLo : (2*m)*j.val % 2 = 0 := by
      rw [mul_assoc]
      omega
    have evenHi : railEdgeWeight m j.val % 2 = 0 := by
      unfold railEdgeWeight
      rw [mul_assoc]
      omega
    have liveLo := live.1
    have liveHi := live.2
    apply layerOneHot_of_between j lower upper
    · exact first.2.2.1 j (by omega) (by omega) ⟨by omega, by omega⟩
    · exact last.2.2.1 j (by omega) (by omega) ⟨by omega, by omega⟩
  · intro i edge
    have evenEdge : railEdgeWeight m i.val % 2 = 0 := by
      unfold railEdgeWeight
      rw [mul_assoc]
      omega
    omega

/-- Every layered graph cut is forward-closed on legal even rail vertices
at distance two. -/
theorem layerRailCut_step_two (positive : 0 < m) (even : m % 2 = 0)
    {c : Fin (L+1) → LayeredWord m → Bool} (cut : LayeredGraphCut G c)
    {X Y : LayerRailWord m L p} (ordered : X ≤ Y)
    (gap : hammingWeight Y = hammingWeight X + 2) (evenX : hammingWeight X % 2 = 0)
    (lo : layerRailLegal G X) (hi : layerRailLegal G Y) : layerRailCut c X ≤ layerRailCut c Y := by
  apply (criticalCut_of_layeredGraphCut positive cut).le_of_parityReach
  apply parityReach_of_interval ordered
  intro U lower upper
  exact (onParity_layerRailTarget_iff G U).mpr
    (layerRailLegal_of_even_interval even lower upper lo hi gap evenX)

end PEqualNP.ResolutionCover.SliceComparator
