import Mathlib

namespace PEqualNP.Research.RankOneTrackCut

private theorem full_span_eq_id (f : ℕ → ℕ) (N : ℕ)
    (within : ∀ x ≤ N, f x ≤ N)
    (contract : ∀ x y, x ≤ y → f y + x ≤ f x + y)
    (full : f 0 + N = f N) (x : ℕ) (inside : x ≤ N) : f x = x := by
  have left := contract 0 x (Nat.zero_le x)
  have right := contract x N inside
  have top := within N (le_refl N)
  omega

/-- When only the top edge is lost in the word, a nonidentity slot can
switch from the boosted neighbor trajectory to the actual neighbor. -/
theorem nonidentity_switch (p f : ℕ → ℕ) (N : ℕ) (positive : 1 ≤ N)
    (withinP : ∀ x ≤ N, p x ≤ N) (withinF : ∀ x ≤ N, f x ≤ N)
    (contractP : ∀ x y, x ≤ y → p y + x ≤ p x + y)
    (contractF : ∀ x y, x ≤ y → f y + x ≤ f x + y) (monoF : Monotone f)
    (beforeRank : p 0 + N ≤ p N + 1) (afterRank : f (p 0) + N ≤ f (p N) + 1)
    (status : p (N - 1) = p N ∨ p 0 + N = p N)
    (collapsed : f (p (N - 1)) = f (p N)) (nonidentity : ∃ x ≤ N, f x ≠ x) :
    f (min N (p (N - 1) + 1)) = f (p (N - 1)) := by
  have topBound := withinP N (le_refl N)
  have below : N - 1 ≤ N := by omega
  rcases status with merged | intact
  · by_cases top : p N = N
    · simp [merged, top]
    · have topImage : p N = N - 1 := by omega
      have bottomImage : p 0 = 0 := by omega
      have span : f 0 + N ≤ f (N - 1) + 1 := by
        simpa only [topImage, bottomImage] using afterRank
      have equal : f (N - 1) = f N := by
        by_contra different
        have order := monoF below
        have total := contractF 0 N (Nat.zero_le N)
        have full : f 0 + N = f N := by omega
        obtain ⟨x, hx, changed⟩ := nonidentity
        exact changed (full_span_eq_id f N withinF contractF full x hx)
      have boosted : min N (N - 1 + 1) = N := by omega
      simpa only [merged, topImage, boosted] using equal.symm
  · have neighbor := full_span_eq_id p N withinP contractP intact (N - 1) below
    have top := full_span_eq_id p N withinP contractP intact N (le_refl N)
    have boosted : min N (N - 1 + 1) = N := by omega
    simpa only [neighbor, top, boosted] using collapsed.symm

def height (N j : ℕ) (y : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t ≤ j then min N (y t + 1) else y t

/-- The boosted trajectory can switch to the neighbor at one compatible slot. -/
theorem cut_height_step (letters : ℕ → ℕ → ℕ) (N T j : ℕ) (y : ℕ → ℕ)
    (within : ∀ i x, x ≤ N → letters i x ≤ N)
    (contract : ∀ i x z, x ≤ z → letters i z + x ≤ letters i x + z)
    (trajectory : ∀ t < T, letters t (y t) = y (t + 1))
    (bounds : ∀ t ≤ T, y t ≤ N)
    (switchStep : letters j (min N (y j + 1)) = y (j + 1))
    (t : ℕ) (beforeEnd : t < T) :
    letters t (height N j y t) ≤ height N j y (t + 1) := by
  rcases lt_trichotomy t j with earlier | atSwitch | later
  · have before : t ≤ j := by omega
    have nextBefore : t + 1 ≤ j := by omega
    have ordered : y t ≤ min N (y t + 1) := by have := bounds t (by omega); omega
    have contracted := contract t _ _ ordered
    have upper := within t (min N (y t + 1)) (by omega)
    rw [trajectory t beforeEnd] at contracted
    simp only [height, ite_eq_left before, ite_eq_left nextBefore]
    omega
  · subst t
    have after : ¬ j + 1 ≤ j := by omega
    simp [height, after, switchStep]
  · have after : ¬ t ≤ j := by omega
    have nextAfter : ¬ t + 1 ≤ j := by omega
    simp [height, after, nextAfter, trajectory t beforeEnd]

end PEqualNP.Research.RankOneTrackCut

#print axioms PEqualNP.Research.RankOneTrackCut.nonidentity_switch
#print axioms PEqualNP.Research.RankOneTrackCut.cut_height_step
