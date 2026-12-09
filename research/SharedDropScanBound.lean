import Mathlib

namespace PEqualNP.Research.SharedDropScanBound

/-- Preserving a span of width `K` protects every smaller separation starting at its bottom. -/
theorem preserves_smaller_gap (f : ℕ → ℕ) (mono : Monotone f)
    (contract : ∀ x y, x ≤ y → f y + x ≤ f x + y)
    {x y K δ : ℕ} (span : f (x + K) = f x + K) (hδ : δ ≤ K)
    (separated : x + δ ≤ y) : f x + δ ≤ f y := by
  have lastPart := contract (x + δ) (x + K) (by omega)
  have next := mono separated
  omega

/-- Each trailing-hit history preserves a gap from the preceding history.
`state t k` records the lower anchor after a block of `t` slots with `k` trailing hits. -/
theorem trailing_hit_separation (F : ℕ → ℕ → ℕ) (probe : ℕ → ℕ)
    (state : ℕ → ℕ → ℕ) (T K δ : ℕ) (hδ : δ ≤ K)
    (mono : ∀ i, Monotone (F i))
    (contract : ∀ i x y, x ≤ y → F i y + x ≤ F i x + y)
    (miss : ∀ t, state t 0 = probe t)
    (hit : ∀ t k, state (t + 1) (k + 1) = F t (state t k))
    (singleton : ∀ t < T, F t (probe t) + δ ≤ probe (t + 1))
    (live : ∀ t < T, ∀ k ≤ t, F t (state t k + K) = F t (state t k) + K) :
    ∀ t ≤ T, ∀ k < t, state t (k + 1) + δ ≤ state t k := by
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro ht k hk
    cases k with
    | zero => simpa only [hit, miss] using singleton t (by omega)
    | succ k =>
      have prior := ih (by omega) k (by omega)
      have span := live t (by omega) (k + 1) (by omega)
      simpa only [hit] using
        preserves_smaller_gap (F t) (mono t) (contract t) span hδ prior

/-- The full drop scan expends at least one protected separation per slot.
If only nonempty inputs are promised, a prefix ending one slot early supplies the two endpoint
displacement bounds in `above` and `below`. -/
theorem scan_length_bound (F : ℕ → ℕ → ℕ) (probe : ℕ → ℕ)
    (state : ℕ → ℕ → ℕ) (T K δ L H : ℕ) (hδ : δ ≤ K)
    (mono : ∀ i, Monotone (F i))
    (contract : ∀ i x y, x ≤ y → F i y + x ≤ F i x + y)
    (miss : ∀ t, state t 0 = probe t)
    (hit : ∀ t k, state (t + 1) (k + 1) = F t (state t k))
    (singleton : ∀ t < T, F t (probe t) + δ ≤ probe (t + 1))
    (live : ∀ t < T, ∀ k ≤ t, F t (state t k + K) = F t (state t k) + K)
    (above : probe T ≤ L + H) (below : L ≤ state T T + H) :
    T * δ ≤ 2 * H := by
  have separations := trailing_hit_separation F probe state T K δ hδ mono contract
    miss hit singleton live T (le_refl T)
  have summed : ∀ k ≤ T, state T k + k * δ ≤ probe T := by
    intro k
    induction k with
    | zero => simp [miss]
    | succ k ih =>
      intro hk
      have prior := ih (by omega)
      have next := separations k (by omega)
      rw [Nat.succ_mul]
      omega
  have total := summed T (le_refl T)
  omega

end PEqualNP.Research.SharedDropScanBound

#print axioms PEqualNP.Research.SharedDropScanBound.preserves_smaller_gap
#print axioms PEqualNP.Research.SharedDropScanBound.trailing_hit_separation
#print axioms PEqualNP.Research.SharedDropScanBound.scan_length_bound
