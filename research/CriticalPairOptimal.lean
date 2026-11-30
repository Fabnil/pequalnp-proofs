import CriticalPairTransfer
import DropRankCircuitBound

namespace PEqualNP.ResolutionCover.SliceComparator

/-- A complete parity chain still supplies (t) drops after one layer is changed,
provided that it has room for (2t+2) vertices. -/
theorem dropCount_ge_of_single_weight_change {n t bad : ℕ}
    {f clean : (Fin n → Bool) → Bool} {X : Fin n → Bool}
    (chain : HasFullParityChain clean X) (room : 2 * t + 1 ≤ hammingWeight X)
    (same : ∀ Y, hammingWeight Y ≠ bad → f Y = clean Y) :
    t ≤ dropCount f X := by
  obtain ⟨C, ⟨mono, atEnd, weights⟩, parity⟩ := chain
  let index (j : Fin (2 * t)) := if j.val < bad then j.val else j.val + 2
  have indexMono : Monotone index := by
    intro a b order
    change a.val ≤ b.val at order
    dsimp only [index]
    split <;> split <;> omega
  have within (j : Fin (2 * t)) : index j ≤ hammingWeight X := by
    have bound := j.isLt
    dsimp only [index]
    split <;> omega
  have labels (j : Fin (2 * t)) : f (C (index j)) = decide (j.val % 2 = 0) := by
    have notBad : index j ≠ bad := by
      dsimp only [index]
      split <;> omega
    have indexParity : index j % 2 = j.val % 2 := by
      dsimp only [index]
      split <;> omega
    rw [same _ (by rw [weights _ (within j)]; exact notBad), parity _ (within j), indexParity]
  apply (exists_dropCertificate_iff_le_dropCount f X t).mp
  refine ⟨fun j => C (index j), ⟨mono.comp indexMono, ?_, ?_⟩⟩
  · intro j
    simpa only [atEnd] using mono (within j)
  · intro i
    have even : (2 * i.val) % 2 = 0 := by omega
    have odd : ¬ (2 * i.val + 1) % 2 = 0 := by omega
    exact ⟨by simpa [even] using labels (dropBefore i),
           by simpa [odd] using labels (dropAfter i)⟩

namespace CriticalPair

variable {m p r s k : ℕ} {V W : PairVerifier m}

/-- One accepting lower witness gives all but at most one drop of a full parity chain. -/
theorem pairParity_dropCount_ge (positive : 0 < m)
    (shape : 6 * m + p + 1 = 2 * 2 ^ r) (accepted : ∃ z u, V z u = true) :
    2 ^ r - 1 ≤ dropCount (pairParity p V W) (fun _ => true) := by
  obtain ⟨z, u, fits⟩ := accepted
  let always : PairVerifier m := fun _ _ => true
  have path := (pairParity_full_path_iff p V always positive).mpr
    ⟨z, u, fun _ => false, fits, rfl⟩
  have bottom : pairParity p V always (fun _ => false) = true := by
    simpa [OnParity, hammingWeight] using pairParity_bottom p V always positive
  have clean := fullParityChain_of_parityReach bottom path
  exact dropCount_ge_of_single_weight_change (bad := 4 * m) clean
    (by
      simp [hammingWeight]
      omega)
    (by
      intro Y other
      simp [pairParity, twoCheckpointParity, other])

theorem pairParity_negation_budget_ge (positive : 0 < m)
    (shape : 6 * m + p + 1 = 2 * 2 ^ r) (accepted : ∃ z u, V z u = true)
    (source : NegationComputes s k (pairParity p V W)) : r ≤ k := by
  have enough := pairParity_dropCount_ge (W := W) positive shape accepted
  have cap := dropCount_lt_of_negationComputes source (fun _ => true)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  omega

end CriticalPair
end PEqualNP.ResolutionCover.SliceComparator
