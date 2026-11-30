import CriticalPairOptimal

namespace PEqualNP.ResolutionCover.SliceComparator

private theorem dropCount_ge_of_two_weight_changes {n t a b : ℕ}
    {f clean : (Fin n → Bool) → Bool} {X : Fin n → Bool}
    (chain : HasFullParityChain clean X) (room : 2*t+3 ≤ hammingWeight X)
    (ordered : a+2 ≤ b) (same : ∀ Y, hammingWeight Y ≠ a → hammingWeight Y ≠ b → f Y = clean Y) :
    t ≤ dropCount f X := by
  obtain ⟨C,⟨mono,atEnd,weights⟩,parity⟩ := chain
  let index (j : Fin (2*t)) := if j.val < a then j.val else if j.val+2 < b then j.val+2 else j.val+4
  have grows : Monotone index := by
    intro j k next
    change j.val ≤ k.val at next
    dsimp only [index]
    split_ifs <;> omega
  have within (j : Fin (2*t)) : index j ≤ hammingWeight X := by
    have live := j.isLt
    dsimp only [index]
    split_ifs <;> omega
  have labels (j : Fin (2*t)) : f (C (index j)) = decide (j.val % 2 = 0) := by
    have avoids : index j ≠ a ∧ index j ≠ b := by
      dsimp only [index]
      split_ifs <;> omega
    have evenShift : index j % 2 = j.val % 2 := by
      dsimp only [index]
      split_ifs <;> omega
    rw [same _ (by rw [weights _ (within j)]; exact avoids.1)
      (by rw [weights _ (within j)]; exact avoids.2),parity _ (within j),evenShift]
  apply (exists_dropCertificate_iff_le_dropCount f X t).mp
  refine ⟨fun j => C (index j),mono.comp grows,?_,?_⟩
  · intro j
    simpa only [atEnd] using mono (within j)
  · intro i
    have even : (2*i.val)%2 = 0 := by omega
    have odd : ¬ (2*i.val+1)%2 = 0 := by omega
    exact ⟨by simpa [even] using labels (dropBefore i),by simpa [odd] using labels (dropAfter i)⟩

namespace CriticalPair

variable {m p r s k : ℕ} {V W : PairVerifier m}

theorem pairParity_dropCount_ge_two (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) : 2^r-2 ≤ dropCount (pairParity p V W) (fun _ => true) := by
  let always : PairVerifier m := fun _ _ => true
  have path := (pairParity_full_path_iff p always always positive).mpr
    ⟨fun _ => false,fun _ => false,fun _ => false,rfl,rfl⟩
  have bottom : pairParity p always always (fun _ => false) = true := by
    simpa [OnParity,hammingWeight] using pairParity_bottom p always always positive
  have clean := fullParityChain_of_parityReach bottom path
  exact dropCount_ge_of_two_weight_changes (a := 2*m) (b := 4*m) clean
    (by simp [hammingWeight]; omega) (by omega)
    (fun Y low high => by simp [always,pairParity,twoCheckpointParity,low,high])

/-- Every verifier pair at critical arity needs at least r negations,
even when both witness languages are empty. -/
theorem pairParity_negation_budget_ge_all (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (compiled : NegationComputes s k (pairParity p V W)) : r ≤ k := by
  have many : 4 ≤ 2^r := by omega
  have lower := pairParity_dropCount_ge_two (V := V) (W := W) positive shape
  have upper := dropCount_lt_of_negationComputes compiled (fun _ => true)
  by_contra! shortcut
  have half := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.succ_le_of_lt shortcut)
  rw [pow_succ] at half
  omega

end CriticalPair
end PEqualNP.ResolutionCover.SliceComparator
