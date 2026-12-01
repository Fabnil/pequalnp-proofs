import TotalPairParity

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

variable {m p M : ℕ} {V W : PairVerifier m}

/-- A full-length drop chain exists exactly when the verifier languages meet. -/
theorem pairParity_total_max_chain_iff (positive : 0 < m) (shape : 6*m+p+1 = 2*M) :
    Nonempty (PromisedDrops (fun _ => True) (pairParity p V W) M (fun _ => true)) ↔
      ∃ z u v, V z u = true ∧ W z v = true := by
  classical
  constructor
  · intro chain
    by_contra disjoint
    let d (z : Fin m → Bool) : Bool := decide (∃ u, V z u = true)
    have separates : Separates V W d := by
      constructor
      · intro z u yes
        exact decide_eq_true ⟨u,yes⟩
      · intro z v yes
        exact decide_eq_false (fun ⟨u,left⟩ => disjoint ⟨z,u,v,left,yes⟩)
    exact (lt_irrefl M) (pairParity_total_drop_bound positive shape separates M chain)
  · intro common
    have path := (pairParity_full_path_iff p V W positive).mpr common
    obtain ⟨track,grows,_,_,each⟩ := path.exists_weightTrack (pairParity_bottom p V W positive)
    have bottomWeight : hammingWeight (fun _ : Fin (6*m+p) => false) = 0 := by
      simp [hammingWeight]
    have topWeight : hammingWeight (fun _ : Fin (6*m+p) => true) = 6*m+p := by
      simp [hammingWeight]
    rw [bottomWeight,topWeight] at each
    have room (i : Fin M) : 2*i.val+1 ≤ 6*m+p := by
      have := i.isLt
      omega
    refine ⟨{
      left := fun i => track (2*i.val)
      right := fun i => track (2*i.val+1)
      up := fun i => grows (by omega : 2*i.val ≤ 2*i.val+1)
      before := fun _ _ => Bool.le_true _
      ordered := ?_
      legalLeft := fun _ => trivial
      legalRight := fun _ => trivial
      left_true := ?_
      right_false := ?_
    }⟩
    · intro i j earlier
      have indices : i.val < j.val := earlier
      exact grows (by omega : 2*i.val+1 ≤ 2*j.val)
    · intro i
      obtain ⟨weight,hit⟩ := each (2*i.val) (Nat.zero_le _) (by have := room i; omega)
      simpa only [OnParity,weight,Nat.mul_mod_right,decide_true] using hit
    · intro i
      obtain ⟨weight,hit⟩ := each (2*i.val+1) (Nat.zero_le _) (room i)
      have odd : (2*i.val+1)%2 ≠ 0 := by omega
      simpa only [OnParity,weight,odd,decide_false] using hit

theorem pairParity_total_max_chain_constant_iff (positive : 0 < m) (shape : 6*m+p+1 = 2*M)
    (accept : (Fin m → Bool) → Bool) :
    Nonempty (PromisedDrops (fun _ => True) (pairParity p (fun _ => accept) (fun _ => accept))
      M (fun _ => true)) ↔ ∃ u, accept u = true := by
  rw [pairParity_total_max_chain_iff positive shape]
  exact ⟨fun ⟨_,u,_,yes,_⟩ => ⟨u,yes⟩,
    fun ⟨u,yes⟩ => ⟨fun _ => false,u,u,yes,yes⟩⟩

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
