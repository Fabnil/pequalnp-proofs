import RobustAssignmentCuts

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

def smallSets (n t : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun U => U.card ≤ t

theorem mem_smallSets {n t : ℕ} {U : Finset (Fin n)} : U ∈ smallSets n t ↔ U.card ≤ t := by
  simp [smallSets]

private theorem mem_perm_image {n : ℕ} (J : Finset (Fin n)) (P : Equiv.Perm (Fin n))
    (i : Fin n) : P i ∈ J.image P ↔ i ∈ J := by
  constructor
  · intro mem
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp mem
    exact (P.injective eq) ▸ hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

/-- Within a fixed-image class, compose with the inverse of a representative.
The resulting map is determined by independent permutations of `J` and `Jᶜ`. -/
theorem fixed_image_permutation_count {n : ℕ} (J Y : Finset (Fin n)) :
    (Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => J.image Q = Y)).card ≤
      J.card.factorial * (n - J.card).factorial := by
  classical
  let fiber := Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => J.image Q = Y)
  change fiber.card ≤ _
  by_cases present : fiber.Nonempty
  · obtain ⟨T, hT⟩ := present
    let relative (R : ↥fiber) := R.val.trans T.symm
    have sameImage (R : ↥fiber) : J.image R.val = J.image T :=
      (Finset.mem_filter.mp R.property).2.trans (Finset.mem_filter.mp hT).2.symm
    have preserves (R : ↥fiber) (i : Fin n) : i ∈ J ↔ relative R i ∈ J := by
      calc
        i ∈ J ↔ R.val i ∈ J.image R.val := (mem_perm_image J R.val i).symm
        _ ↔ R.val i ∈ J.image T := by rw [sameImage R]
        _ ↔ relative R i ∈ J := by
          simpa only [relative, Equiv.trans_apply, T.apply_symm_apply] using
            mem_perm_image J T (T.symm (R.val i))
    let encode (R : ↥fiber) : Equiv.Perm ↥J × Equiv.Perm ↥(Jᶜ) :=
      ((relative R).subtypeEquiv (preserves R), (relative R).subtypeEquiv fun i => by
        simpa only [Finset.mem_compl] using not_congr (preserves R i))
    have injective : Function.Injective encode := by
      intro R S equal
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply T.symm.injective
      change relative R i = relative S i
      by_cases hi : i ∈ J
      · exact congrArg (fun e : Equiv.Perm ↥J => (e ⟨i, hi⟩).val) (congrArg Prod.fst equal)
      · have outside : i ∈ Jᶜ := Finset.mem_compl.mpr hi
        exact congrArg (fun e : Equiv.Perm ↥(Jᶜ) => (e ⟨i, outside⟩).val)
          (congrArg Prod.snd equal)
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_perm, Finset.card_compl,
      Fintype.card_fin] using Fintype.card_le_of_injective encode injective
  · have empty := Finset.not_nonempty_iff_eq_empty.mp present
    simp [empty]

/-- The two set differences with `J` determine a permutation's image of `J`.
Since the image has the same cardinality, both differences are small. -/
theorem small_exit_permutation_count {n : ℕ} (J : Finset (Fin n)) (t : ℕ) :
    (Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => ((J.image Q) \ J).card ≤ t)).card ≤
      (smallSets n t).card ^ 2 * (J.card.factorial * (n - J.card).factorial) := by
  classical
  let keys := smallSets n t ×ˢ smallSets n t
  let fiber (c : Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => J.image Q = (J \ c.2) ∪ c.1)
  have cover : (Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => ((J.image Q) \ J).card ≤ t)) ⊆
      keys.biUnion fiber := by
    intro Q hQ
    let Y := J.image Q
    have smallOut : (Y \ J).card ≤ t := (Finset.mem_filter.mp hQ).2
    have same : Y.card = J.card := Finset.card_image_of_injective J Q.injective
    have diffs : (J \ Y).card = (Y \ J).card := Finset.card_sdiff_eq_card_sdiff_iff.mpr same.symm
    have rebuild : (J \ (J \ Y)) ∪ (Y \ J) = Y := by
      ext i
      by_cases hi : i ∈ J <;> simp [Finset.mem_union, Finset.mem_sdiff, hi]
    refine Finset.mem_biUnion.mpr ⟨(Y \ J, J \ Y), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨mem_smallSets.mpr smallOut,
        mem_smallSets.mpr (diffs.trans_le smallOut)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rebuild.symm⟩
  calc
    _ ≤ (keys.biUnion fiber).card := Finset.card_le_card cover
    _ ≤ ∑ c ∈ keys, (fiber c).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ keys, J.card.factorial * (n - J.card).factorial :=
      Finset.sum_le_sum fun c _ => fixed_image_permutation_count J ((J \ c.2) ∪ c.1)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, keys, Finset.card_product, pow_two]

theorem relative_small_exit_permutation_count {n : ℕ} (P : Equiv.Perm (Fin n))
    (J : Finset (Fin n)) (t : ℕ) :
    (Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => (swapBoundary P Q J).card ≤ t)).card ≤
      (smallSets n t).card ^ 2 * (J.card.factorial * (n - J.card).factorial) := by
  let near := Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => (swapBoundary P Q J).card ≤ t)
  let shift : Equiv.Perm (Fin n) ↪ Equiv.Perm (Fin n) :=
    ⟨fun Q => Q.trans P.symm, fun Q R eq => Equiv.ext fun i =>
      P.symm.injective (congrArg (fun T : Equiv.Perm (Fin n) => T i) eq)⟩
  have mapped : near.map shift ⊆
      Finset.univ.filter (fun Q : Equiv.Perm (Fin n) => ((J.image Q) \ J).card ≤ t) := by
    intro Q hQ
    obtain ⟨R, hR, rfl⟩ := Finset.mem_map.mp hQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2⟩
  have le := Finset.card_le_card mapped
  rw [Finset.card_map] at le
  exact le.trans (small_exit_permutation_count J t)

end PEqualNP.ResolutionCover.Assignment
