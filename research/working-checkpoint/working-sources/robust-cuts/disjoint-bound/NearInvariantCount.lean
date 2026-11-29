import FixedImageCount

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

variable {n : ℕ}

private def supersetsOfSize (U : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun J => J.card = k ∧ U ⊆ J

private theorem supersetsOfSize_card_le (U : Finset (Fin n)) (k : ℕ) :
    (supersetsOfSize U k).card ≤ (n - U.card).choose (k - U.card) := by
  have removed : (supersetsOfSize U k).card ≤ (Uᶜ.powersetCard (k - U.card)).card := by
    apply Finset.card_le_card_of_injOn (fun J => J \ U)
    · intro J hj
      obtain ⟨size, includes⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_powersetCard.mpr ⟨fun i hi => ?_, ?_⟩
      · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      · rw [Finset.card_sdiff_of_subset includes, size]
    · intro J hj K hk same
      change J \ U = K \ U at same
      have huJ := (Finset.mem_filter.mp hj).2.2
      have huK := (Finset.mem_filter.mp hk).2.2
      calc
        J = (J \ U) ∪ U := (Finset.sdiff_union_of_subset huJ).symm
        _ = (K \ U) ∪ U := by rw [same]
        _ = K := Finset.sdiff_union_of_subset huK
  simpa only [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin] using removed

/-- Number of half-size sets containing a fixed subset, as a scaled
binomial inequality over the natural numbers. -/
theorem half_subset_choose_bound (n k u : ℕ) (half : 2 * k ≤ n) (size : u ≤ k) :
    2 ^ u * (n - u).choose (k - u) ≤ n.choose k := by
  induction u generalizing n k with
  | zero => simp
  | succ u ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases k with
      | zero => omega
      | succ k =>
        have prev := ih n k (by omega) (by omega)
        have step : 2 * n.choose k ≤ (n + 1).choose (k + 1) := by
          have multiplied : (2 * n.choose k) * (k + 1) ≤
              ((n + 1).choose (k + 1)) * (k + 1) := by
            calc
              _ = (2 * (k + 1)) * n.choose k := by ring
              _ ≤ (n + 1) * n.choose k := Nat.mul_le_mul_right _ half
              _ = _ := Nat.add_one_mul_choose_eq n k
          exact Nat.le_of_mul_le_mul_right multiplied (by omega)
        simp only [Nat.succ_sub_succ_eq_sub, pow_succ]
        calc
          _ = 2 * (2 ^ u * (n - u).choose (k - u)) := by ring
          _ ≤ 2 * n.choose k := Nat.mul_le_mul_left _ prev
          _ ≤ _ := step

private theorem omitted_rows_card (W D : Finset (Fin n)) (t : ℕ) (small : D.card ≤ t) :
    W.card - t ≤ (W \ D).card := by
  have sub : W ⊆ (W \ D) ∪ D := by
    intro i hi
    by_cases hD : i ∈ D
    · exact Finset.mem_union_right _ hD
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hD⟩)
  have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

private theorem retained_rows_card_le (W D : Finset (Fin n)) (k t : ℕ)
    (half : 2 * k ≤ n) (small : D.card ≤ t) :
    2 ^ (W.card - t) * (supersetsOfSize (W \ D) k).card ≤ n.choose k := by
  by_cases feasible : (W \ D).card ≤ k
  · have exp_le := omitted_rows_card W D t small
    calc
      _ ≤ 2 ^ ((W \ D).card) * (supersetsOfSize (W \ D) k).card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) exp_le)
      _ ≤ 2 ^ ((W \ D).card) * (n - (W \ D).card).choose (k - (W \ D).card) :=
        Nat.mul_le_mul_left _ (supersetsOfSize_card_le (W \ D) k)
      _ ≤ _ := half_subset_choose_bound n k (W \ D).card half feasible
  · have empty : supersetsOfSize (W \ D) k = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro J hj
      obtain ⟨sz, sub⟩ := (Finset.mem_filter.mp hj).2
      apply feasible
      simpa [sz] using Finset.card_le_card sub
    simp [empty]

private def nearlyContainingRows (W : Finset (Fin n)) (k t : ℕ) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun J => J.card = k ∧ (W \ J).card ≤ t

private theorem nearlyContainingRows_scaled_le (W : Finset (Fin n)) (k t : ℕ)
    (half : 2 * k ≤ n) :
    2 ^ (W.card - t) * (nearlyContainingRows W k t).card ≤
      (smallSets n t).card * n.choose k := by
  classical
  let contain (D : Finset (Fin n)) := supersetsOfSize (W \ D) k
  have sub : nearlyContainingRows W k t ⊆ (smallSets n t).biUnion contain := by
    intro J hj
    obtain ⟨size, small⟩ := (Finset.mem_filter.mp hj).2
    apply Finset.mem_biUnion.mpr
    refine ⟨W \ J, by simp [smallSets, small], Finset.mem_filter.mpr ⟨Finset.mem_univ _, size, ?_⟩⟩
    intro i hi
    obtain ⟨inW, notDiff⟩ := Finset.mem_sdiff.mp hi
    by_contra notJ
    exact notDiff (Finset.mem_sdiff.mpr ⟨inW, notJ⟩)
  calc
    _ ≤ 2 ^ (W.card - t) * ∑ D ∈ smallSets n t, (contain D).card :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ = ∑ D ∈ smallSets n t, 2 ^ (W.card - t) * (contain D).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ smallSets n t, n.choose k := by
      apply Finset.sum_le_sum
      intro D hD
      exact retained_rows_card_le W D k t half ((Finset.mem_filter.mp hD).2)
    _ = _ := by simp

/-- Count permutation families admitting a half-size row set that nearly
contains W and is nearly invariant under the relative permutation P⁻¹Q. -/
theorem near_invariant_permutation_count (P : Equiv.Perm (Fin n)) (W : Finset (Fin n))
    (t : ℕ) (S : Finset (Equiv.Perm (Fin n)))
    (witness : ∀ Q ∈ S, ∃ J : Finset (Fin n), 2 * J.card ≤ n ∧
      (W \ J).card ≤ t ∧ (swapBoundary P Q J).card ≤ t) :
    2 ^ (W.card - t) * S.card ≤ (n + 1) * (smallSets n t).card ^ 3 * n.factorial := by
  classical
  let permutations (J : Finset (Fin n)) :=
    Finset.univ.filter fun Q : Equiv.Perm (Fin n) => (swapBoundary P Q J).card ≤ t
  let cover (k : ℕ) := (nearlyContainingRows W k t).biUnion permutations
  let K := Finset.range (n / 2 + 1)
  have sub : S ⊆ K.biUnion cover := by
    intro Q hQ
    obtain ⟨J, half, miss, boundary⟩ := witness Q hQ
    refine Finset.mem_biUnion.mpr ⟨J.card, by
      apply Finset.mem_range.mpr
      omega, Finset.mem_biUnion.mpr ⟨J, ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, miss⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, boundary⟩
  have at_k (k : ℕ) (hk : k ∈ K) :
      2 ^ (W.card - t) * (cover k).card ≤ (smallSets n t).card ^ 3 * n.factorial := by
    have hk' := Finset.mem_range.mp hk
    change k < n / 2 + 1 at hk'
    have half : 2 * k ≤ n := by omega
    let cap := (smallSets n t).card ^ 2 * (k.factorial * (n-k).factorial)
    have perJ (J : Finset (Fin n)) (hJ : J ∈ nearlyContainingRows W k t) :
        (permutations J).card ≤ cap := by
      have size := (Finset.mem_filter.mp hJ).2.1
      simpa [cap, size] using relative_small_exit_permutation_count P J t
    calc
      _ ≤ 2 ^ (W.card - t) * ((nearlyContainingRows W k t).card * cap) :=
        Nat.mul_le_mul_left _ (Finset.card_biUnion_le_card_mul _ _ _ perJ)
      _ = (2 ^ (W.card - t) * (nearlyContainingRows W k t).card) * cap := by ring
      _ ≤ ((smallSets n t).card * n.choose k) * cap :=
        Nat.mul_le_mul_right _ (nearlyContainingRows_scaled_le W k t half)
      _ = (smallSets n t).card ^ 3 * n.factorial := by
        calc
          _ = (smallSets n t).card ^ 3 * (n.choose k * k.factorial * (n-k).factorial) := by
            dsimp [cap]
            ring
          _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
  calc
    _ ≤ 2 ^ (W.card - t) * ∑ k ∈ K, (cover k).card :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ = ∑ k ∈ K, 2 ^ (W.card - t) * (cover k).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ K, (smallSets n t).card ^ 3 * n.factorial := Finset.sum_le_sum at_k
    _ = K.card * ((smallSets n t).card ^ 3 * n.factorial) := by simp
    _ ≤ (n+1) * (smallSets n t).card ^ 3 * n.factorial := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_right
      simp only [K, Finset.card_range]
      omega

end PEqualNP.ResolutionCover.Assignment
