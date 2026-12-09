import Mathlib

namespace PEqualNP.Research.RankOneHadamard

open scoped BigOperators

abbrev Cube (k : ℕ) := Fin k → Bool

def walsh {k : ℕ} (u v : Cube k) : ℤ :=
  ∏ i, if u i && v i then (-1 : ℤ) else 1

private theorem sign_mul :
    ∀ u v w : Bool,
      (if u && v then (-1 : ℤ) else 1) * (if u && w then (-1 : ℤ) else 1) =
        if u && (v != w) then (-1 : ℤ) else 1 := by decide

private theorem walsh_mul {k : ℕ} (u v w : Cube k) :
    walsh u v * walsh u w = walsh u (fun i => v i != w i) := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact sign_mul (u i) (v i) (w i)

theorem walsh_sign {k : ℕ} (u v : Cube k) : walsh u v = 1 ∨ walsh u v = -1 := by
  have square : (walsh u v)^2 = 1 := by
    rw [pow_two, walsh_mul]
    simp [walsh]
  have hz : (walsh u v - 1) * (walsh u v + 1) = 0 := by
    nlinarith [square]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private def flip {k : ℕ} (i : Fin k) (u : Cube k) : Cube k :=
  fun j => if j = i then !u j else u j

private theorem flip_flip {k : ℕ} (i : Fin k) (u : Cube k) : flip i (flip i u) = u := by
  funext j
  by_cases h : j = i
  · simp [flip, h]
  · simp [flip, h]

private def flipEquiv {k : ℕ} (i : Fin k) : Cube k ≃ Cube k where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

private theorem walsh_flip {k : ℕ} (u v : Cube k) (i : Fin k) (hi : v i = true) :
    walsh (flip i u) v = -walsh u v := by
  let f (w : Cube k) (j : Fin k) : ℤ := if w j && v j then -1 else 1
  have term_eq : (∏ j ∈ Finset.univ.erase i, f (flip i u) j) =
      ∏ j ∈ Finset.univ.erase i, f u j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [f, flip, (Finset.mem_erase.mp hj).1]
  change (∏ j, f (flip i u) j) = -(∏ j, f u j)
  rw [← Finset.mul_prod_erase Finset.univ (f (flip i u)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (f u) (Finset.mem_univ i), term_eq]
  cases hu : u i <;> simp [f, flip, hi, hu]

private theorem walsh_sum_eq_zero {k : ℕ} (v : Cube k) (i : Fin k) (hi : v i = true) :
    (∑ u, walsh u v) = 0 := by
  have perm : (∑ u, walsh (flip i u) v) = ∑ u, walsh u v :=
    Equiv.sum_comp (flipEquiv i) (fun u => walsh u v)
  simp only [walsh_flip _ _ i hi, Finset.sum_neg_distrib] at perm
  omega

theorem walsh_column_orthogonality {k : ℕ} (v w : Cube k) :
    (∑ u : Cube k, walsh u v * walsh u w) = if v = w then (2 : ℤ)^k else 0 := by
  classical
  simp_rw [walsh_mul]
  by_cases h : v = w
  · subst w
    simp [walsh, Cube]
  · have hex : ∃ i, v i ≠ w i := by
      by_contra hn
      exact h (funext (fun j => not_not.mp ((not_exists.mp hn) j)))
    obtain ⟨i, hi⟩ := hex
    have hb : (v i != w i) = true := by
      cases hv : v i <;> cases hw : w i <;> simp_all
    simp only [h, ite_false]
    exact walsh_sum_eq_zero (fun i => v i != w i) i hb

/-- The Cauchy-Schwarz rectangle bound for integral matrices with
columns of squared norm card α and pairwise orthogonal. -/
theorem rectangle_bound_of_orthogonal {α β : Type*} [Fintype α] [DecidableEq β]
    (A : α → β → ℤ) (orth : ∀ v w, (∑ u, A u v * A u w) =
      if v = w then (Fintype.card α : ℤ) else 0)
    (X : Finset α) (Y : Finset β) :
    (∑ u ∈ X, ∑ v ∈ Y, A u v)^2 ≤ (Fintype.card α : ℤ) * X.card * Y.card := by
  let f (u : α) : ℤ := ∑ v ∈ Y, A u v
  have inner (v : β) (hv : v ∈ Y) :
      (∑ w ∈ Y, if v = w then (Fintype.card α : ℤ) else 0) = Fintype.card α := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · exact fun h => False.elim (h hv)
  have moments : (∑ u, f u ^ 2) = (Fintype.card α : ℤ) * Y.card := by
    calc
      _ = ∑ u : α, ∑ v ∈ Y, ∑ w ∈ Y, A u v * A u w := by
        simp only [f, pow_two, Finset.sum_mul_sum]
      _ = ∑ v ∈ Y, ∑ u : α, ∑ w ∈ Y, A u v * A u w := Finset.sum_comm
      _ = ∑ v ∈ Y, ∑ w ∈ Y, ∑ u : α, A u v * A u w := by
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ _v ∈ Y, (Fintype.card α : ℤ) := by
        exact Finset.sum_congr rfl (fun v hv => by simp only [orth, inner v hv])
      _ = _ := by simp [mul_comm]
  have smallMoment : (∑ u ∈ X, f u ^ 2) ≤ (Fintype.card α : ℤ) * Y.card := by
    rw [← moments]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
      (fun u _ _ => sq_nonneg (f u))
  have cauchy : (∑ u ∈ X, f u)^2 ≤ (X.card : ℤ) * ∑ u ∈ X, f u ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℤ)) f
  change (∑ u ∈ X, f u)^2 ≤ _
  exact cauchy.trans (by
    simpa only [mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left smallMoment (show (0 : ℤ) ≤ X.card by positivity))

theorem walsh_rectangle_bound {k : ℕ} (X Y : Finset (Cube k)) :
    (∑ u ∈ X, ∑ v ∈ Y, walsh u v)^2 ≤ (2 : ℤ)^k * X.card * Y.card := by
  classical
  have hcard : (Fintype.card (Cube k) : ℤ) = (2 : ℤ)^k := by
    simp [Cube]
  have orth v w : (∑ u : Cube k, walsh u v * walsh u w) =
      if v = w then (Fintype.card (Cube k) : ℤ) else 0 := by
    rw [hcard]
    exact walsh_column_orthogonality v w
  simpa only [hcard] using rectangle_bound_of_orthogonal walsh orth X Y

/-- Calibrate a cropped Walsh matrix by keeping exactly d entries of
one sign. Every rectangle in the resulting binary pad has score at most L². -/
theorem exists_calibrated_cells (k p d L : ℕ) (fits : p ≤ 2^k)
    (capacity : 2*d ≤ p*p) (scale : (2^k)^3 ≤ L^4) :
    ∃ T : Finset (Fin p × Fin p), T.card = d ∧
      ∀ X Y : Finset (Fin p),
        (∑ i ∈ X, ∑ j ∈ Y, if (i, j) ∈ T then (1 : ℤ) else -1) ≤ (L : ℤ)^2 := by
  classical
  let e : Fin (2^k) ≃ Cube k := Fintype.equivOfCardEq (by simp [Cube])
  let emb : Fin p ↪ Cube k := (Fin.castLEEmb fits).trans e.toEmbedding
  let W (i j : Fin p) : ℤ := walsh (emb i) (emb j)
  let signed (normal : Bool) (i j : Fin p) : ℤ := if normal then W i j else -W i j
  let positive (normal : Bool) : Finset (Fin p × Fin p) :=
    Finset.univ.filter (fun ij => signed normal ij.1 ij.2 = 1)
  have cell_sign (normal : Bool) (i j : Fin p) :
      signed normal i j = 1 ∨ signed normal i j = -1 := by
    rcases walsh_sign (emb i) (emb j) with h | h <;>
      cases normal <;> simp [signed, W, h]
  have union : positive true ∪ positive false = Finset.univ := by
    ext ij
    simp only [positive, signed, ite_true, Bool.false_eq_true, ite_false, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases walsh_sign (emb ij.1) (emb ij.2) with h | h <;> simp [W, h]
  have disjoint : Disjoint (positive true) (positive false) := by
    refine Finset.disjoint_left.mpr ?_
    intro ij yes no
    have hyes := (Finset.mem_filter.mp yes).2
    have hno := (Finset.mem_filter.mp no).2
    simp only [signed, ite_true, Bool.false_eq_true, ite_false] at hyes hno
    omega
  have bothCards : (positive true).card + (positive false).card = p*p := by
    rw [← Finset.card_union_of_disjoint disjoint, union]
    simp [Fintype.card_prod]
  have chooseSign : ∃ normal : Bool, d ≤ (positive normal).card := by
    by_cases enough : d ≤ (positive true).card
    · exact ⟨true, enough⟩
    · exact ⟨false, by omega⟩
  obtain ⟨normal, enough⟩ := chooseSign
  obtain ⟨T, hsub, hcard⟩ := Finset.exists_subset_card_eq enough
  refine ⟨T, hcard, ?_⟩
  intro X Y
  have rect := walsh_rectangle_bound (X.map emb) (Y.map emb)
  simp only [Finset.sum_map, Finset.card_map] at rect
  have bX : (X.card : ℤ) ≤ (2 : ℤ)^k := by
    have h : X.card ≤ 2^k := (by simpa using Finset.card_le_univ X : X.card ≤ p).trans fits
    exact_mod_cast h
  have bY : (Y.card : ℤ) ≤ (2 : ℤ)^k := by
    have h : Y.card ≤ 2^k := (by simpa using Finset.card_le_univ Y : Y.card ≤ p).trans fits
    exact_mod_cast h
  have scaleInt : ((2 : ℤ)^k)^3 ≤ (L : ℤ)^4 := by exact_mod_cast scale
  have rect_bound : (∑ i ∈ X, ∑ j ∈ Y, W i j)^2 ≤ (L : ℤ)^4 := calc
    _ ≤ (2 : ℤ)^k * X.card * Y.card := rect
    _ ≤ ((2 : ℤ)^k)^3 := by
      rw [show ((2 : ℤ)^k)^3 = (2 : ℤ)^k * (2 : ℤ)^k * (2 : ℤ)^k by ring]
      have base : (0 : ℤ) ≤ (2 : ℤ)^k := pow_nonneg (by norm_num) k
      have col : (0 : ℤ) ≤ Y.card := Int.natCast_nonneg _
      exact mul_le_mul (mul_le_mul_of_nonneg_left bX base) bY col (mul_nonneg base base)
    _ ≤ _ := scaleInt
  have signed_bound : (∑ i ∈ X, ∑ j ∈ Y, signed normal i j)^2 ≤ (L : ℤ)^4 := by
    cases normal <;> simpa [signed] using rect_bound
  have signed_le : (∑ i ∈ X, ∑ j ∈ Y, signed normal i j) ≤ (L : ℤ)^2 := by
    by_contra h
    let z := ∑ i ∈ X, ∑ j ∈ Y, signed normal i j
    have lo : 0 < z - (L : ℤ)^2 := sub_pos.mpr (lt_of_not_ge h)
    have hi : 0 < z + (L : ℤ)^2 := by nlinarith [sq_nonneg (L : ℤ)]
    have hz : z^2 ≤ (L : ℤ)^4 := signed_bound
    nlinarith [mul_pos lo hi]
  refine le_trans ?_ signed_le
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases inside : (i, j) ∈ T
  · have h : signed normal i j = 1 := (Finset.mem_filter.mp (hsub inside)).2
    simp [inside, h]
  · rcases cell_sign normal i j with h | h <;> simp [inside, h]

theorem exists_calibrated_pad (k p d L : ℕ) (fits : p ≤ 2^k)
    (capacity : 2*d ≤ p*p) (scale : (2^k)^3 ≤ L^4) :
    ∃ P : Fin p → Fin p → Bool,
      (∑ i, ∑ j, if P i j then (1 : ℤ) else 0) = d ∧
      ∀ X Y : Finset (Fin p),
        (∑ i ∈ X, ∑ j ∈ Y, if P i j then (1 : ℤ) else -1) ≤ (L : ℤ)^2 := by
  classical
  obtain ⟨T, hcard, hscore⟩ := exists_calibrated_cells k p d L fits capacity scale
  refine ⟨fun i j => decide ((i, j) ∈ T), ?_, ?_⟩
  · simp only [decide_eq_true_eq]
    rw [← Fintype.sum_prod_type (f := fun ij : Fin p × Fin p =>
      if ij ∈ T then (1 : ℤ) else 0)]
    rw [Finset.sum_boole]
    have h : (Finset.univ.filter (fun ij => ij ∈ T)) = T := by ext ij; simp
    rw [h, hcard]
  · simpa only [decide_eq_true_eq] using hscore

end PEqualNP.Research.RankOneHadamard
