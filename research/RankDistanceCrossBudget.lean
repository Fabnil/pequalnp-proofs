import Mathlib

open scoped BigOperators

namespace RankDistanceCrossBudget

open Matrix

variable {F A B C D : Type*} [Field F] [DecidableEq F]
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def hamming (X Y : Matrix A B F) : ℕ :=
  ∑ i, ∑ j, if X i j ≠ Y i j then 1 else 0

omit [Field F] in
private theorem hamming_eq_filter (X Y : Matrix A B F) :
    hamming X Y = (Finset.univ.filter fun p : A × B => X p.1 p.2 ≠ Y p.1 p.2).card := by
  calc
    _ = ∑ p : A × B, if X p.1 p.2 ≠ Y p.1 p.2 then (1 : ℕ) else 0 := by
      unfold hamming
      rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = _ := Finset.sum_boole _ _

omit [DecidableEq F] [Fintype A] in
private theorem rank_add_bound (X Y : Matrix A B F) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  calc
    _ ≤ Module.finrank F (X.mulVecLin.range ⊔ Y.mulVecLin.range : Submodule F (A → F)) := by
      apply Submodule.finrank_mono
      rw [Matrix.mulVecLin_add]
      rintro _ ⟨z, rfl⟩
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨z, rfl⟩)
        (Submodule.mem_sup_right ⟨z, rfl⟩)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

private theorem rank_le_card_nonzero (E : Matrix A B F) :
    E.rank ≤ (Finset.univ.filter fun p : A × B => E p.1 p.2 ≠ 0).card := by
  classical
  let s := Finset.univ.filter fun p : A × B => E p.1 p.2 ≠ 0
  have hsub : Function.support E.row ⊆ (s.image Prod.fst : Finset A) := by
    intro i hi
    have hex : ∃ j, E i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hi (funext h)
    obtain ⟨j, hj⟩ := hex
    change i ∈ s.image Prod.fst
    exact Finset.mem_image.mpr ⟨(i, j), by simp [s, hj], rfl⟩
  exact (Matrix.rank_le_card_of_support_subset E (s.image Prod.fst) hsub).trans Finset.card_image_le

/-- Changing `hamming X Y` entries can increase rank by at most that amount. -/
theorem rank_le_rank_add_hamming (X Y : Matrix A B F) :
    X.rank ≤ Y.rank + hamming X Y := by
  have hcard : (Finset.univ.filter fun p : A × B => (X - Y) p.1 p.2 ≠ 0).card =
      hamming X Y := by
    simp only [Matrix.sub_apply, sub_ne_zero, hamming_eq_filter]
  calc
    _ = (Y + (X - Y)).rank := by congr 1; abel
    _ ≤ Y.rank + (X - Y).rank := rank_add_bound _ _
    _ ≤ _ := Nat.add_le_add_left ((rank_le_card_nonzero (X - Y)).trans hcard.le) _

omit [DecidableEq F] [Fintype A] [Fintype C] in
private theorem rank_diag_blocks (H : Matrix A B F) (K : Matrix C D F) :
    (fromBlocks H 0 0 K).rank = H.rank + K.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow A C F F
  have hRange : Submodule.map e.toLinearMap (fromBlocks H 0 0 K).mulVecLin.range =
      (H.mulVecLin.prodMap K.mulVecLin).range := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨(y ∘ Sum.inl, y ∘ Sum.inr), ?_⟩
      apply Prod.ext <;> ext i <;> simp [e, Matrix.fromBlocks_mulVec]
    · rintro ⟨⟨y, z⟩, rfl⟩
      refine ⟨(fromBlocks H 0 0 K).mulVecLin (Sum.elim y z), ⟨_, rfl⟩, ?_⟩
      apply Prod.ext <;> ext i <;> simp [e, Matrix.fromBlocks_mulVec]
  rw [Matrix.rank, ← e.finrank_map_eq, hRange, LinearMap.range_prodMap,
    (Submodule.prodEquiv H.mulVecLin.range K.mulVecLin.range).finrank_eq, Module.finrank_prod]
  rfl

omit [Field F] in
private theorem hamming_blocks
    (H H' : Matrix A B F) (U U' : Matrix A D F)
    (V V' : Matrix C B F) (K K' : Matrix C D F) :
    hamming (fromBlocks H U V K) (fromBlocks H' U' V' K') =
      hamming H H' + hamming U U' + hamming V V' + hamming K K' := by
  simp [hamming, Fintype.sum_sum_type, Finset.sum_add_distrib, add_assoc]
  ac_rfl

omit [Field F] in
private theorem hamming_self (X : Matrix A B F) : hamming X X = 0 := by simp [hamming]

/-- Off-diagonal errors can buy at most one additional diagonal rank unit each. -/
theorem rank_diagonal_le_rank_add_cross
    (H : Matrix A B F) (U : Matrix A D F) (V : Matrix C B F) (K : Matrix C D F) :
    H.rank + K.rank ≤ (fromBlocks H U V K).rank + hamming 0 U + hamming 0 V := by
  have h := rank_le_rank_add_hamming (fromBlocks H 0 0 K) (fromBlocks H U V K)
  rw [rank_diag_blocks, hamming_blocks] at h
  simpa only [hamming_self, zero_add, add_zero, add_assoc] using h

/-- When lowering core rank costs at least the rank units lost, the pad forces its rank in errors. -/
theorem independent_block_cost_lower
    (H H' : Matrix A B F) (U : Matrix A D F) (V : Matrix C B F) (K K' : Matrix C D F)
    (r base : ℕ) (hrank : (fromBlocks H' U V K').rank ≤ r)
    (hbudget : base + (r - H'.rank) ≤ hamming H H') :
    base + K.rank ≤ hamming (fromBlocks H 0 0 K) (fromBlocks H' U V K') := by
  have hcoreRank : H'.rank ≤ r := by
    have h := Matrix.rank_submatrix_le (fromBlocks H' U V K') Sum.inl Sum.inl
    have hcore : (fromBlocks H' U V K').submatrix Sum.inl Sum.inl = H' := rfl
    rw [hcore] at h
    exact h.trans hrank
  have hcross := rank_diagonal_le_rank_add_cross H' U V K'
  have hpad := rank_le_rank_add_hamming K K'
  rw [hamming_blocks]
  omega

/-- Fix one disagreement at the expense of at most one additional rank unit. -/
theorem exists_rank_repair (X Y : Matrix A B F) (h : 0 < hamming X Y) :
    ∃ Z : Matrix A B F, Z.rank ≤ Y.rank + 1 ∧ hamming X Z + 1 = hamming X Y := by
  classical
  let s := Finset.univ.filter fun p : A × B => X p.1 p.2 ≠ Y p.1 p.2
  have hs : 0 < s.card := by simpa [s, hamming_eq_filter] using h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hs
  have hne := (Finset.mem_filter.mp hp).2
  let Z : Matrix A B F := Matrix.of fun i j => if (i, j) = p then X i j else Y i j
  have hchanged : hamming Z Y = 1 := by
    rw [hamming_eq_filter]
    have hs' : (Finset.univ.filter fun t : A × B => Z t.1 t.2 ≠ Y t.1 t.2) = {p} := by
      ext t
      by_cases ht : t = p <;> simp [Z, ht, hne]
    simp [hs']
  have hrepair : hamming X Z + 1 = hamming X Y := by
    rw [hamming_eq_filter, hamming_eq_filter]
    have hs' : (Finset.univ.filter fun t : A × B => X t.1 t.2 ≠ Z t.1 t.2) = s.erase p := by
      ext t
      by_cases ht : t = p <;> simp [Z, s, ht]
    rw [hs']
    exact Finset.card_erase_add_one hp
  exact ⟨Z, by simpa [hchanged] using rank_le_rank_add_hamming Z Y, hrepair⟩

private theorem has_rigidity_budget (r : ℕ) (X : Matrix A B F) :
    ∃ e, ∃ Y : Matrix A B F, Y.rank ≤ r ∧ hamming X Y ≤ e := by
  exact ⟨hamming X 0, 0, by simp, le_rfl⟩

noncomputable def rigidity (r : ℕ) (X : Matrix A B F) : ℕ := by
  classical
  exact Nat.find (has_rigidity_budget r X)

private theorem rigidity_le_of_rank (r : ℕ) (X Y : Matrix A B F) (hy : Y.rank ≤ r) :
    rigidity r X ≤ hamming X Y := by
  classical
  exact Nat.find_min' (has_rigidity_budget r X) ⟨Y, hy, le_rfl⟩

private theorem rigidity_attained (r : ℕ) (X : Matrix A B F) :
    ∃ Y : Matrix A B F, Y.rank ≤ r ∧ hamming X Y = rigidity r X := by
  classical
  obtain ⟨Y, hy, he⟩ := Nat.find_spec (has_rigidity_budget r X)
  exact ⟨Y, hy, le_antisymm he (rigidity_le_of_rank r X Y hy)⟩

private theorem rigidity_mono_rank (X : Matrix A B F) {s r : ℕ} (hsr : s ≤ r) :
    rigidity r X ≤ rigidity s X := by
  obtain ⟨Y, hy, he⟩ := rigidity_attained s X
  rw [← he]
  exact rigidity_le_of_rank r X Y (hy.trans hsr)

private theorem rigidity_rank_step (X : Matrix A B F) (r : ℕ) (h : 0 < rigidity r X) :
    rigidity (r + 1) X + 1 ≤ rigidity r X := by
  obtain ⟨Y, hy, he⟩ := rigidity_attained r X
  obtain ⟨Z, hz, hzdist⟩ := exists_rank_repair X Y (by rwa [he])
  have hmin := rigidity_le_of_rank (r + 1) X Z (hz.trans (Nat.add_le_add_right hy 1))
  omega

private theorem rigidity_rank_budget (X : Matrix A B F) {s r : ℕ}
    (hsr : s ≤ r) (h : 0 < rigidity r X) :
    rigidity r X + (r - s) ≤ rigidity s X := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hsr
  clear hsr
  induction n with
  | zero => simp
  | succ n ih =>
    change 0 < rigidity (s + n + 1) X at h
    change rigidity (s + n + 1) X + (s + n + 1 - s) ≤ rigidity s X
    have hprev : 0 < rigidity (s + n) X :=
      h.trans_le (rigidity_mono_rank X (Nat.le_succ (s + n)))
    have hstep := rigidity_rank_step X (s + n) hprev
    specialize ih hprev
    omega

/-- A separately diagonal pad forces at least its own rank in extra errors. -/
theorem rigidity_diag_lower (H : Matrix A B F) (K : Matrix C D F) (r : ℕ)
    (hpos : 0 < rigidity r H) :
    rigidity r H + K.rank ≤ rigidity r (fromBlocks H 0 0 K) := by
  obtain ⟨Y, hyRank, hyCost⟩ := rigidity_attained r (fromBlocks H 0 0 K)
  let H' := Y.submatrix Sum.inl Sum.inl
  let U := Y.submatrix Sum.inl Sum.inr
  let V := Y.submatrix Sum.inr Sum.inl
  let K' := Y.submatrix Sum.inr Sum.inr
  have hyBlocks : fromBlocks H' U V K' = Y := by
    ext (i | i) (j | j) <;> rfl
  have hcoreRank : H'.rank ≤ r := (Matrix.rank_submatrix_le Y Sum.inl Sum.inl).trans hyRank
  have hbudget := (rigidity_rank_budget H hcoreRank hpos).trans (rigidity_le_of_rank _ H H' le_rfl)
  have h := independent_block_cost_lower H H' U V K K' r (rigidity r H)
    (by rwa [hyBlocks]) hbudget
  rwa [hyBlocks, hyCost] at h

end RankDistanceCrossBudget

#print axioms RankDistanceCrossBudget.independent_block_cost_lower
#print axioms RankDistanceCrossBudget.rigidity_diag_lower
