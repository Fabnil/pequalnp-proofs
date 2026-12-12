import Mathlib

open Finset RealInnerProductSpace

namespace CoverFrameEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J]

/-- A test family whose frame operator is bounded by a scalar operator
plus a rank-one term. Only the dimension of the column space is charged. -/
theorem test_bound (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (y : J → V) (h : J → E) (u : E) (a b : ℝ) (hb : 0 ≤ b)
    (frame : ∀ x : E, (∑ j, ⟪h j, x⟫ ^ 2) ≤ a * ‖x‖ ^ 2 + b * ⟪x, u⟫ ^ 2) :
    (∑ j, ⟪h j, (y j : E)⟫) ^ 2 ≤
      (a * Module.finrank ℝ V + b * ‖u‖ ^ 2) * ∑ j, ‖y j‖ ^ 2 := by
  classical
  let B := stdOrthonormalBasis ℝ V
  let e := V.subtypeₗᵢ ∘ B
  have ho : Orthonormal ℝ e := B.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have hu : ∑ i, ⟪e i, u⟫ ^ 2 ≤ ‖u‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using ho.sum_inner_products_le (s := univ) u
  have h1 : ∑ j, ∑ i, ⟪h j, e i⟫ ^ 2 ≤ a * Module.finrank ℝ V + b * ‖u‖ ^ 2 := by
    rw [sum_comm]
    refine (sum_le_sum (fun i _ ↦ frame (e i))).trans ?_
    simp only [ho.1, one_pow, mul_one, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [mul_comm _ a]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hb)
  have represent (j : J) : (∑ i, ⟪h j, e i⟫ * ⟪B i, y j⟫) = ⟪h j, (y j : E)⟫ := by
    have hh := congrArg (fun z : V ↦ ⟪h j, V.subtypeₗᵢ z⟫) (B.sum_repr (y j))
    simpa [map_sum, inner_sum, real_inner_smul_right, OrthonormalBasis.repr_apply_apply,
      mul_comm, e] using hh
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (J × Fin (Module.finrank ℝ V)))
    (fun ji ↦ ⟪h ji.1, e ji.2⟫) (fun ji ↦ ⟪B ji.2, y ji.1⟫)
  simp only [Fintype.sum_prod_type, represent, B.sum_sq_inner_right] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right h1 (by positivity))

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem gram_frame (H : I → J → ℝ) (a b : ℝ)
    (gram : ∀ i k, (∑ j, H i j * H k j) = (if i = k then a else 0) + b)
    (x : I → ℝ) :
    (∑ j, (∑ i, x i * H i j) ^ 2) = a * (∑ i, x i ^ 2) + b * (∑ i, x i) ^ 2 := by
  have h (j : J) : (∑ i, x i * H i j) ^ 2 =
      ∑ i, ∑ k, x i * x k * (H i j * H k j) := by
    simp only [sq, sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring
  simp_rw [h]
  rw [sum_comm]
  calc
    _ = ∑ i, ∑ k, x i * x k * ((if i = k then a else 0) + b) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [← mul_sum, gram]
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
        ↓reduceIte, ← sum_mul, ← mul_sum, sq]
      ring

/-- Arbitrary real low-rank factorizations. The test is constant on their support. -/
theorem factor_energy {m : ℕ} (H Y : I → J → ℝ) (a b wgt : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (gram : ∀ i k, (∑ j, H i j * H k j) = (if i = k then a else 0) + b)
    (supp : ∀ i j, Y i j ≠ 0 → H i j = wgt)
    (r : Fin m → I → ℝ) (c : Fin m → J → ℝ)
    (fac : ∀ i j, Y i j = ∑ t, c t j * r t i) :
    (wgt * (∑ j, ∑ i, Y i j))^2 ≤
      (a * m + b * Fintype.card I) * (∑ j, ∑ i, Y i j ^ 2) := by
  classical
  let u : EuclideanSpace ℝ I := WithLp.toLp 2 (fun _ ↦ 1)
  let h : J → EuclideanSpace ℝ I := fun j ↦ WithLp.toLp 2 (fun i ↦ H i j)
  let w : Fin m → EuclideanSpace ℝ I := fun t ↦ WithLp.toLp 2 (r t)
  let V := Submodule.span ℝ (Set.range w)
  have hV : Module.finrank ℝ V ≤ m := by
    simpa [Set.finrank, V] using (finrank_range_le_card (R := ℝ) w)
  let y : J → V := fun j ↦ ⟨∑ t, c t j • w t, Submodule.sum_mem _ fun t _ ↦
    V.smul_mem _ (Submodule.subset_span (Set.mem_range_self t))⟩
  have hy (j : J) : ((y j : V) : EuclideanSpace ℝ I) =
      WithLp.toLp 2 (fun i ↦ Y i j) := by
    ext i
    change (∑ t, c t j • w t).ofLp i = Y i j
    simp [w, fac]
  have hu : ‖u‖ ^ 2 = (Fintype.card I : ℝ) := by simp [EuclideanSpace.real_norm_sq_eq, u]
  have hf (x : EuclideanSpace ℝ I) :
      (∑ j, ⟪h j, x⟫ ^ 2) ≤ a * ‖x‖ ^ 2 + b * ⟪x, u⟫ ^ 2 := by
    apply le_of_eq
    simpa [PiLp.inner_apply, Real.inner_apply, EuclideanSpace.real_norm_sq_eq, h, u] using
      gram_frame H a b gram x.ofLp
  have hs : (∑ j, ⟪h j, (y j : EuclideanSpace ℝ I)⟫) =
      wgt * (∑ j, ∑ i, Y i j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hy, PiLp.inner_apply, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases he : Y i j = 0
    · simp [h, he]
    · simp [h, supp i j he, mul_comm]
  have hq : (∑ j, ‖y j‖ ^ 2) = ∑ j, ∑ i, Y i j ^ 2 := by
    apply sum_congr rfl
    intro j _
    change ‖(y j : EuclideanSpace ℝ I)‖ ^ 2 = _
    rw [hy, EuclideanSpace.real_norm_sq_eq]
  have ht := test_bound V y h u a b hb hf
  rw [hs, hq, hu] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hV) ha) le_rfl) (by positivity))

theorem rank14_energy (H Y : Fin 25 → J → ℝ)
    (gram : ∀ i k, (∑ j, H i j * H k j) = (if i = k then 4500 else 0) + 4890)
    (supp : ∀ i j, Y i j ≠ 0 → H i j = 19)
    (r : Fin 14 → Fin 25 → ℝ) (c : Fin 14 → J → ℝ)
    (fac : ∀ i j, Y i j = ∑ t, c t j * r t i) :
    let S := ∑ j, ∑ i, Y i j
    let Q := ∑ j, ∑ i, Y i j ^ 2
    19 * S^2 ≤ 9750 * Q ∧ 45 < Q - 3*S + 1200 ∧
      (S ≤ 742 → 46 < Q - 3*S + 1200) := by
  have ht := factor_energy H Y 4500 4890 19 (by norm_num) (by norm_num) gram supp r c fac
  rw [Fintype.card_fin] at ht
  generalize (∑ j, ∑ i, Y i j) = S at *
  generalize (∑ j, ∑ i, Y i j ^ 2) = Q at *
  have he : 19 * S^2 ≤ 9750 * Q := by norm_num at ht; nlinarith
  refine ⟨he, ?_, ?_⟩
  · nlinarith [sq_nonneg (38*S-29250)]
  · intro hS
    nlinarith [sq_nonneg (S-742)]

/-- The card's incidence masks, in their stated order. -/
def masks : List ℕ :=
  [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852,
   83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113,
   285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476,
   541132296, 545392688]

def entry (i : Fin 25) (j : Fin 30) : ℤ :=
  if (masks.getD i.val 0).testBit j.val = false then 19 else -11

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
theorem gram_table : ∀ i k, (∑ j, entry i j * entry k j) =
    (if i = k then 4500 else 0) + 4890 := by
  decide +kernel

def covCount (Y : Fin 25 → Fin 30 → ℕ) : ℕ := ∑ j, ∑ i, Y i j

def tripleCharge (Y : Fin 25 → Fin 30 → ℕ) : ℕ :=
  ∑ j, ∑ i, (Y i j - 1).choose 2

set_option maxHeartbeats 1600000 in
theorem ag25_charge (Y : Fin 25 → Fin 30 → ℕ)
    (cover : ∀ i j, Y i j ≠ 0 ↔ (masks.getD i.val 0).testBit j.val = false)
    (r : Fin 14 → Fin 25 → ℝ) (c : Fin 14 → Fin 30 → ℝ)
    (fac : ∀ i j, (Y i j : ℝ) = ∑ t, c t j * r t i) :
    23 ≤ tripleCharge Y ∧ (covCount Y ≤ 742 → 24 ≤ tripleCharge Y) := by
  let H : Fin 25 → Fin 30 → ℝ := fun i j ↦ (entry i j : ℝ)
  let Z : Fin 25 → Fin 30 → ℝ := fun i j ↦ (Y i j : ℝ)
  have hG (i k : Fin 25) :
      (∑ j, H i j * H k j) = (if i = k then 4500 else 0) + 4890 := by
    unfold H
    by_cases h : i = k
    · subst i
      have hg := gram_table k k
      simp only [↓reduceIte] at hg ⊢
      exact_mod_cast hg
    · simp only [h, ↓reduceIte]
      have hg := gram_table i k
      simp only [h, ↓reduceIte] at hg
      exact_mod_cast hg
  have hz (i : Fin 25) (j : Fin 30) (h : Z i j ≠ 0) : H i j = 19 := by
    unfold Z at h
    have hy := (cover i j).mp (by exact_mod_cast h)
    simp only [H, entry, hy, ↓reduceIte]
    norm_num
  let T := fun (i : Fin 25) (j : Fin 30) ↦ if (masks.getD i.val 0).testBit j.val = false
    then (1 : ℕ) else 0
  have hT : (∑ j, ∑ i, T i j) = 600 := by decide +kernel
  have charge (i : Fin 25) (j : Fin 30) :
      Z i j ^ 2 - 3 * Z i j + 2 * T i j = 2 * ((Y i j - 1).choose 2 : ℝ) := by
    by_cases h : Y i j = 0
    · have h' := mt (cover i j).mpr (not_not.mpr h)
      simp only [T, ite_eq_right h']
      simp [Z, h]
    · have h' := (cover i j).mp h
      simp only [T, ite_eq_left h']
      have h1 : 1 ≤ Y i j := Nat.one_le_iff_ne_zero.mpr h
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
      cases k with
      | zero => norm_num [Z, hk]
      | succ k =>
        have he : Y i j - 1 = k + 1 := by omega
        have hc : 2 * (k+1).choose 2 = (k+1) * k := by
          rw [mul_comm]
          simpa using (Nat.add_one_mul_choose_eq k 1).symm
        have hcr : (2 : ℝ) * ((k+1).choose 2 : ℝ) = (k+1) * k := by exact_mod_cast hc
        rw [he, hcr]
        simp [Z, hk]
        ring
  have htotal : (∑ j, ∑ i, Z i j ^ 2) - 3 * (∑ j, ∑ i, Z i j) + 1200 =
      2 * (tripleCharge Y : ℝ) := by
    have hh := sum_congr (s₁ := univ) rfl (fun j _ ↦
      sum_congr (s₁ := univ) rfl (fun i _ ↦ charge i j))
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, hT] at hh
    unfold tripleCharge
    have h600 : 2 * ((600 : ℕ) : ℝ) = 1200 := by norm_num
    rw [h600] at hh
    exact hh
  obtain ⟨_, hmin, hmore⟩ := rank14_energy H Z hG hz r c fac
  rw [htotal] at hmin hmore
  have hm : 45 < 2 * tripleCharge Y := by exact_mod_cast hmin
  refine ⟨by omega, fun hs ↦ ?_⟩
  have hx : (∑ j, ∑ i, Z i j) ≤ 742 := by
    unfold Z
    unfold covCount at hs
    exact_mod_cast hs
  have hmx : 46 < 2 * tripleCharge Y := by exact_mod_cast hmore hx
  omega

abbrev Rect := Finset (Fin 25) × Finset (Fin 30)

def mult (F : Fin 14 → Rect) (i : Fin 25) (j : Fin 30) : ℕ :=
  ∑ t, if i ∈ (F t).1 ∧ j ∈ (F t).2 then 1 else 0

def covers (F : Fin 14 → Rect) : Prop :=
  ∀ i j, (∃ t, i ∈ (F t).1 ∧ j ∈ (F t).2) ↔
    (masks.getD i.val 0).testBit j.val = false

/-- All covers are allowed, without maximality, shape or degree hypotheses. -/
theorem cover14_charge (F : Fin 14 → Rect) (hc : covers F) :
    23 ≤ tripleCharge (mult F) ∧ (covCount (mult F) ≤ 742 → 24 ≤ tripleCharge (mult F)) := by
  apply ag25_charge (mult F) _
    (fun t i ↦ if i ∈ (F t).1 then 1 else 0)
    (fun t j ↦ if j ∈ (F t).2 then 1 else 0)
  · intro i j
    unfold mult
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro t _
    split_ifs <;> simp_all
  · intro i j
    rw [← hc]
    simp [mult, Finset.sum_boole]

theorem no_double_cover (F : Fin 14 → Rect) (hc : covers F)
    (cap : ∀ i j, mult F i j ≤ 2) : False := by
  have ht : tripleCharge (mult F) = 0 := by
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro i _
    exact Nat.choose_eq_zero_of_lt (by have := cap i j; omega)
  have hn := (cover14_charge F hc).1
  omega

/-- The optimized constant and the step from energy to bounded multiplicity.
The parameter q is the order. K bounds each positive multiplicity. -/
theorem charge_arithmetic (q m K S Q : ℝ) (hq : 1 < q) (hm : 1 < m)
    (hk : 0 < K) (hs : 0 < S)
    (energy : ((q + m)*S)^2 ≤
      ((q^3*(q+1)^2)*m + q*(q+1)*((m-1)^2-(q+1))*q^2) * Q)
    (upper : Q ≤ (K+1)*S - K*(q^2*(q^2-1))) :
    4*K*(q^2-1) ≤ (m-1)*(q*(K-1)^2+4*K) := by
  have hq0 : 0 < q := by linarith
  have hm0 : 0 < m := by linarith
  have h1 : (q+m)*S^2 ≤ q^3*(q+1)*(m-1)*Q := by
    apply le_of_mul_le_mul_left _ (show 0 < q+m by positivity)
    convert energy using 1 <;> ring
  have h2 : 4*K*(q^2*(q^2-1))*Q ≤ (K+1)^2*S^2 := by
    have hpos : 0 ≤ 4*K*(q^2*(q^2-1)) := by
      have ht : 0 < q^2-1 := by nlinarith
      positivity
    have h := mul_le_mul_of_nonneg_left upper hpos
    nlinarith [sq_nonneg ((K+1)*S - 2*K*(q^2*(q^2-1)))]
  have h3 : 4*K*(q^2*(q^2-1)) * (q+m) ≤ q^3*(q+1)*(m-1)*(K+1)^2 := by
    have ht : 0 < q^2-1 := by nlinarith
    have hu : 0 < m-1 := by linarith
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
    calc
      _ = 4*K*(q^2*(q^2-1))*((q+m)*S^2) := by ring
      _ ≤ 4*K*(q^2*(q^2-1))*(q^3*(q+1)*(m-1)*Q) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = q^3*(q+1)*(m-1)*(4*K*(q^2*(q^2-1))*Q) := by ring
      _ ≤ q^3*(q+1)*(m-1)*((K+1)^2*S^2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < q^2*(q+1) by positivity)
  linear_combination h3

omit [Fintype I] in
/-- The Gram identity for a balanced incidence design of affine-plane parameters. -/
theorem affine_gram (L : I → J → ℝ) (q m : ℝ)
    (hc : (Fintype.card J : ℝ) = q*(q+1))
    (hr : ∀ i, ∑ j, L i j = q+1)
    (hip : ∀ i k, (∑ j, L i j * L k j) = (if i = k then q else 0) + 1)
    (i k : I) :
    (∑ j, ((q+m)-q*(q+1)*L i j)*((q+m)-q*(q+1)*L k j)) =
      (if i = k then q^3*(q+1)^2 else 0) + q*(q+1)*((m-1)^2-(q+1)) := by
  have he (j : J) :
      ((q+m)-q*(q+1)*L i j)*((q+m)-q*(q+1)*L k j) =
      (q+m)^2 - ((q+m)*q*(q+1)) * L i j - ((q+m)*q*(q+1)) * L k j +
      (q*(q+1))^2 * (L i j * L k j) := by ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hr, hip]
  rw [sum_const, card_univ, nsmul_eq_mul, hc]
  split <;> ring

/-- For an affine plane of order q ≥ 3, any cover with r ≥ q rectangles
and multiplicity at most K obeys the displayed rank lower bound.
The factorization need not consist of rectangle indicators. -/
theorem affine_bounded_overlap {m : ℕ} (q K : ℝ) (hq : 3 ≤ q) (hm : q ≤ m)
    (hk : 1 ≤ K) (L Y : I → J → ℝ)
    (hi : (Fintype.card I : ℝ) = q^2) (hj : (Fintype.card J : ℝ) = q*(q+1))
    (hr : ∀ i, ∑ j, L i j = q+1)
    (hip : ∀ i k, (∑ j, L i j * L k j) = (if i = k then q else 0) + 1)
    (hsup : ∀ i j, (L i j = 1 ∧ Y i j = 0) ∨ (L i j = 0 ∧ 1 ≤ Y i j ∧ Y i j ≤ K))
    (r : Fin m → I → ℝ) (c : Fin m → J → ℝ)
    (fac : ∀ i j, Y i j = ∑ t, c t j * r t i) :
    4*K*(q^2-1) ≤ ((m:ℝ)-1)*(q*(K-1)^2+4*K) := by
  have hq0 : 0 < q := by linarith
  have hb : (0:ℝ) ≤ ((m:ℝ)-1)^2-(q+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ (m:ℝ)+q-2 by linarith)]
  let H := fun i j ↦ q+(m:ℝ)-q*(q+1)*L i j
  have hs (i : I) (j : J) (hy : Y i j ≠ 0) : H i j = q+(m:ℝ) := by
    have hl := ((hsup i j).resolve_left (fun h ↦ hy h.2)).1
    simp [H, hl]
  have he := factor_energy H Y _ _ _ (by positivity) (by positivity)
    (affine_gram L q m hj hr hip) hs r c fac
  rw [hi] at he
  have hn : (∑ j, ∑ i, (1 - L i j)) = q^2*(q^2-1) := by
    rw [sum_comm]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, hr, hi, hj]
    ring
  have hpos : 0 < ∑ j, ∑ i, Y i j := by
    have hq1 : 0 < q^2 - 1 := by nlinarith
    refine lt_of_lt_of_le (show 0 < q^2*(q^2-1) by positivity) ?_
    rw [← hn]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro i _
    rcases hsup i j with ⟨hl, hy⟩ | ⟨hl, hy, _⟩ <;> linarith
  apply charge_arithmetic q m K _ _ (by linarith) (by linarith) (by linarith) hpos he
  rw [← hn]
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro i _
  rcases hsup i j with ⟨hl, hy⟩ | ⟨hl, hy, hK⟩
  · simp [hl, hy]
  · rw [hl]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hK)]

end CoverFrameEnergy
