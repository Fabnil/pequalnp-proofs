import Mathlib

open Finset

namespace ShortMomentModulus

def mass {ι : Type*} [DecidableEq ι] (S U : Finset ι) (p : ι → ℝ) : ℝ :=
  (∏ i ∈ U, p i) * ∏ i ∈ S \ U, (1 - p i)

theorem cardinal_mgf {ι : Type*} [DecidableEq ι] (S : Finset ι) (p : ι → ℝ) :
    ∑ U ∈ S.powerset, (2 : ℝ) ^ U.card * mass S U p =
      ∏ i ∈ S, (1 + p i) := by
  calc
    _ = ∑ U ∈ S.powerset, (∏ i ∈ U, (2 * p i)) * ∏ i ∈ S \ U, (1 - p i) := by
      apply sum_congr rfl
      intro U _
      rw [mass, prod_mul_distrib, prod_const, mul_assoc]
    _ = _ := by
      rw [← prod_add]
      apply prod_congr rfl
      intro i _
      ring

theorem event_tail {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (p : ι → ℝ) (X : Finset (Finset ι)) (L : ℕ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (hX : X ⊆ S.powerset) (hL : ∀ U ∈ X, L ≤ U.card) :
    (2 : ℝ) ^ L * (∑ U ∈ X, mass S U p) ≤ Real.exp (∑ i ∈ S, p i) := by
  have hmass (U : Finset ι) : 0 ≤ mass S U p :=
    mul_nonneg (prod_nonneg fun i _ ↦ hp₀ i)
      (prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp₁ i))
  rw [mul_sum]
  calc
    _ ≤ ∑ U ∈ X, (2 : ℝ) ^ U.card * mass S U p := by
      apply sum_le_sum
      intro U hU
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hL U hU)) (hmass U)
    _ ≤ ∑ U ∈ S.powerset, (2 : ℝ) ^ U.card * mass S U p :=
      sum_le_sum_of_subset_of_nonneg hX fun U _ _ ↦
        mul_nonneg (by positivity) (hmass U)
    _ ≤ _ := by
      rw [cardinal_mgf]
      exact Real.prod_one_add_le_exp_sum S hp₀

theorem wrap_forces_card {ι : Type*} (U : Finset ι) (pivot : ℤ)
    (v : ι → ℤ) (b q : ℕ) (hpivot : |pivot| ≤ (b : ℤ))
    (hv : ∀ i ∈ U, |v i| ≤ (b : ℤ))
    (hdvd : (q : ℤ) ∣ pivot + ∑ i ∈ U, v i)
    (hne : pivot + ∑ i ∈ U, v i ≠ 0) :
    q ≤ (U.card + 1) * b := by
  have h_lower := Int.natAbs_le_of_dvd_ne_zero hdvd hne
  have h_upper :
      |pivot + ∑ i ∈ U, v i| ≤ ((U.card + 1) * b : ℕ) := by
    calc
      _ ≤ |pivot| + |∑ i ∈ U, v i| := abs_add_le _ _
      _ ≤ ↑b + ∑ i ∈ U, |v i| :=
        add_le_add hpivot (abs_sum_le_sum_abs _ _)
      _ ≤ ↑b + ∑ _i ∈ U, (b : ℤ) := add_le_add_right (sum_le_sum hv) _
      _ = _ := by
        simp
        ring
  have h_cast : (q : ℤ) ≤ |pivot + ∑ i ∈ U, v i| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h_lower
  exact_mod_cast h_cast.trans h_upper

theorem aliased_event_tail {ι J : Type*} [DecidableEq ι] [Fintype J]
    (S : Finset ι) (p : ι → ℝ) (X : Finset (Finset ι)) (L : ℕ)
    (pivot : J → ℤ) (v : ι → J → ℤ) (b q : J → ℕ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (hX : X ⊆ S.powerset)
    (hpivot : ∀ j, |pivot j| ≤ (b j : ℤ))
    (hv : ∀ i ∈ S, ∀ j, |v i j| ≤ (b j : ℤ))
    (hsize : ∀ j, (L + 1) * b j ≤ q j ∧ 0 < b j)
    (hnonzero : ∀ U ∈ X, ∃ j, pivot j + ∑ i ∈ U, v i j ≠ 0)
    (hmod : ∀ U ∈ X, ∀ j, (q j : ℤ) ∣ pivot j + ∑ i ∈ U, v i j) :
    (2 : ℝ) ^ L * (∑ U ∈ X, mass S U p) ≤ Real.exp (∑ i ∈ S, p i) := by
  apply event_tail S p X L hp₀ hp₁ hX
  intro U hU
  obtain ⟨j, hj⟩ := hnonzero U hU
  have hsub := mem_powerset.mp (hX hU)
  have hbound := wrap_forces_card U (pivot j) (fun i ↦ v i j) (b j) (q j)
    (hpivot j) (fun i hi ↦ hv i (hsub hi) j) (hmod U hU j) hj
  have h := Nat.le_of_mul_le_mul_right ((hsize j).1.trans hbound) (hsize j).2
  exact Nat.le_of_succ_le_succ h


section FourierExpansion

variable {ι G Θ : Type*} [DecidableEq ι] [AddCommMonoid G] [DecidableEq G] [Fintype Θ]

/-- The possibly nonzero Fourier sum is precisely the scaling of the mass
of all subsets that cancel modulo the chosen moduli. -/
theorem orthogonality_mass (S : Finset ι) (p : ι → ℝ) (v : ι → G) (w : G)
    (χ : Θ → AddChar G ℂ)
    (horth : ∀ a, (∑ t, χ t a) = if a = 0 then (Fintype.card Θ : ℂ) else 0) :
    (∑ t, χ t w * ∏ i ∈ S, (1 - (p i : ℂ) + (p i : ℂ) * χ t (v i))) =
      (Fintype.card Θ : ℂ) *
        (∑ U ∈ S.powerset.filter (fun U ↦ w + ∑ i ∈ U, v i = 0),
          (mass S U p : ℂ)) := by
  have hχ (t : Θ) (U : Finset ι) : χ t (∑ i ∈ U, v i) = ∏ i ∈ U, χ t (v i) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
  calc
    _ = ∑ t, ∑ U ∈ S.powerset, (mass S U p : ℂ) * χ t (w + ∑ i ∈ U, v i) := by
      apply sum_congr rfl
      intro t _
      have hprod :
          ∏ i ∈ S, (1 - (p i : ℂ) + (p i : ℂ) * χ t (v i)) =
            ∏ i ∈ S, ((p i : ℂ) * χ t (v i) + (1 - (p i : ℂ))) := by
        apply prod_congr rfl
        intro i _
        ring
      rw [hprod, prod_add, mul_sum]
      apply sum_congr rfl
      intro U _
      rw [AddChar.map_add_eq_mul, hχ, prod_mul_distrib]
      push_cast [mass]
      ring
    _ = _ := by
      rw [sum_comm, mul_sum, sum_filter]
      simp_rw [← mul_sum, horth]
      apply sum_congr rfl
      intro U _
      split_ifs <;> ring

end FourierExpansion

section ProductCharacters

variable {J : Type*} [Fintype J] [DecidableEq J] (q : J → ℕ)
variable [∀ j, NeZero (q j)]

noncomputable def productChar (t : ∀ j, ZMod (q j)) :
    AddChar (∀ j, ZMod (q j)) ℂ where
  toFun a := ∏ j, ZMod.stdAddChar (t j * a j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, prod_mul_distrib]

theorem product_orthogonality (a : ∀ j, ZMod (q j)) :
    (∑ t : ∀ j, ZMod (q j), productChar q t a) =
      if a = 0 then (Fintype.card (∀ j, ZMod (q j)) : ℂ) else 0 := by
  classical
  split_ifs with ha
  · simp [ha]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    let d : ∀ i, ZMod (q i) := Pi.single j 1
    have hd : productChar q d a ≠ 1 := by
      have he : productChar q d a = ZMod.stdAddChar (a j) := by
        unfold productChar
        change (∏ i, ZMod.stdAddChar (d i * a i)) = _
        rw [prod_eq_single j]
        · simp [d]
        · intro i _ hi
          simp [d, Pi.single_eq_of_ne hi]
        · simp
      rw [he, ← (ZMod.stdAddChar (N := q j)).map_zero_eq_one]
      exact fun h ↦ hj (ZMod.injective_stdAddChar h)
    have hmul (d t : ∀ j, ZMod (q j)) :
        productChar q (d + t) a = productChar q d a * productChar q t a := by
      change (∏ j, ZMod.stdAddChar ((d j + t j) * a j)) = _
      simp only [add_mul, AddChar.map_add_eq_mul, prod_mul_distrib]
      rfl
    have hsum :
        productChar q d a * (∑ t, productChar q t a) = ∑ t, productChar q t a := by
      rw [mul_sum]
      simp_rw [← hmul]
      exact Equiv.sum_comp (Equiv.addLeft d) (fun t ↦ productChar q t a)
    by_contra hn
    exact hd ((mul_eq_right₀ hn).mp hsum)


/-- Orthogonality on a product of smaller moduli gives a controlled error
when the pivot cannot be cancelled over the integers. -/
theorem modular_error {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (p : ι → ℝ) (L : ℕ)
    (pivot : J → ℤ) (v : ι → J → ℤ) (b : J → ℕ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (hpivot : ∀ j, |pivot j| ≤ (b j : ℤ))
    (hv : ∀ i ∈ S, ∀ j, |v i j| ≤ (b j : ℤ))
    (hsize : ∀ j, (L + 1) * b j ≤ q j ∧ 0 < b j)
    (hnonzero : ∀ U ⊆ S, ∃ j, pivot j + ∑ i ∈ U, v i j ≠ 0) :
    let w : ∀ j, ZMod (q j) := fun j ↦ pivot j
    let u : ι → ∀ j, ZMod (q j) := fun i j ↦ v i j
    (2 : ℝ) ^ L *
      ‖∑ t, productChar q t w *
        ∏ i ∈ S, (1 - (p i : ℂ) + (p i : ℂ) * productChar q t (u i))‖ ≤
      (Fintype.card (∀ j, ZMod (q j)) : ℝ) * Real.exp (∑ i ∈ S, p i) := by
  classical
  let w : ∀ j, ZMod (q j) := fun j ↦ pivot j
  let u : ι → ∀ j, ZMod (q j) := fun i j ↦ v i j
  let X := S.powerset.filter (fun U ↦ w + ∑ i ∈ U, u i = 0)
  change (2 : ℝ) ^ L * ‖∑ t, productChar q t w *
      ∏ i ∈ S, (1 - (p i : ℂ) + (p i : ℂ) * productChar q t (u i))‖ ≤ _
  rw [orthogonality_mass S p u w (productChar q) (product_orthogonality q)]
  change (2 : ℝ) ^ L * ‖(Fintype.card (∀ j, ZMod (q j)) : ℂ) *
    ∑ U ∈ X, (mass S U p : ℂ)‖ ≤ _
  have hsub : X ⊆ S.powerset := filter_subset _ _
  have hdvd : ∀ U ∈ X, ∀ j, (q j : ℤ) ∣ pivot j + ∑ i ∈ U, v i j := by
    intro U hU j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have h := congrFun (mem_filter.mp hU).2 j
    simpa [u, w, sum_apply] using h
  have htail := aliased_event_tail S p X L pivot v b q hp₀ hp₁ hsub hpivot hv hsize
    (fun U hU ↦ hnonzero U (mem_powerset.mp (hsub hU))) hdvd
  have hmass : 0 ≤ ∑ U ∈ X, mass S U p :=
    sum_nonneg fun U _ ↦ mul_nonneg (prod_nonneg fun i _ ↦ hp₀ i)
      (prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp₁ i))
  rw [norm_mul, ← Complex.ofReal_sum, Complex.norm_of_nonneg hmass, Complex.norm_natCast,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left htail (by positivity)

end ProductCharacters


section Contraction

variable {Θ : Type*} [Fintype Θ]

/-- The phase comparison used in the Fourier suffix proof, with a
nonzero upper bound on the real part of the orthogonality sum. -/
theorem approximate_correlation (F z : Θ → ℂ) (ε : ℝ)
    (hz : ∀ t, ‖z t‖ = 1)
    (hF : ∀ t, ‖F t - (‖F t‖ : ℂ)‖ ≤ (1/4 : ℝ) * ‖F t‖)
    (herr : ‖∑ t, z t * F t‖ ≤ ε) :
    ∑ t, (z t).re * ‖F t‖ ≤ (1/4 : ℝ) * (∑ t, ‖F t‖) + ε := by
  have hsum : ∑ t, ((z t).re * ‖F t‖ - (z t * F t).re) ≤
        ∑ t, 1/4 * ‖F t‖ := by
    apply sum_le_sum
    intro t _
    have h := Complex.re_le_norm (z t * ((‖F t‖ : ℂ) - F t))
    rw [norm_mul, hz t, one_mul, norm_sub_rev, mul_sub, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
    exact h.trans (hF t)
  rw [sum_sub_distrib, ← Complex.re_sum, ← mul_sum] at hsum
  linarith only [hsum, (Complex.re_le_norm _).trans herr]

/-- The suffix phase estimate permits a positive discrete Fourier error
of size 1/16 while keeping the same contraction used in the exact proof. -/
theorem approximate_contraction (F z : Θ → ℂ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hz : ∀ t, ‖z t‖ = 1)
    (hF : ∀ t, ‖F t - (‖F t‖ : ℂ)‖ ≤ (1/4 : ℝ) * ‖F t‖)
    (hM : 1 ≤ ∑ t, ‖F t‖) (herr : ‖∑ t, z t * F t‖ ≤ 1/16) :
    ∑ t, ‖(1 - (p : ℂ) + (p : ℂ) * z t) * F t‖ ≤
      (1 - p/4) * ∑ t, ‖F t‖ := by
  have hcorr := approximate_correlation F z (1/16) hz hF herr
  have hcos : ∑ t, (z t).re * ‖F t‖ ≤ (1/3 : ℝ) * ∑ t, ‖F t‖ := by
    linarith only [hcorr, hM]
  have hstep (t : Θ) :
      ‖1 - (p : ℂ) + (p : ℂ) * z t‖ ≤ 1 - p * (1-p) * (1-(z t).re) := by
    have hu : (z t).re * (z t).re + (z t).im * (z t).im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hz t, one_pow]
    let w := 1 - (p : ℂ) + (p : ℂ) * z t
    have hw : ‖w‖ ^ 2 = 1 - 2 * p * (1-p) * (1-(z t).re) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [w, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.one_im,
        Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
      linear_combination p ^ 2 * hu
    change ‖w‖ ≤ _
    nlinarith only [hw, sq_nonneg (1 - ‖w‖)]
  calc
    _ ≤ ∑ t, (‖F t‖ - p*(1-p) * (‖F t‖ - (z t).re * ‖F t‖)) := by
      apply sum_le_sum
      intro t _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hstep t) (norm_nonneg _)).trans_eq (by ring)
    _ = (∑ t, ‖F t‖) - p*(1-p) * ((∑ t, ‖F t‖) - ∑ t, (z t).re * ‖F t‖) := by
      rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib]
    _ ≤ _ := by
      have hpos : 0 ≤ ∑ t, ‖F t‖ := sum_nonneg (fun _ _ ↦ norm_nonneg _)
      have hc := mul_le_mul_of_nonneg_left hcos (mul_nonneg hp (by linarith : 0 ≤ 1 - p))
      have hl := mul_nonneg (mul_nonneg hp (by linarith : 0 ≤ 1/2 - p)) hpos
      linarith only [hc, hl, mul_nonneg hp hpos]

end Contraction


section HashSelection

variable {X Y H : Type*} [DecidableEq X] [DecidableEq Y] [Fintype H] [Nonempty H]

/-- A collision bound for each pair of distinct addresses suffices for
one hash whose dictionary has small total false-hit weight. -/
theorem exists_hash_false_hit_bound (A K : Finset X) (weight : X → ℝ)
    (hash : H → X → Y) (η : ℝ) (hnonneg : ∀ x, 0 ≤ weight x)
    (hpair : ∀ x y, x ≠ y →
      (∑ h, if hash h x = hash h y then (1 : ℝ) else 0) ≤ η * Fintype.card H) :
    ∃ h : H, (∑ x ∈ A \ K,
      weight x * (if hash h x ∈ K.image (hash h) then (1 : ℝ) else 0)) ≤
        (∑ x ∈ A \ K, weight x) * K.card * η := by
  let cost (h : H) := ∑ x ∈ A \ K,
    weight x * (if hash h x ∈ K.image (hash h) then (1 : ℝ) else 0)
  let b := (∑ x ∈ A \ K, weight x) * K.card * η
  have hhit (x : X) (h : H) :
      (if hash h x ∈ K.image (hash h) then (1 : ℝ) else 0) ≤
        ∑ y ∈ K, (if hash h x = hash h y then (1 : ℝ) else 0) := by
    split_ifs with hh
    · obtain ⟨y, hy, he⟩ := mem_image.mp hh
      simpa [he] using
        (single_le_sum (f := fun y ↦ if hash h x = hash h y then (1 : ℝ) else 0)
          (s := K) (fun j _ ↦ by split_ifs <;> norm_num) hy)
    · exact sum_nonneg (fun j _ ↦ by split_ifs <;> norm_num)
  have hx (x : X) (hx : x ∈ A \ K) :
      (∑ h, if hash h x ∈ K.image (hash h) then (1 : ℝ) else 0) ≤
        K.card * (η * Fintype.card H) := by
    calc
      _ ≤ ∑ h : H, ∑ y ∈ K, (if hash h x = hash h y then (1 : ℝ) else 0) :=
        sum_le_sum (fun h _ ↦ hhit x h)
      _ = ∑ y ∈ K, ∑ h : H, (if hash h x = hash h y then (1 : ℝ) else 0) := sum_comm
      _ ≤ ∑ _y ∈ K, η * Fintype.card H :=
        sum_le_sum fun y hy ↦ hpair x y (fun he ↦ (mem_sdiff.mp hx).2 (he ▸ hy))
      _ = _ := by simp
  have htotal : ∑ h, cost h ≤ Fintype.card H * b := by
    unfold cost
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc
      _ ≤ ∑ x ∈ A \ K, weight x * (K.card * (η * Fintype.card H)) :=
        sum_le_sum fun x hx' ↦ mul_le_mul_of_nonneg_left (hx x hx') (hnonneg x)
      _ = _ := by rw [← sum_mul]; dsimp [b]; ring
  by_contra! hc
  have hlt : ∑ _h : H, b < ∑ h, cost h :=
    sum_lt_sum_of_nonempty (univ_nonempty) (fun h _ ↦ hc h)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge htotal) hlt

end HashSelection

end ShortMomentModulus
