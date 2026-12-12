import Mathlib

open Finset

namespace GreedyBasisEntropy

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The law of independent inclusion with parameter t on B. -/
noncomputable def mass (B S : Finset X) (t : ℝ) :=
  (∏ _i ∈ S, t) * ∏ _i ∈ B \ S, (1 - t)

omit [Fintype X] in
theorem mass_sum (B : Finset X) (t : ℝ) :
    ∑ S ∈ B.powerset, mass B S t = 1 := by
  unfold mass
  rw [← prod_add]
  simp

/-- Reinsert one independent Bernoulli coordinate in every summand. -/
theorem leave_one_out_sum (g : X → Finset X → ℝ)
    (hg : ∀ i S, i ∈ S → g i S = 0) (t : ℝ) :
    (1-t) * (∑ i : X, ∑ S ∈ (univ.erase i).powerset,
      mass (univ.erase i) S t * g i S) =
    ∑ S ∈ univ.powerset, mass univ S t * ∑ i, g i S := by
  have hi (i : X) :
      (1-t) * (∑ S ∈ (univ.erase i).powerset,
        mass (univ.erase i) S t * g i S) =
      ∑ S ∈ univ.powerset, mass univ S t * g i S := by
    rw [mul_sum]
    have hsub : (univ.erase i).powerset ⊆ (univ : Finset X).powerset :=
      powerset_mono.mpr (erase_subset _ _)
    rw [← sum_subset hsub (f := fun S ↦ mass univ S t * g i S) (by
      intro S _ hS
      have hin : i ∈ S := by
        by_contra hout
        apply hS
        apply mem_powerset.mpr
        intro x hx
        exact mem_erase.mpr ⟨fun h ↦ hout (h ▸ hx), mem_univ _⟩
      simp [hg i S hin])]
    apply sum_congr rfl
    intro S hS
    have hn : i ∉ S := fun h ↦ (mem_erase.mp (mem_powerset.mp hS h)).1 rfl
    have he : univ \ S = insert i ((univ.erase i) \ S) := by
      ext x
      by_cases h : x = i <;> simp [h, hn]
    unfold mass
    rw [he, prod_insert (by simp)]
    ring
  rw [mul_sum]
  simp_rw [hi]
  rw [sum_comm]
  simp_rw [mul_sum]

/-- A(S) is the set of still eligible indices. In the basis application it is
the complement of the column closure of S. This proof only needs the condition
that an eligible index is absent from S. -/
theorem leave_one_out (A : Finset X → Finset X)
    (hunseen : ∀ S i, i ∈ A S → i ∉ S) (t : ℝ) (f : Finset X → ℝ) :
    (1-t) * (∑ i : X, ∑ S ∈ (univ.erase i).powerset,
      mass (univ.erase i) S t * (if i ∈ A S then f S else 0)) =
    ∑ S ∈ univ.powerset, mass univ S t * ((A S).card * f S) := by
  rw [leave_one_out_sum (fun i S ↦ if i ∈ A S then f S else 0) (by
    intro i S hi
    simp [show i ∉ A S from fun ha ↦ hunseen S i ha hi])]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter]
  simp

noncomputable def availability (A : Finset X → Finset X) (t : ℝ) : ℝ :=
  (∑ i : X, ∑ S ∈ (univ.erase i).powerset,
    mass (univ.erase i) S t * (if i ∈ A S then (1 : ℝ) else 0)) / Fintype.card X

/-- Finite integrand estimate for the entropy loss of a greedy ordered basis.
The zero-availability terms vanish before the logarithm is used. -/
theorem entropy_integrand [Nonempty X] (A : Finset X → Finset X)
    (hunseen : ∀ S i, i ∈ A S → i ∉ S) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t) * (∑ i : X, ∑ S ∈ (univ.erase i).powerset,
      mass (univ.erase i) S t * (if i ∈ A S then
        Real.log ((Fintype.card X : ℝ) / (A S).card) else 0)) ≤
    (Fintype.card X : ℝ) * Real.negMulLog ((1-t) * availability A t) := by
  let N : ℝ := Fintype.card X
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := X)
  let p (S : Finset X) : ℝ := (A S).card / N
  have hm (S : Finset X) (_ : S ∈ univ.powerset) : 0 ≤ mass univ S t :=
    mul_nonneg (prod_nonneg fun _ _ ↦ ht) (prod_nonneg fun _ _ ↦ sub_nonneg.mpr ht')
  have hp (S : Finset X) (_ : S ∈ univ.powerset) : p S ∈ Set.Ici (0 : ℝ) :=
    div_nonneg (by positivity) hN.le
  have he : (1-t) * availability A t = ∑ S ∈ univ.powerset, mass univ S t * p S := by
    unfold availability
    rw [← mul_div_assoc, leave_one_out A hunseen t (fun _ ↦ 1), sum_div]
    simp only [p, N, mul_one, mul_div_assoc]
  have hlog (S : Finset X) :
      (A S).card * Real.log (N / (A S).card) = N * Real.negMulLog (p S) := by
    have hi : N / (A S).card = (p S)⁻¹ := by
      rw [show p S = (A S).card / N from rfl, inv_div]
    rw [hi, Real.log_inv, Real.negMulLog_def]
    dsimp [p]
    field_simp
  have hJ := Real.concaveOn_negMulLog.le_map_sum hm (mass_sum univ t) hp
  simp only [smul_eq_mul] at hJ
  change (1-t) * (∑ i : X, ∑ S ∈ (univ.erase i).powerset,
      mass (univ.erase i) S t * (if i ∈ A S then Real.log (N / (A S).card) else 0)) ≤
    N * Real.negMulLog ((1-t) * availability A t)
  rw [he, leave_one_out A hunseen t (fun S ↦ Real.log (N / (A S).card))]
  simp_rw [hlog]
  apply le_trans _ (mul_le_mul_of_nonneg_left hJ hN.le)
  rw [mul_sum]
  apply le_of_eq
  exact sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)


/- An alternative derivation using ordered completion counts and differentiation. -/

noncomputable def expectation (B : Finset X) (f : Finset X → ℝ) (t : ℝ) : ℝ :=
  ∑ S ∈ B.powerset, mass B S t * f S

noncomputable def slope (B : Finset X) (f : Finset X → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ B, expectation (B.erase i) (fun S ↦ f (insert i S) - f S) t

omit [Fintype X] in
theorem expectation_insert (B : Finset X) (f : Finset X → ℝ) (t : ℝ)
    (a : X) (ha : a ∉ B) :
    expectation (insert a B) f t =
    (1-t) * expectation B f t + t * expectation B (fun S ↦ f (insert a S)) t := by
  unfold expectation
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro S hS
    have hs : a ∉ S := fun h ↦ ha (mem_powerset.mp hS h)
    unfold mass
    rw [insert_sdiff_of_notMem B hs, prod_insert (by simp [ha])]
    ring
  · apply sum_congr rfl
    intro S hS
    have hs : a ∉ S := fun h ↦ ha (mem_powerset.mp hS h)
    unfold mass
    rw [insert_sdiff_insert, sdiff_insert_of_notMem ha S, prod_insert hs]
    ring

omit [Fintype X] in
theorem slope_insert (B : Finset X) (f : Finset X → ℝ) (t : ℝ)
    (a : X) (ha : a ∉ B) :
    slope (insert a B) f t =
    (expectation B (fun S ↦ f (insert a S)) t - expectation B f t) +
    ((1-t) * slope B f t + t * slope B (fun S ↦ f (insert a S)) t) := by
  unfold slope
  rw [sum_insert ha, erase_insert ha]
  congr 1
  · simp only [expectation, mul_sub, sum_sub_distrib]
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hai : a ≠ i := fun h ↦ ha (h.symm ▸ hi)
    rw [erase_insert_of_ne hai, expectation_insert _ _ _ a (by simp [ha])]
    simp_rw [insert_comm i a]

omit [Fintype X] in
theorem expectation_hasDerivAt (B : Finset X) (f : Finset X → ℝ) (t : ℝ) :
    HasDerivAt (expectation B f) (slope B f t) t := by
  induction B using Finset.induction_on generalizing f with
  | empty =>
    rw [show expectation ∅ f = (fun _ ↦ f ∅) from by ext; simp [expectation, mass]]
    simpa [slope] using hasDerivAt_const t (f ∅)
  | @insert a B ha ih =>
    have hi := hasDerivAt_id' t
    have hm := ((hi.const_sub 1).fun_mul (ih f)).fun_add
      (hi.fun_mul (ih (fun S ↦ f (insert a S))))
    rw [show expectation (insert a B) f = _ from
      funext (fun z ↦ expectation_insert B f z a ha), slope_insert B f t a ha]
    convert hm using 1
    ring

omit [Fintype X] in
theorem expectation_zero (B : Finset X) (f : Finset X → ℝ) : expectation B f 0 = f ∅ := by
  induction B using Finset.induction_on with
  | empty => simp [expectation, mass]
  | @insert a B ha ih => rw [expectation_insert B f _ a ha]; simp [ih]

omit [Fintype X] in
theorem expectation_one (B : Finset X) (f : Finset X → ℝ) : expectation B f 1 = f B := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [expectation, mass]
  | @insert a B ha ih => rw [expectation_insert B f _ a ha]; simp [ih]

/-- W is the number of ordered completions divided by N to the number of
remaining steps. At full rank A is empty and every summand vanishes. -/
theorem completion_step [Nonempty X] (W : Finset X → ℝ) (S E : Finset X)
    (hpos : ∀ T, 0 < W T)
    (hrec : E.Nonempty → ∑ i ∈ E, W (insert i S) = Fintype.card X * W S)
    (hsame : ∀ i ∉ E, W (insert i S) = W S) :
    (∑ i : X, (Real.log (W (insert i S)) - Real.log (W S))) ≤
      E.card * Real.log ((Fintype.card X : ℝ) / E.card) := by
  rw [← sum_subset (subset_univ E) (f := fun i ↦ Real.log (W (insert i S)) - Real.log (W S))
      (fun i _ hi ↦ by simp [hsame i hi])]
  rcases E.eq_empty_or_nonempty with h | he
  · simp [h]
  let k : ℝ := E.card
  let N : ℝ := Fintype.card X
  have hk : 0 < k := by dsimp [k]; exact_mod_cast card_pos.mpr he
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := X)
  let μ := N * W S / k
  have hp : 0 < μ := div_pos (mul_pos hN (hpos S)) hk
  have hsum : ∑ i ∈ E, W (insert i S) / μ = k := by
    rw [← sum_div, hrec he]
    change N * W S / (N * W S / k) = k
    field_simp [hN.ne', (hpos S).ne', hk.ne']
  have hlog : Real.log μ - Real.log (W S) = Real.log (N/k) := by
    dsimp [μ]
    rw [Real.log_div (mul_pos hN (hpos S)).ne' hk.ne', Real.log_mul hN.ne' (hpos S).ne',
      Real.log_div hN.ne' hk.ne']
    ring
  refine le_trans (b := ∑ i ∈ E, (W (insert i S) / μ - 1 + Real.log (N/k))) ?_ ?_
  · apply sum_le_sum
    intro i _
    have hh := Real.log_le_sub_one_of_pos (div_pos (hpos (insert i S)) hp)
    rw [Real.log_div (hpos _).ne' hp.ne'] at hh
    linarith
  · rw [sum_add_distrib, sum_sub_distrib, hsum]
    simp [k, N]

theorem completion_slope [Nonempty X] (A : Finset X → Finset X) (W : Finset X → ℝ)
    (hunseen : ∀ S i, i ∈ A S → i ∉ S) (hpos : ∀ T, 0 < W T)
    (hrec : ∀ S, (A S).Nonempty → ∑ i ∈ A S, W (insert i S) = Fintype.card X * W S)
    (hsame : ∀ S i, i ∉ A S → W (insert i S) = W S)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    slope univ (fun S ↦ Real.log (W S)) t ≤
      Fintype.card X * (Real.negMulLog (availability A t) -
                          availability A t * Real.log (1-t)) := by
  have h := entropy_integrand A hunseen t ht.le ht'.le
  rw [leave_one_out A hunseen t (fun S ↦ Real.log ((Fintype.card X : ℝ) / (A S).card))] at h
  have hl : Real.negMulLog ((1-t) * availability A t) =
      (1-t) * (Real.negMulLog (availability A t) - availability A t * Real.log (1-t)) := by
    by_cases hz : availability A t = 0
    · simp [hz]
    · simp only [Real.negMulLog_def, Real.log_mul (sub_pos.mpr ht').ne' hz]
      ring
  rw [hl, mul_left_comm] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht')
  unfold slope expectation
  rw [leave_one_out_sum (fun i S ↦ Real.log (W (insert i S)) - Real.log (W S))
    (fun i S hi ↦ by simp [insert_eq_of_mem hi])]
  refine le_trans ?_ h
  apply sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_left (completion_step W S (A S) hpos (hrec S) (hsame S))
  exact mul_nonneg (prod_nonneg fun _ _ ↦ ht.le) (prod_nonneg fun _ _ ↦ (sub_pos.mpr ht').le)

/-- Integrated logarithmic deficit. The normalized ordered completion count
W(univ) equals one. The local averaging rule is required only before full rank. -/
theorem completion_integral [Nonempty X] (A : Finset X → Finset X) (W : Finset X → ℝ)
    (hunseen : ∀ S i, i ∈ A S → i ∉ S) (hpos : ∀ T, 0 < W T)
    (hrec : ∀ S, (A S).Nonempty → ∑ i ∈ A S, W (insert i S) = Fintype.card X * W S)
    (hsame : ∀ S i, i ∉ A S → W (insert i S) = W S)
    (hfull : W univ = 1) :
    -Real.log (W ∅) ≤ Fintype.card X *
      ∫ t in (0 : ℝ)..1, (Real.negMulLog (availability A t) -
                           availability A t * Real.log (1-t)) := by
  let f := fun S ↦ Real.log (W S)
  have hs : Continuous (slope univ f) := by
    unfold slope expectation mass
    fun_prop
  have hu : Continuous (availability A) := by
    unfold availability mass
    fun_prop
  have hlog : IntervalIntegrable (fun t ↦ Real.log (1-t)) MeasureTheory.volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  have hi := ((Real.continuous_negMulLog.comp hu).intervalIntegrable
      (μ := MeasureTheory.volume) 0 1).sub (hlog.continuousOn_mul hu.continuousOn)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ expectation_hasDerivAt univ f t) (hs.intervalIntegrable
      (μ := MeasureTheory.volume) 0 1)
  rw [expectation_one, expectation_zero] at he
  simp only [f, hfull, Real.log_one, zero_sub] at he
  rw [← he, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hs.intervalIntegrable 0 1)
    (hi.const_mul _) (fun t ht ↦ completion_slope A W hunseen hpos hrec hsame t ht.1 ht.2)

/-- Basis-count bound with the normalization made explicit. The hypotheses
supply remaining rank q and positive ordered completion counts B. -/
theorem ordered_completion_bound [Nonempty X]
    (A : Finset X → Finset X) (q : Finset X → ℕ) (B : Finset X → ℝ) (J : ℝ)
    (hunseen : ∀ S i, i ∈ A S → i ∉ S) (hpos : ∀ T, 0 < B T)
    (hrec : ∀ S, (A S).Nonempty → ∑ i ∈ A S, B (insert i S) = B S)
    (hdrop : ∀ S i, i ∈ A S → q S = q (insert i S) + 1)
    (hsame : ∀ S i, i ∉ A S → B (insert i S) = B S ∧ q (insert i S) = q S)
    (hfull : B univ = 1) (hzero : q univ = 0)
    (hcount : B ∅ = (q ∅).factorial * J) :
    (q ∅ : ℝ) * Real.log (Fintype.card X) - Real.log (q ∅).factorial -
      Fintype.card X * (∫ t in (0 : ℝ)..1,
        (Real.negMulLog (availability A t) - availability A t * Real.log (1-t))) ≤
    Real.log J := by
  let N : ℝ := Fintype.card X
  let W (S : Finset X) := B S / N ^ q S
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := X)
  have hW (S : Finset X) : 0 < W S := div_pos (hpos S) (pow_pos hN _)
  have hstep (S : Finset X) (hne : (A S).Nonempty) :
      ∑ i ∈ A S, W (insert i S) = Fintype.card X * W S := by
    calc
      _ = ∑ i ∈ A S, (N * B (insert i S)) / N ^ q S := by
        apply sum_congr rfl
        intro i hi
        dsimp only [W]
        rw [hdrop S i hi, pow_succ]
        field_simp
      _ = _ := by
        rw [← sum_div, ← mul_sum, hrec S hne, mul_div_assoc]
  have hstay (S : Finset X) (i : X) (hi : i ∉ A S) : W (insert i S) = W S := by
    simp only [W, (hsame S i hi).1, (hsame S i hi).2]
  have h := completion_integral A W hunseen hW hstep hstay (by simp [W, hfull, hzero])
  have hfact : 0 < ((q ∅).factorial : ℝ) := by positivity
  have hJ : J ≠ 0 := by
    intro hz
    have h0 := hpos ∅
    rw [hcount, hz, mul_zero] at h0
    exact lt_irrefl _ h0
  change -Real.log (B ∅ / N ^ q ∅) ≤ _ at h
  rw [Real.log_div (hpos ∅).ne' (pow_pos hN _).ne', hcount,
    Real.log_mul hfact.ne' hJ, Real.log_pow] at h
  dsimp only [N] at h
  linarith

end GreedyBasisEntropy
