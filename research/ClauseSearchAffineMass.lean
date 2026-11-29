import PEqualNP.Defs

namespace ClauseSearchAffineMass

open Finset

-- Adapted from the fiber mass proof and coordinate-basis bound in L-pcx-406.
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def unit (v : V) : V → ZMod 2 := fun u => if u = v then (1 : ZMod 2) else 0

def wt (x : V → ZMod 2) : ℕ := (univ.filter (fun v : V => x v ≠ 0)).card

noncomputable def len (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (s : Fin r → ZMod 2) : ℕ :=
  sInf {k : ℕ | ∃ x : V → ZMod 2, H x = s ∧ wt x = k}

lemma z2 (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a h; decide

lemma add_self' {W : Type} (x : W → ZMod 2) : x + x = 0 := by
  funext v
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x v = a
  revert a; decide

omit [DecidableEq V] in
lemma len_le (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) {x : V → ZMod 2} {s : Fin r → ZMod 2}
    (hx : H x = s) : len H s ≤ wt x :=
  Nat.sInf_le ⟨x, hx, rfl⟩

omit [DecidableEq V] in
lemma len_spec (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (hH : Function.Surjective H)
    (s : Fin r → ZMod 2) : ∃ x, H x = s ∧ wt x = len H s := by
  obtain ⟨x, hx⟩ := hH s
  exact Nat.sInf_mem (s := {k : ℕ | ∃ x : V → ZMod 2, H x = s ∧ wt x = k}) ⟨_, x, hx, rfl⟩

lemma eq_sum_unit (w : V → ZMod 2) : w = ∑ v ∈ univ.filter (fun v : V => w v ≠ 0), unit v := by
  funext u
  simp only [Finset.sum_apply, unit, Finset.sum_ite_eq, mem_filter, mem_univ, true_and]
  by_cases h : w u = 0
  · simp [h]
  · simp [z2 _ h]

omit [Fintype V] in
lemma chain (R : ℝ) (hR : 0 ≤ R) (μ : (V → ZMod 2) → ℝ) (_hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∀ x v, μ x ≤ R * μ (x + unit v)) (S : Finset V) :
    ∀ z, μ z ≤ R ^ S.card * μ (z + ∑ v ∈ S, unit v) := by
  induction S using Finset.induction_on with
  | empty => intro z; simp
  | insert a S ha ih =>
    intro z
    rw [Finset.sum_insert ha, card_insert_of_notMem ha]
    calc μ z ≤ R ^ S.card * μ (z + ∑ v ∈ S, unit v) := ih z
      _ ≤ R ^ S.card * (R * μ (z + ∑ v ∈ S, unit v + unit a)) :=
          mul_le_mul_of_nonneg_left (hμ _ _) (pow_nonneg hR _)
      _ = R ^ (S.card + 1) * μ (z + (unit a + ∑ v ∈ S, unit v)) := by
          rw [pow_succ, mul_assoc, add_comm (unit a), ← add_assoc]

lemma chain' (R : ℝ) (hR : 0 ≤ R) (μ : (V → ZMod 2) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∀ x v, μ x ≤ R * μ (x + unit v)) (w z : V → ZMod 2) :
    μ z ≤ R ^ wt w * μ (z + w) := by
  have := chain R hR μ hμ0 hμ (univ.filter (fun v : V => w v ≠ 0)) z
  rwa [← eq_sum_unit w] at this

lemma translate {M : Type} [AddCommMonoid M] (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (y s xs : _) (hxs : H xs = s) (f : (V → ZMod 2) → M) :
    ∑ x ∈ univ.filter (fun x => H x = y), f (x + xs) = ∑ x ∈ univ.filter (fun x => H x + y = s), f x := by
  apply Finset.sum_nbij' (fun x => x + xs) (fun x => x + xs)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [map_add, hx, hxs, add_right_comm, add_self', zero_add]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have : H x = s + y := by rw [← hx, add_assoc, add_self', add_zero]
    rw [map_add, this, hxs, add_right_comm, add_self', zero_add]
  · intro x _; simp only [add_assoc, add_self', add_zero]
  · intro x _; simp only [add_assoc, add_self', add_zero]
  · intro x _; rfl

lemma part3 (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (hH : Function.Surjective H)
    (R : ℕ) (y : Fin r → ZMod 2) (μ : (V → ZMod 2) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∀ x v, μ x ≤ (R : ℝ) * μ (x + unit v)) :
    (∑ x, μ x) ≤ ((∑ s : Fin r → ZMod 2, R ^ (len H s) : ℕ) : ℝ) *
      ∑ x ∈ univ.filter (fun x => H x = y), μ x := by
  rw [← Finset.sum_fiberwise univ (fun x => H x + y) μ]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  obtain ⟨xs, hxs, hw⟩ := len_spec H hH s
  rw [← translate H y s xs hxs μ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have := chain' (R : ℝ) (Nat.cast_nonneg R) μ hμ0 hμ xs (x + xs)
  rwa [add_assoc, add_self', add_zero, hw] at this

lemma sum_pow_wt (κ : Type) [Fintype κ] [DecidableEq κ] (R : ℕ) :
    ∑ T : κ → ZMod 2, R ^ (univ.filter (fun k => T k ≠ 0)).card = (R + 1) ^ Fintype.card κ := by
  have h1 : ∀ T : κ → ZMod 2, R ^ (univ.filter (fun k => T k ≠ 0)).card =
      ∏ k, (if T k ≠ 0 then R else 1) := by
    intro T
    rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
  simp_rw [h1]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : κ => (univ : Finset (ZMod 2))) (fun _ t => if t ≠ 0 then R else 1)]
  have h2 : ∑ t : ZMod 2, (if t ≠ 0 then R else 1) = R + 1 := by
    show ∑ t : Fin 2, (if t ≠ 0 then R else 1) = R + 1
    rw [Fin.sum_univ_two]; simp [add_comm]
  simp only [h2, prod_const, card_univ]

lemma x_sum_unit (x : V → ZMod 2) : x = ∑ v, x v • unit v := by
  funext u
  simp [Finset.sum_apply, unit]

lemma span_top (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (hH : Function.Surjective H) :
    Submodule.span (ZMod 2) (Set.range (fun v => H (unit v))) = ⊤ := by
  rw [eq_top_iff]
  intro s _
  obtain ⟨x, rfl⟩ := hH s
  rw [x_sum_unit x, map_sum]
  exact Submodule.sum_mem _ fun v _ => by
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

lemma basis_setup (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (hH : Function.Surjective H) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (a : κ → V) (b : Module.Basis κ (ZMod 2) (Fin r → ZMod 2)),
      Function.Injective a ∧ (∀ k, b k = H (unit (a k))) ∧ Fintype.card κ = r := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (ZMod 2) (fun v => H (unit v))
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (Set.range ((fun v => H (unit v)) ∘ a)) := by
    rw [hsp, span_top H hH]
  let b := Module.Basis.mk hli htop
  refine ⟨κ, inferInstance, inferInstance, a, b, ha, fun k => by simp [b], ?_⟩
  have := Module.finrank_eq_card_basis b
  simpa using this.symm

lemma len_basis_le (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (a : κ → V) (b : Module.Basis κ (ZMod 2) (Fin r → ZMod 2)) (_ha : Function.Injective a)
    (hb : ∀ k, b k = H (unit (a k))) (T : κ → ZMod 2) :
    len H (b.equivFun.symm T) ≤ (univ.filter (fun k => T k ≠ 0)).card := by
  let x : V → ZMod 2 := ∑ k, T k • unit (a k)
  have hx : H x = b.equivFun.symm T := by
    simp [x, map_sum, map_smul, Module.Basis.equivFun_symm_apply, hb]
  refine (len_le H hx).trans ?_
  unfold wt
  calc (univ.filter (fun v => x v ≠ 0)).card ≤ ((univ.filter (fun k => T k ≠ 0)).image a).card := by
        apply card_le_card
        intro v hv
        rw [mem_filter] at hv
        have hv2 := hv.2
        simp only [x, Finset.sum_apply, Pi.smul_apply, unit, smul_eq_mul, mul_ite, mul_one, mul_zero] at hv2
        obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv2
        rw [mem_image]
        refine ⟨k, ?_, ?_⟩
        · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
          intro h0; apply hk; simp [h0]
        · by_contra hne; apply hk; simp [Ne.symm hne]
    _ ≤ _ := card_image_le

private theorem weightBound (H : (V → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (surj : Function.Surjective H) (R : ℕ) (ratio : 1 ≤ R) :
    (∑ s : Fin r → ZMod 2, R ^ len H s) ≤ (R+1)^r := by
  classical
  obtain ⟨κ, _, _, a, b, injective, basis, card⟩ := basis_setup H surj
  have left : (∑ s : Fin r → ZMod 2, R ^ len H s) = ∑ t : κ → ZMod 2, R ^ len H (b.equivFun.symm t) :=
    (Equiv.sum_comp b.equivFun.symm.toEquiv (fun s => R ^ len H s)).symm
  have right : (R+1)^r = ∑ t : κ → ZMod 2, R^(univ.filter (fun k => t k ≠ 0)).card := by
    rw [sum_pow_wt, card]
  rw [left, right]
  exact Finset.sum_le_sum fun t _ => Nat.pow_le_pow_right ratio (len_basis_le H a b injective basis t)

noncomputable def coset (U : Submodule (ZMod 2) (V → ZMod 2)) (origin : V → ZMod 2) :
    Finset (V → ZMod 2) := by
  classical
  exact univ.filter (fun x => x-origin ∈ U)

/-- A translated submodule of codimension r has at least (R+1)^(-r)
of the mass of any smooth source on the Boolean cube. -/
theorem cosetMass (U : Submodule (ZMod 2) (V → ZMod 2)) (origin : V → ZMod 2)
    (R : ℕ) (ratio : 1 ≤ R) (μ : (V → ZMod 2) → ℝ) (nonnegative : ∀ x, 0 ≤ μ x)
    (smooth : ∀ x v, μ x ≤ (R : ℝ) * μ (x + unit v)) :
    (∑ x, μ x) ≤ ((R : ℝ)+1)^Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) *
      ∑ x ∈ coset U origin, μ x := by
  classical
  let B := Module.finBasis (ZMod 2) ((V → ZMod 2) ⧸ U)
  let H := B.equivFun.toLinearMap.comp U.mkQ
  have surj : Function.Surjective H := B.equivFun.surjective.comp U.mkQ_surjective
  have eqFiber : univ.filter (fun x => H x = H origin) = coset U origin := by
    ext x
    simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]
    have quotient : U.mkQ x = U.mkQ origin ↔ x-origin ∈ U := by
      rw [← sub_eq_zero, ← map_sub]
      exact Submodule.Quotient.mk_eq_zero U
    exact B.equivFun.injective.eq_iff.trans quotient
  have capped := weightBound H surj R ratio
  have factor : ((∑ s, R^len H s : ℕ) : ℝ) ≤ ((R : ℝ)+1)^Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) := by
    exact_mod_cast capped
  have mass := part3 H surj R (H origin) μ nonnegative smooth
  rw [eqFiber] at mass
  exact mass.trans (mul_le_mul_of_nonneg_right factor (Finset.sum_nonneg (fun x _ => nonnegative x)))

def asBools (z : V → ZMod 2) : V → Bool := fun v => decide (z v = 1)

def asField (x : V → Bool) : V → ZMod 2 := fun v => (x v).toNat

def boolEquiv : (V → ZMod 2) ≃ (V → Bool) where
  toFun := asBools
  invFun := asField
  left_inv z := funext fun v => by
    change ((decide (z v=1)).toNat : ZMod 2) = z v
    generalize z v = a
    revert a
    decide
  right_inv x := funext fun v => by
    change decide (((x v).toNat : ZMod 2) = 1) = x v
    generalize x v = b
    revert b
    decide

omit [Fintype V] in
private theorem translateFlip (z : V → ZMod 2) (v : V) :
    asBools (z + unit v) = Function.update (asBools z) v (!(asBools z v)) := by
  funext w
  by_cases eq : w = v
  · subst w
    simp only [asBools, unit, Pi.add_apply, ite_true, Function.update_self]
    generalize z v = a
    revert a
    decide
  · simp [asBools, unit, eq, Function.update_of_ne]

/-- If an entire affine coset is bad, its codimension bounds the accuracy
exponent on every source with the stipulated neighboring mass ratios. -/
theorem accuracyLeCodimension (U : Submodule (ZMod 2) (V → ZMod 2)) (origin : V → ZMod 2)
    (R h : ℕ) (ratio : 1 ≤ R) (μ : (V → Bool) → ℝ) (nonnegative : ∀ x, 0 ≤ μ x)
    (positive : 0 < ∑ x, μ x) (smooth : ∀ x v, μ x ≤ (R : ℝ) * μ (Function.update x v (!(x v))))
    (bad : Finset (V → Bool)) (includes : ∀ x, x-origin ∈ U → asBools x ∈ bad)
    (accurate : (2 : ℝ)^h * (∑ x ∈ bad, μ x) ≤ ∑ x, μ x) :
    h ≤ Nat.clog 2 (R+1) * Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) := by
  classical
  let region := coset U origin
  let codim := Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U)
  have mass := cosetMass U origin R ratio (μ ∘ asBools) (fun x => nonnegative (asBools x)) (by
    intro x v
    simpa only [Function.comp_apply, translateFlip] using smooth (asBools x) v)
  change (∑ x, μ (boolEquiv x)) ≤ ((R : ℝ)+1)^codim * (∑ x ∈ region, μ (asBools x)) at mass
  rw [Equiv.sum_comp boolEquiv μ] at mass
  have subset : region.image asBools ⊆ bad := by
    rintro _ mem
    obtain ⟨x, here, rfl⟩ := Finset.mem_image.mp mem
    exact includes x (by simpa [region, coset] using here)
  have compares : (∑ x ∈ region, μ (asBools x)) ≤ ∑ x ∈ bad, μ x := by
    have more := Finset.sum_le_sum_of_subset_of_nonneg (f := μ) subset (fun x _ _ => nonnegative x)
    have injective : Function.Injective (asBools : (V → ZMod 2) → (V → Bool)) := boolEquiv.injective
    rwa [Finset.sum_image (fun _ _ _ _ eq => injective eq)] at more
  have bound : (∑ x, μ x) ≤ ((R : ℝ)+1)^codim * (∑ x ∈ bad, μ x) :=
    mass.trans (mul_le_mul_of_nonneg_left compares (by positivity))
  have massPositive : 0 < ∑ x ∈ bad, μ x := by
    by_contra! nonpos
    exact (not_le_of_gt positive) (bound.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) nonpos))
  have exp : (2 : ℝ)^h ≤ ((R : ℝ)+1)^codim :=
    le_of_mul_le_mul_right (accurate.trans bound) massPositive
  have factor : ((R : ℝ)+1) ≤ (2 : ℝ)^Nat.clog 2 (R+1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (R+1)
  have lifted : (2 : ℝ)^h ≤ (2 : ℝ)^(Nat.clog 2 (R+1) * codim) := by
    rw [pow_mul]
    exact exp.trans (pow_le_pow_left₀ (by positivity) factor _)
  exact (pow_le_pow_iff_right₀ (by norm_num : 1 < (2 : ℝ))).mp lifted

end ClauseSearchAffineMass

#print axioms ClauseSearchAffineMass.accuracyLeCodimension
