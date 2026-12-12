import Mathlib

open scoped BigOperators

namespace AffineMomentRepair

abbrev F := ZMod 2

def signZ (a : F) : ℤ := if a = 0 then 1 else -1
def sign (a : F) : ℝ := signZ a
def bit (a : F) : ℝ := if a = 0 then 0 else 1

lemma casesF (a : F) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma sign_add (a b : F) : sign (a + b) = sign a * sign b := by
  have h : signZ (a+b) = signZ a * signZ b := by
    fin_cases a <;> fin_cases b <;> decide
  simpa [sign] using congrArg (Int.cast : ℤ → ℝ) h

lemma bit_eq (a : F) : bit a = (-sign a) / 2 + 1 / 2 := by
  rcases casesF a with rfl | rfl <;> norm_num [bit, sign, signZ]

lemma sign_sum {ι : Type*} (S : Finset ι) (f : ι → F) :
    sign (∑ i ∈ S, f i) = ∏ i ∈ S, sign (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sign, signZ]
  | insert i S hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, sign_add, ih]

lemma cancel_character {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (χ : V →ₗ[F] F) (hχ : χ ≠ 0) :
    (∑ v : V, sign (χ v)) = 0 := by
  classical
  have he : ∃ w, χ w = 1 := by
    by_contra! hw
    apply hχ
    ext w
    rcases casesF (χ w) with hh | hh
    · exact hh
    · exact absurd hh (hw w)
  obtain ⟨w, hw⟩ := he
  have heq : (∑ v : V, sign (χ v)) = -(∑ v : V, sign (χ v)) := by
    calc
      _ = ∑ v : V, sign (χ (v + w)) :=
        (Equiv.sum_comp (Equiv.addRight w) (fun v => sign (χ v))).symm
      _ = _ := by
        have hsign : sign (1 : F) = -1 := by norm_num [sign, signZ]
        simp only [map_add, sign_add, hw, hsign, mul_neg_one, Finset.sum_neg_distrib]
  linarith

/-- A signed affine stencil cancels one exact AND moment when its sign
frequency differs from the XOR of every subset of that moment's rows. -/
theorem affine_moment_zero {ι V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (S : Finset ι) (rows : ι → V →ₗ[F] F) (base : ι → F)
    (phase : V →ₗ[F] F) (a : F)
    (hsep : ∀ T ⊆ S, phase + ∑ i ∈ T, rows i ≠ 0) :
    (∑ v : V, sign (a + phase v) * ∏ i ∈ S, bit (base i + rows i v)) = 0 := by
  classical
  let rest : ι → ℝ := fun _ => 1/2
  let char (v : V) (i : ι) := (-sign (base i + rows i v)) / 2
  have hprod (v : V) :
      (∏ i ∈ S, bit (base i + rows i v)) =
        ∑ T ∈ S.powerset, (∏ i ∈ T, char v i) * ∏ i ∈ S \ T, rest i := by
    simp_rw [bit_eq]
    exact Finset.prod_add (char v) rest S
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro T hT
  have hconst (v : V) :
      sign (a + phase v) * (∏ i ∈ T, char v i) * (∏ i ∈ S \ T, rest i) =
        (((-1 / 2 : ℝ) ^ T.card * (∏ i ∈ S \ T, rest i)) *
          sign (a + ∑ i ∈ T, base i)) * sign ((phase + ∑ i ∈ T, rows i) v) := by
    have hc (i : ι) : char v i = (-1 / 2) * sign (base i + rows i v) := by
      dsimp [char]
      ring
    simp_rw [hc, Finset.prod_mul_distrib, Finset.prod_const, ← sign_sum]
    have hs : sign (a + phase v) * sign (∑ i ∈ T, (base i + rows i v)) =
        sign (a + ∑ i ∈ T, base i) * sign ((phase + ∑ i ∈ T, rows i) v) := by
      rw [← sign_add, ← sign_add]
      congr 1
      simp only [LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_add_distrib]
      abel
    linear_combination (((-1 / 2 : ℝ) ^ T.card) * (∏ i ∈ S \ T, rest i)) * hs
  calc
    _ = ∑ v : V, sign (a + phase v) * (∏ i ∈ T, char v i) *
        (∏ i ∈ S \ T, rest i) := by simp only [mul_assoc]
    _ = _ := by
      simp_rw [hconst, ← Finset.mul_sum,
        cancel_character _ (hsep T (Finset.mem_powerset.mp hT)), mul_zero]

/-- Removing the apex from a zero signed moment shows the sign represented
by the stencil. -/
theorem moment_off_apex {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hzero : ∑ v : V, w v = 0) :
    (∑ v ∈ Finset.univ.erase 0, w v) = - w 0 := by
  classical
  have h := Finset.sum_erase_add Finset.univ w (Finset.mem_univ (0 : V))
  rw [hzero] at h
  linarith

theorem affine_moment_off_apex {ι V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (S : Finset ι) (rows : ι → V →ₗ[F] F) (base : ι → F)
    (phase : V →ₗ[F] F) (a : F) (hsep : ∀ T ⊆ S, phase + ∑ i ∈ T, rows i ≠ 0) :
    (∑ v ∈ Finset.univ.erase 0, sign (a + phase v) * ∏ i ∈ S, bit (base i + rows i v)) =
      -(sign a * ∏ i ∈ S, bit (base i)) := by
  simpa using moment_off_apex (fun v => sign (a + phase v) *
    ∏ i ∈ S, bit (base i + rows i v)) (affine_moment_zero S rows base phase a hsep)

def truth (b : Bool) : ℝ := if b then 1 else 0

/-- Changing each selected Boolean label exactly once yields the signed
moment sum determined by its initial label. -/
theorem flip_delta {X : Type*} [Fintype X] [DecidableEq X]
    (z : X → Bool) (D : Finset X) (m : X → ℝ) :
    (∑ x : X, truth (if x ∈ D then !(z x) else z x) * m x) -
        (∑ x : X, truth (z x) * m x) =
      ∑ x ∈ D, (1 - 2 * truth (z x)) * m x := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ x : X, if x ∈ D then (1 - 2 * truth (z x)) * m x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ D
      · cases z x <;> norm_num [truth, hx]
      · simp [hx]
    _ = _ := by simp

/-- A zero-sum signed stencil, when aligned with the initial Boolean labels,
implements the opposite of the apex's own flip through distinct other rows. -/
theorem aligned_stencil_flip {X V : Type*} [Fintype X] [DecidableEq X]
    [AddCommGroup V] [Fintype V] [DecidableEq V]
    (f : V → X) (hf : Function.Injective f) (z : X → Bool) (m : X → ℝ)
    (hzero : ∑ v : V, (1 - 2 * truth (z (f v))) * m (f v) = 0) :
    let D := (Finset.univ.erase (0 : V)).image f
    (∑ x : X, truth (if x ∈ D then !(z x) else z x) * m x) -
        (∑ x : X, truth (z x) * m x) = -((1 - 2 * truth (z (f 0))) * m (f 0)) := by
  dsimp only
  rw [flip_delta, Finset.sum_image (fun _ _ _ _ h => hf h)]
  exact moment_off_apex (fun v => (1 - 2 * truth (z (f v))) * m (f v)) hzero

end AffineMomentRepair
