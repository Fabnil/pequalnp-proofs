import Mathlib
import PEqualNP.Defs.BinaryCircuit

-- Checked moment matching lemmas by uwe-schwarz, Desk e08dc2995f69.
-- Source SHA-256 ff9e8592fd8888882449f6e80d55c9abee48c8809f0a358addb0639aa0e9c4bd.

namespace OG.S4b3c8fdf96a199c981509f3f07ea38ed_aux

namespace MomentMatch

def countM (k : ℕ) := Fintype.card { S : Finset (Fin k) // S.card ≤ Nat.clog 2 k }
def scaleM (k D : ℕ) := 100 * (D + 1) * (k + 1)
def roundsM (k D : ℕ) := 4 * (k+1) * (1000 * (scaleM k D)^2)^2
def costM (k D : ℕ) := 100 * (roundsM k D + 1)^2 * (D+1) * (k+2)^2

end MomentMatch

namespace MomentMatch

open Finset
variable {ι G : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup G]

theorem lexPivot (v : ι → G) (z : ι → Bool) :
    ∃ f : ι → Bool,
      (∑ j ∈ univ.filter (fun j => f j = true), v j) =
        (∑ j ∈ univ.filter (fun j => z j = true), v j) ∧
      ∀ i, f i = true → ∀ U ⊆ univ.filter (fun j => i < j),
        v i + ∑ j ∈ U, (if f j then v j else -v j) ≠ 0 := by
  classical
  let value (f : ι → Bool) := ∑ j ∈ univ.filter (fun j => f j = true), v j
  let C := univ.filter (fun f : ι → Bool => value f = value z)
  have hz : z ∈ C := mem_filter.mpr ⟨mem_univ _, rfl⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image C (fun g => toLex g) ⟨z, hz⟩
  have he : value f = value z := (mem_filter.mp hf).2
  refine ⟨f, he, ?_⟩
  intro i hi U hU hzero
  have hlater : ∀ j ∈ U, i < j := fun j hj => (mem_filter.mp (hU hj)).2
  have hnot : i ∉ U := fun hu => (lt_irrefl i) (hlater i hu)
  let T := insert i U
  let g (j : ι) := if j ∈ T then !(f j) else f j
  have hdiff : value f - value g = 0 := by
    calc
      _ = ∑ j ∈ univ.filter (fun j => j ∈ T), (if f j then v j else -v j) := by
        unfold value
        rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        by_cases hj : j ∈ T <;> cases hfj : f j <;> simp [g, hj, hfj]
      _ = 0 := by
        rw [filter_mem_eq_inter, univ_inter, show T = insert i U from rfl, sum_insert hnot]
        simpa only [hi, ↓reduceIte] using hzero
  have hg : g ∈ C := mem_filter.mpr ⟨mem_univ _, (sub_eq_zero.mp hdiff).symm.trans he⟩
  have hlt : toLex g < toLex f := by
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      have hn : j ∉ U := fun hmem => (not_lt_of_ge hj.le) (hlater j hmem)
      simp [g, T, hj.ne, hn]
    · simp [g, T, hi]
  exact (not_lt_of_ge (hmin g hg)) hlt

end MomentMatch

namespace MomentMatch

open Finset
variable {ι κ : Type*} {q : ℕ} [NeZero q] [Fintype κ]

noncomputable def χ (θ w : κ → ZMod q) : ℂ := ZMod.stdAddChar (∑ i, θ i * w i)

theorem χ_add (θ u w : κ → ZMod q) : χ θ (u + w) = χ θ u * χ θ w := by
  simp only [χ, Pi.add_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

theorem χ_add_left (θ φ w : κ → ZMod q) : χ (θ + φ) w = χ θ w * χ φ w := by
  simp only [χ, Pi.add_apply, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]

theorem χ_zero (θ : κ → ZMod q) : χ θ 0 = 1 := by
  simp [χ, AddChar.map_zero_eq_one]

theorem χ_zero_left (w : κ → ZMod q) : χ 0 w = 1 := by
  simp [χ, AddChar.map_zero_eq_one]

theorem norm_χ (θ w : κ → ZMod q) : ‖χ θ w‖ = 1 := by
  simp [χ, ZMod.stdAddChar_apply]

variable [DecidableEq κ]

theorem orthogonal (w : κ → ZMod q) (hw : w ≠ 0) :
    (∑ θ : κ → ZMod q, χ θ w) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  let φ : κ → ZMod q := Pi.single i 1
  have hφ : χ φ w ≠ 1 := by
    have he : (∑ j, φ j * w j) = w i := by
      rw [sum_eq_single i]
      · simp [φ]
      · intro j _ hj
        simp [φ, Pi.single_eq_of_ne hj]
      · simp
    unfold χ
    rw [he, ← (ZMod.stdAddChar (N := q)).map_zero_eq_one]
    exact fun h => hi (ZMod.injective_stdAddChar h)
  have hsum : χ φ w * (∑ θ : κ → ZMod q, χ θ w) = ∑ θ : κ → ZMod q, χ θ w := by
    rw [mul_sum]
    simp_rw [← χ_add_left]
    exact Equiv.sum_comp (Equiv.addLeft φ) (fun θ => χ θ w)
  by_contra h
  exact hφ ((mul_eq_right₀ h).mp hsum)

theorem forbidden (S : Finset ι) (p : ι → ℝ) (v : ι → κ → ZMod q) (w : κ → ZMod q)
    (h : ∀ U ⊆ S, w + ∑ j ∈ U, v j ≠ 0) :
    (∑ θ : κ → ZMod q, χ θ w * ∏ j ∈ S, (1 - (p j : ℂ) + (p j : ℂ) * χ θ (v j))) = 0 := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty =>
    have hw : w ≠ 0 := by simpa using h ∅ (empty_subset _)
    simpa using orthogonal w hw
  | @insert i S hi ih =>
    have h0 := ih w (fun U hU => h U (hU.trans (subset_insert _ _)))
    have h1 := ih (w + v i) (by
      intro U hU
      have ht := h (insert i U) (insert_subset_insert i hU)
      rw [sum_insert (show i ∉ U from fun hiU => hi (hU hiU)), ← add_assoc] at ht
      exact ht)
    let F (θ : κ → ZMod q) := ∏ j ∈ S, (1 - (p j : ℂ) + (p j : ℂ) * χ θ (v j))
    calc
      _ = (1 - (p i : ℂ)) * (∑ θ, χ θ w * F θ) +
          (p i : ℂ) * (∑ θ, χ θ (w + v i) * F θ) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro θ _
        rw [prod_insert hi, χ_add]
        unfold F
        ring
      _ = 0 := by
        unfold F
        rw [h0, h1, mul_zero, mul_zero, add_zero]

end MomentMatch

namespace MomentMatch

private noncomputable def phE (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

private theorem phUnit (t : ℝ) : ‖phE t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

private theorem phAdd (t u : ℝ) : phE (t+u) = phE t * phE u := by
  simp only [phE, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem phTri (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private theorem phAdjust (x : ℂ) (a t : ℝ) (ha : 0 ≤ a) :
    ‖x - (‖x‖ : ℂ) * phE t‖ ≤ 2 * ‖x - (a : ℂ) * phE t‖ := by
  have hr : |‖x‖ - a| ≤ ‖x - (a : ℂ) * phE t‖ := by
    have hh := abs_norm_sub_norm_le x ((a : ℂ) * phE t)
    rwa [norm_mul,phUnit,mul_one,Complex.norm_of_nonneg ha] at hh
  apply (phTri _ ((a : ℂ) * phE t) _).trans
  rw [← sub_mul,norm_mul,phUnit,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm a]
  linarith only [hr]

private theorem phTaylor (a t p : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : 1-a ≤ 2*p) (ht : |t| ≤ p) (hp : p ≤ 1) :
    ‖(a : ℂ) + Complex.I * (t : ℂ) - (a : ℂ)*phE t‖ ≤ 3*p^2 := by
  let w := Complex.I * (t : ℂ)
  have hw : ‖w‖ ≤ p := by simpa [w,norm_mul] using ht
  have he : ‖phE t - 1 - w‖ ≤ p^2 :=
    (Complex.norm_exp_sub_one_sub_id_le (hw.trans hp)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw 2)
  have hs : (a : ℂ) + Complex.I * (t : ℂ) - (a : ℂ)*phE t =
      ((1-a : ℝ) : ℂ)*w - (a : ℂ)*(phE t - 1 - w) := by
    dsimp [w]
    push_cast
    ring
  rw [hs]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul (a : ℂ),Complex.norm_of_nonneg (sub_nonneg.mpr ha'),Complex.norm_of_nonneg ha]
  have h1 := mul_le_mul hd hw (norm_nonneg _) ((sub_nonneg.mpr ha').trans hd)
  have h2 := mul_le_mul ha' he (norm_nonneg _) zero_le_one
  linarith only [h1,h2]

private theorem phOne (p : ℝ) (z : ℂ) (hp : 0 ≤ p) (hp' : p ≤ 1/100)
    (hz : ‖z‖ = 1) :
    let f := 1 - (p : ℂ) + (p : ℂ)*z
    ‖f - (‖f‖ : ℂ) * phE (p*z.im)‖ ≤ (7*p^2)*‖f‖ := by
  let f := 1 - (p : ℂ) + (p : ℂ)*z
  change ‖f - (‖f‖ : ℂ) * phE (p*z.im)‖ ≤ (7*p^2)*‖f‖
  have hr : f.re = 1-p+p*z.re := by simp [f]
  have hi : f.im = p*z.im := by simp [f]
  have hz' := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  have hl : 1-2*p ≤ f.re := by linarith only [hr,mul_le_mul_of_nonneg_left hz'.1 hp]
  have hu : f.re ≤ 1 := by linarith only [hr,mul_le_mul_of_nonneg_left hz'.2 hp]
  have ht : |p*z.im| ≤ p := by
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp ((Complex.abs_im_le_norm z).trans_eq hz)
  have ha : 0 ≤ f.re := by linarith only [hl,hp']
  have hh := phTaylor f.re (p*z.im) p ha hu (by linarith only [hl]) ht
    (by linarith only [hp'])
  have hfx : (f.re : ℂ) + Complex.I * (↑(p*z.im) : ℂ) = f := by
    rw [← hi, mul_comm Complex.I]
    exact Complex.re_add_im f
  rw [hfx] at hh
  have hn : 6/7 ≤ ‖f‖ := by linarith only [hl,hp',Complex.re_le_norm f]
  apply (phAdjust f f.re (p*z.im) ha).trans
  linarith only [hh,mul_le_mul_of_nonneg_left hn (sq_nonneg p)]

private theorem phJoin (x y : ℂ) (u v a b : ℝ)
    (hx : ‖x - (‖x‖ : ℂ)*phE u‖ ≤ a*‖x‖)
    (hy : ‖y - (‖y‖ : ℂ)*phE v‖ ≤ b*‖y‖) :
    ‖x*y - (‖x*y‖ : ℂ)*phE (u+v)‖ ≤ (a+b)*‖x*y‖ := by
  have he : x*y - (‖x*y‖ : ℂ)*phE (u+v) =
      (x - (‖x‖ : ℂ)*phE u)*y + ((‖x‖ : ℂ)*phE u)*(y - (‖y‖ : ℂ)*phE v) := by
    rw [norm_mul,Complex.ofReal_mul,phAdd]
    ring
  rw [he,norm_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg (norm_nonneg x),phUnit,mul_one]
  linarith only [mul_le_mul_of_nonneg_right hx (norm_nonneg y),
    mul_le_mul_of_nonneg_left hy (norm_nonneg x)]

private theorem phProd {ι : Type*} (s : Finset ι) (f : ι → ℂ) (u a : ι → ℝ)
    (h : ∀ i ∈ s, ‖f i - (‖f i‖ : ℂ)*phE (u i)‖ ≤ a i * ‖f i‖) :
    ‖(∏ i ∈ s, f i) - (‖∏ i ∈ s, f i‖ : ℂ)*phE (∑ i ∈ s, u i)‖ ≤
      (∑ i ∈ s, a i) * ‖∏ i ∈ s, f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phE]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact phJoin _ _ _ _ _ _ (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem phEnd (F : ℂ) (T B : ℝ)
    (he : ‖F - (‖F‖ : ℂ)*phE T‖ ≤ 7*B*‖F‖)
    (hB : B ≤ 1/100) (hT : |T| ≤ 1/100) :
    ‖F - (‖F‖ : ℂ)‖ ≤ (1/10 : ℝ) * ‖F‖ := by
  have hu : ‖Complex.I * (T : ℂ)‖ = |T| := by simp
  have hd : ‖phE T - 1‖ ≤ 2 * |T| := by
    rw [← hu]
    exact Complex.norm_exp_sub_one_le (by rw [hu]; linarith only [hT])
  have hr : ‖(‖F‖ : ℂ)*phE T - (‖F‖ : ℂ)‖ ≤ ‖F‖ * (2*|T|) := by
    rw [← mul_sub_one,norm_mul,Complex.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  apply (phTri F ((‖F‖ : ℂ)*phE T) (‖F‖ : ℂ)).trans
  apply (add_le_add he hr).trans
  have hb : 7*B + 2*|T| ≤ 1/10 := by linarith only [hB,hT]
  linarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg F)]

theorem phaseEstimateSharp {ι : Type*} (s : Finset ι) (p : ι → ℝ) (z : ι → ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1/100)
    (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (hsq : ∑ i ∈ s, (p i)^2 ≤ (1/100 : ℝ))
    (hphase : |∑ i ∈ s, p i * (z i).im| ≤ (1/100 : ℝ)) :
    let F : ℂ := ∏ i ∈ s, (1 - (p i : ℂ) + (p i : ℂ)*z i)
    ‖F - (‖F‖ : ℂ)‖ ≤ (1/10 : ℝ)*‖F‖ := by
  have he := phProd s (fun i => 1 - (p i : ℂ) + (p i : ℂ)*z i)
    (fun i => p i * (z i).im) (fun i => 7*(p i)^2)
    (fun i hi => phOne (p i) (z i) (hp i hi).1 (hp i hi).2 (hz i hi))
  rw [← Finset.mul_sum] at he
  exact phEnd _ _ _ he hsq hphase

theorem phaseEstimate {ι : Type*} (s : Finset ι) (p : ι → ℝ) (z : ι → ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1/100)
    (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (hsq : ∑ i ∈ s, (p i)^2 ≤ (1/100 : ℝ))
    (hphase : |∑ i ∈ s, p i * (z i).im| ≤ (1/100 : ℝ)) :
    let F : ℂ := ∏ i ∈ s, (1 - (p i : ℂ) + (p i : ℂ)*z i)
    ‖F - (‖F‖ : ℂ)‖ ≤ (1/4 : ℝ)*‖F‖ := by
  exact (phaseEstimateSharp s p z hp hz hsq hphase).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

end MomentMatch

namespace MomentMatch

open Finset

/-- A random signed increment cannot increase the modulus of a Fourier coefficient. -/
theorem stepBound (z : ℂ) (p : ℝ) (hz : ‖z‖ = 1) :
    ‖1 - (p : ℂ) + (p : ℂ) * z‖ ≤ 1 - p * (1-p) * (1-z.re) := by
  have hu : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  let w := 1 - (p : ℂ) + (p : ℂ) * z
  have hw : ‖w‖ ^ 2 = 1 - 2 * p * (1-p) * (1-z.re) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.one_im,
      Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    linear_combination p ^ 2 * hu
  change ‖w‖ ≤ _
  nlinarith only [hw, sq_nonneg (1 - ‖w‖)]

theorem noIncrease (z : ℂ) (p : ℝ) (hz : ‖z‖ = 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ‖1 - (p : ℂ) + (p : ℂ) * z‖ ≤ 1 := by
  apply (stepBound z p hz).trans
  exact sub_le_self _ (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
    (sub_nonneg.mpr ((Complex.re_le_norm z).trans_eq hz)))

/-- Losing a single Fourier coefficient contracts the sum of moduli when
all phases lie in a narrow sector. The ambient finite set may be any group. -/
theorem contraction :
    ∀ {Θ : Type} [Fintype Θ] (F z : Θ → ℂ) (p : ℝ),
    0 ≤ p → p ≤ 1/2 → (∀ t, ‖z t‖ = 1) →
    (∀ t, ‖F t - (‖F t‖ : ℂ)‖ ≤ (1/4 : ℝ) * ‖F t‖) →
    (∑ t, z t * F t) = 0 →
    (∑ t, ‖(1 - (p : ℂ) + (p : ℂ) * z t) * F t‖) ≤
      (1 - p/4) * ∑ t, ‖F t‖ := by
  intro Θ _ F z p hp hp' hz hF hzero
  have hcos : ∑ t, (z t).re * ‖F t‖ ≤ (1/4 : ℝ) * ∑ t, ‖F t‖ := by
    have ha : ∑ t, ((z t).re * ‖F t‖ - (z t * F t).re) ≤
        ∑ t, 1/4 * ‖F t‖ := by
      apply sum_le_sum
      intro t _
      have hn := (Complex.re_le_norm (z t * ((‖F t‖ : ℂ) - F t)))
      rw [norm_mul, hz t, one_mul, norm_sub_rev, mul_sub, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hn
      exact hn.trans (hF t)
    rw [sum_sub_distrib, ← Complex.re_sum, hzero, Complex.zero_re, sub_zero, ← mul_sum] at ha
    exact ha
  have htot : 0 ≤ ∑ t, ‖F t‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  calc
    _ ≤ ∑ t, (‖F t‖ - p*(1-p) * (‖F t‖ - (z t).re * ‖F t‖)) := by
      apply sum_le_sum
      intro t _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (stepBound _ _ (hz t)) (norm_nonneg _)).trans_eq
        (by ring)
    _ = (∑ t, ‖F t‖) - p*(1-p) * ((∑ t, ‖F t‖) - ∑ t, (z t).re * ‖F t‖) := by
      rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib]
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hcos (mul_nonneg hp (by linarith : 0 ≤ 1 - p))
      have hl := mul_nonneg (mul_nonneg hp (by linarith : 0 ≤ 1/2 - p)) htot
      linarith [mul_nonneg hp htot]

end MomentMatch

namespace MomentMatch

open Finset
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] {q : ℕ} [NeZero q] [Fintype κ] [DecidableEq κ]

/-- If every positive pivot forbids cancellation by later points and the signed
imaginary parts of every suffix are small, the positive labels have limited mass. -/
theorem suffixBound (u : ι → κ → ZMod q) (f : ι → Bool) (p : ι → ℝ)
    (hban : ∀ i, f i = true → ∀ U ⊆ univ.filter (fun j => i < j),
      u i + ∑ j ∈ U, u j ≠ 0)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/100)
    (hsq : ∑ i, (p i)^2 ≤ (1/100 : ℝ))
    (hphase : ∀ i (θ : κ → ZMod q),
      |∑ j ∈ univ.filter (fun j => i < j), p j * (χ θ (u j)).im| ≤ (1/100 : ℝ)) :
    1 ≤ (Fintype.card (κ → ZMod q) : ℝ) *
      Real.exp (-(∑ i, if f i then p i else 0)/4) := by
  classical
  let F (S : Finset ι) (θ : κ → ZMod q) := ∏ j ∈ S,
    (1 - (p j : ℂ) + (p j : ℂ) * χ θ (u j))
  have bound (S : Finset ι) (hs : ∀ i ∈ S, ∀ j, i < j → j ∈ S) :
      (∑ θ, ‖F S θ‖) ≤ (Fintype.card (κ → ZMod q) : ℝ) *
        Real.exp (-(∑ i ∈ S, if f i then p i else 0)/4) := by
    induction S using Finset.induction_on_min with
    | empty => simp [F]
    | insert i S hi ih =>
      have hni : i ∉ S := fun h => (lt_irrefl i) (hi i h)
      have hS : S = univ.filter (fun j => i < j) := by
        ext j
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hi j, fun hj => (mem_insert.mp (hs i (mem_insert_self _ _) j hj)).resolve_left
          (ne_of_gt hj)⟩
      have htail : ∀ a ∈ S, ∀ b, a < b → b ∈ S := by
        intro a ha b hb
        rw [hS]
        exact mem_filter.mpr ⟨mem_univ _, lt_trans (hi a ha) hb⟩
      have hF (θ : κ → ZMod q) :
          F (insert i S) θ = (1 - (p i : ℂ) + (p i : ℂ) * χ θ (u i)) * F S θ :=
        prod_insert hni
      specialize ih htail
      rw [sum_insert hni]
      simp only [hF]
      cases hf : f i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        apply le_trans _ ih
        apply sum_le_sum
        intro θ _
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (noIncrease _ _ (norm_χ _ _)
          (hp i).1 (by linarith [(hp i).2]))
      | true =>
        simp only [↓reduceIte]
        have sec (θ : κ → ZMod q) :
            ‖F S θ - (‖F S θ‖ : ℂ)‖ ≤ (1/4 : ℝ)*‖F S θ‖ := by
          exact phaseEstimate S p (fun j => χ θ (u j)) (fun j _ => hp j)
            (fun j _ => norm_χ _ _) ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
              (fun j _ _ => sq_nonneg (p j))).trans hsq) (by rw [hS]; exact hphase i θ)
        have vanish : ∑ θ, χ θ (u i) * F S θ = 0 :=
          forbidden S p u (u i) (by rw [hS]; exact hban i hf)
        have step := contraction (F S) (fun θ => χ θ (u i)) (p i) (hp i).1
          (by linarith [(hp i).2]) (fun θ => norm_χ _ _) sec vanish
        have hdec : 1 - p i / 4 ≤ Real.exp (-p i/4) := by
          linarith [Real.add_one_le_exp (-p i/4)]
        have hmass : 0 ≤ ∑ θ, ‖F S θ‖ := sum_nonneg (fun _ _ => norm_nonneg _)
        apply step.trans
        apply (mul_le_mul hdec ih hmass (Real.exp_pos _).le).trans_eq
        rw [neg_add, add_div, Real.exp_add]
        ring
  have hzero : ‖F univ 0‖ = 1 := by simp [F, χ_zero_left]
  rw [← hzero]
  exact (single_le_sum (f := fun θ => ‖F univ θ‖) (fun _ _ => norm_nonneg _)
    (mem_univ 0)).trans (bound univ (fun _ _ _ _ => mem_univ _))

end MomentMatch

namespace MomentMatch

open Finset
variable {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]

theorem stdAddChar_neg_im (t : ZMod q) :
    (ZMod.stdAddChar (-t)).im = -(ZMod.stdAddChar t).im := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.conj_im]

theorem residueBound (r : ι → ZMod q) (a : ι → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ c : ℕ, |∑ i, if c ≤ (r i).val then a i else 0| ≤ b) :
    |∑ i, a i * (ZMod.stdAddChar (r i)).im| ≤ 8 * b := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let g (j : ℕ) := Real.sin (2 * Real.pi * ((j : ℝ) / q))
  have hz : g 0 = 0 := by simp [g]
  have step (j : ℕ) : |g (j+1) - g j| ≤ 8 / (q : ℝ) := by
    apply (Real.abs_sin_sub_sin_le _ _).trans
    have he : 2 * Real.pi * (((j+1 : ℕ) : ℝ) / q) - 2 * Real.pi * ((j : ℝ) / q) =
        2 * Real.pi / q := by
      push_cast
      ring
    rw [he, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / q)]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hq.le
  have expand (i : ι) : a i * (ZMod.stdAddChar (r i)).im =
      ∑ j ∈ range q, (if j+1 ≤ (r i).val then a i else 0) * (g (j+1) - g j) := by
    have hrange : (range q).filter (fun j => j+1 ≤ (r i).val) = range (r i).val := by
      ext j
      simp only [mem_filter, mem_range]
      have := ZMod.val_lt (r i)
      omega
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter, hrange, ← mul_sum, sum_range_sub, hz, sub_zero,
      ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
  calc
    _ = |∑ j ∈ range q, (∑ i, if j+1 ≤ (r i).val then a i else 0) * (g (j+1) - g j)| := by
      simp_rw [expand, sum_mul]
      rw [sum_comm]
    _ ≤ ∑ j ∈ range q, |(∑ i, if j+1 ≤ (r i).val then a i else 0) * (g (j+1) - g j)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range q, b * (8 / (q : ℝ)) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (h (j+1)) (step j) (abs_nonneg _) hb
    _ = 8 * b := by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp

end MomentMatch

namespace MomentMatch

open Finset

private theorem boostVote {δ r : ℝ} (hpos : 0 < δ) (hle : δ ≤ 1)
    (hr : r = 1 ∨ r = -1) :
    Real.exp (-δ / 2 * r) ≤ 1 + δ^2 / 4 - δ / 2 * r := by
  have hb : |-δ / 2 * r| ≤ 1 := by
    rcases hr with rfl | rfl <;> apply abs_le.mpr <;> constructor <;> linarith
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hb)).2
  rcases hr with rfl | rfl <;> linarith only [he]

private theorem boostStep {ι : Type} [Fintype ι] {δ : ℝ} (hpos : 0 < δ) (hle : δ ≤ 1)
    (w h : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsign : ∀ i, h i = 1 ∨ h i = -1)
    (hedge : δ * (∑ i, w i) ≤ ∑ i, w i * h i) :
    (∑ i, w i * Real.exp (-δ / 2 * h i)) ≤ (∑ i, w i) * Real.exp (-(δ^2) / 4) := by
  calc
    _ ≤ ∑ i, ((1 + δ^2 / 4) * w i - δ / 2 * (w i * h i)) := by
      refine sum_le_sum fun i _ => ?_
      exact (mul_le_mul_of_nonneg_left (boostVote hpos hle (hsign i)) (hw i)).trans_eq (by ring)
    _ = (1 + δ^2 / 4) * (∑ i, w i) - δ / 2 * (∑ i, w i * h i) := by
      rw [sum_sub_distrib, mul_sum, mul_sum]
    _ ≤ (∑ i, w i) * (-(δ^2) / 4 + 1) := by
      linarith only [mul_le_mul_of_nonneg_left hedge (show 0 ≤ δ / 2 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sum_nonneg fun i _ => hw i)

/-- Weighted signed edge on every distribution yields a strict majority on every point. -/
theorem boost {ι : Type} [Fintype ι] (H : Set (ι → ℝ)) (δ : ℝ)
    (hpos : 0 < δ) (hle : δ ≤ 1)
    (hsign : ∀ h ∈ H, ∀ i, h i = 1 ∨ h i = -1)
    (weak : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
        ∃ h ∈ H, δ * (∑ i, w i) ≤ ∑ i, w i * h i)
    (L : ℕ) (hL : (Fintype.card ι : ℝ) * Real.exp (-(L : ℝ) * δ^2 / 4) < 1) :
    ∃ v : Fin L → ι → ℝ, (∀ j, v j ∈ H) ∧ ∀ i, 0 < ∑ j, v j i := by
  classical
  have build (t : ℕ) : ∃ v : Fin t → ι → ℝ, (∀ j, v j ∈ H) ∧
      (∑ i, Real.exp (-δ / 2 * ∑ j, v j i)) ≤
        (Fintype.card ι : ℝ) * Real.exp (-(t : ℝ) * δ^2 / 4) := by
    induction t with
    | zero =>
      refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
      simp
    | succ t ih =>
      obtain ⟨v, hv, hb⟩ := ih
      let w : ι → ℝ := fun i => Real.exp (-δ / 2 * ∑ j, v j i)
      have hw (i : ι) : 0 ≤ w i := (Real.exp_pos _).le
      obtain ⟨h, hh, hedge⟩ := weak w hw
      let u : Fin (t + 1) → ι → ℝ := Fin.cons h v
      refine ⟨u, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa [u] using hh
        | succ j => simpa [u] using hv j
      have step (i : ι) : Real.exp (-δ / 2 * ∑ j, u j i) =
          w i * Real.exp (-δ / 2 * h i) := by
        rw [Fin.sum_univ_succ]
        simp only [u, Fin.cons_zero, Fin.cons_succ, w, ← Real.exp_add]
        congr 1
        ring
      simp_rw [step]
      refine (boostStep hpos hle w h hw (hsign h hh) hedge).trans ?_
      refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      push_cast
      congr 2
      ring
  obtain ⟨v, hv, hpot⟩ := build L
  refine ⟨v, hv, fun i => ?_⟩
  have hi := single_le_sum (f := fun i => Real.exp (-δ / 2 * ∑ j, v j i))
    (fun j _ => (Real.exp_pos _).le) (mem_univ i)
  have hsmall := Real.exp_lt_one_iff.mp (hi.trans_lt (hpot.trans_lt hL))
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith : -δ / 2 ≤ 0) hn)) hsmall

end MomentMatch

namespace MomentMatch

open Finset
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] {q : ℕ} [NeZero q] [Fintype κ]

def atomM (v : ι → κ → ZMod q) (b : ι → Bool) : Prop :=
  b = (fun _ => true) ∨ (∃ i, b = (fun j => decide (j = i))) ∨
    ∃ (i : ι) (θ : κ → ZMod q) (c : ℕ),
      b = (fun j => decide (i < j ∧ c ≤ (∑ a, θ a * v j a).val))

def voteM (v : ι → κ → ZMod q) (b : ι → Bool) : Prop :=
  atomM v b ∨ ∃ t, atomM v t ∧ b = (fun j => !(t j))

def signM (x : Bool) : ℝ := if x then 1 else -1
def marginM (f b : ι → Bool) (i : ι) : ℝ := signM (f i) * signM (b i)

omit [Fintype ι] [LinearOrder ι] in
theorem margin_sign (f b : ι → Bool) (i : ι) :
    marginM f b i = 1 ∨ marginM f b i = -1 := by
  unfold marginM signM
  cases f i <;> cases b i <;> norm_num

omit [NeZero q] in
private theorem indicatorBound (v : ι → κ → ZMod q) (f : ι → Bool) (p : ι → ℝ) (d : ℝ)
    (hn : ∀ b, voteM v b → ∑ i, p i * marginM f b i < d)
    (b : ι → Bool) (hb : atomM v b) :
    |∑ i, if b i then p i * signM (f i) else 0| < d := by
  have hneg (g : ι → Bool) (hg : atomM v g) :
      -d < ∑ i, p i * marginM f g i := by
    have h := hn (fun i => !(g i)) (.inr ⟨g, hg, rfl⟩)
    have eq : ∀ i, p i * marginM f (fun i => !(g i)) i = -(p i * marginM f g i) := by
      intro i
      simp only [marginM, signM]
      by_cases hgi : g i = true <;> simp [hgi]
    simp only [eq, sum_neg_distrib] at h
    linarith
  have ht : atomM v (fun _ => true) := .inl rfl
  have he : 2 * (∑ i, if b i then p i * signM (f i) else 0) =
      (∑ i, p i * marginM f b i) + ∑ i, p i * marginM f (fun _ => true) i := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [marginM, signM]
    cases b i <;> cases f i <;> simp <;> ring
  exact abs_lt.mpr ⟨by linarith [hneg b hb, hneg _ ht],
    by linarith [hn b (.inl hb), hn _ (.inl ht)]⟩

/-- It suffices to use constants, singletons and thresholded residues on suffixes.
The common scale T depends only on the number of characters. -/
theorem weakM [DecidableEq κ] (v : ι → κ → ZMod q) (f : ι → Bool)
    (hban : ∀ i, f i = true → ∀ U ⊆ univ.filter (fun j => i < j),
      v i + ∑ j ∈ U, (if f j then v j else -v j) ≠ 0)
    (T : ℝ) (hT : 1 ≤ T)
    (hsize : (Fintype.card (κ → ZMod q) : ℝ) * Real.exp (-T/12) < 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ b, voteM v b ∧ (1/(1000*T^2)) * (∑ i, w i) ≤ ∑ i, w i * marginM f b i := by
  classical
  by_contra! hn
  have ht : 0 < T := by linarith
  have hw0 : 0 < ∑ i, w i := by
    by_contra! hc
    have he := le_antisymm hc (sum_nonneg (fun i _ => hw i))
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hw i)).mp he
    have h := hn (fun _ => true) (.inl (.inl rfl))
    simp [fun i => hz i (mem_univ i)] at h
  let p (i : ι) := (T / ∑ j, w j) * w i
  let d := 1/(1000*T)
  have hd : d ≤ 1/1000 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hs : ∑ i, p i = T := by
    simp only [p, ← mul_sum, div_mul_cancel₀ _ hw0.ne']
  have hc (b : ι → Bool) (hb : voteM v b) : ∑ i, p i * marginM f b i < d := by
    simp only [p, mul_assoc, ← mul_sum]
    apply (mul_lt_mul_of_pos_left (hn b hb) (div_pos ht hw0)).trans_eq
    unfold d
    field_simp
  have ha := indicatorBound v f p d hc
  have hp (i : ι) : 0 ≤ p i ∧ p i ≤ d := by
    have hn' := mul_nonneg (div_pos ht hw0).le (hw i)
    have hi := ha (fun j => decide (j = i)) (.inr (.inl ⟨i,rfl⟩))
    simp only [decide_eq_true_eq, sum_ite_eq', mem_univ, ↓reduceIte, abs_mul] at hi
    have he : |signM (f i)| = 1 := by cases f i <;> norm_num [signM]
    rw [he, mul_one] at hi
    exact ⟨hn', (le_abs_self _).trans hi.le⟩
  have hsq : ∑ i, (p i)^2 ≤ (1/100 : ℝ) := by
    calc
      _ ≤ ∑ i, d * p i := sum_le_sum (fun i _ => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (hp i).2 (hp i).1)
      _ = 1/1000 := by rw [← mul_sum, hs]; unfold d; field_simp
      _ ≤ _ := by norm_num
  have hmass : T/3 ≤ ∑ i, if f i then p i else 0 := by
    have ht' := ha (fun _ => true) (.inl rfl)
    simp only [↓reduceIte] at ht'
    have he : (∑ i, p i * signM (f i)) = 2*(∑ i, if f i then p i else 0) - T := by
      rw [← hs, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      cases f i <;> simp [signM]
      ring
    linarith [(abs_lt.mp ht').1]
  let u (i : ι) := if f i then v i else -v i
  have hphase (i : ι) (θ : κ → ZMod q) :
      |∑ j ∈ univ.filter (fun j => i < j), p j * (χ θ (u j)).im| ≤ (1/100 : ℝ) := by
    let r (j : ι) := ∑ a, θ a * v j a
    let a (j : ι) := if i < j then p j * signM (f j) else 0
    have hr (c : ℕ) : |∑ j, if c ≤ (r j).val then a j else 0| ≤ d := by
      have hg := ha (fun j => decide (i < j ∧ c ≤ (r j).val)) (.inr (.inr ⟨i,θ,c,rfl⟩))
      apply le_trans _ hg.le
      apply le_of_eq
      congr 1
      apply sum_congr rfl
      intro j _
      by_cases h : i < j <;> simp [a, h]
    have he : (∑ j ∈ univ.filter (fun j => i < j), p j * (χ θ (u j)).im) =
        ∑ j, a j * (ZMod.stdAddChar (r j)).im := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : i < j
      · cases hf : f j <;> simp [u, hf, h, χ, r, a, signM, sum_neg_distrib, stdAddChar_neg_im]
      · simp [a, h]
    rw [he]
    exact (residueBound r a d (by unfold d; positivity) hr).trans (by linarith)
  have hu (i : ι) (hi : f i = true) :
      ∀ U ⊆ univ.filter (fun j => i < j), u i + ∑ j ∈ U, u j ≠ 0 := by
    have hui : u i = v i := by simp [u, hi]
    rw [hui]
    exact hban i hi
  have hx := suffixBound u f p hu (fun i => ⟨(hp i).1, by linarith [(hp i).2]⟩) hsq hphase
  exact not_le.mpr hsize (hx.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith)) (by positivity)))

end MomentMatch

namespace MomentMatch

/-- A budget for appending binary gates while retaining every previously available wire. -/
inductive Grow {X : Type} : Set (X → Bool) → Set (X → Bool) → ℕ → Prop
  | refl (S) : Grow S S 0
  | gate {S} {f g : X → Bool} (op : Bool → Bool → Bool) (hf : f ∈ S) (hg : g ∈ S) :
      Grow S (insert (fun x => op (f x) (g x)) S) 1
  | trans {S T U} {a b} (h : Grow S T a) (k : Grow T U b) : Grow S U (a + b)
  | weaken {S T} {a b} (h : Grow S T a) (hle : a ≤ b) : Grow S T b

variable {X : Type} {S T : Set (X → Bool)}

theorem Grow.subset {a : ℕ} (h : Grow S T a) : S ⊆ T := by
  induction h with
  | refl => exact Set.Subset.rfl
  | gate => exact Set.subset_insert _ _
  | trans _ _ ih ik => exact ih.trans ik
  | weaken _ _ ih => exact ih

private theorem singleGate {f g : X → Bool} (op : Bool → Bool → Bool)
    (hf : f ∈ S) (hg : g ∈ S) :
    ∃ T, Grow S T 1 ∧ (fun x => op (f x) (g x)) ∈ T :=
  ⟨_, Grow.gate op hf hg, Set.mem_insert _ _⟩

private def sumWire (a b k : Bool) : Bool := (a ^^ b) ^^ k

private def carryWire (a b k : Bool) : Bool := (a && b) || ((a ^^ b) && k)

private theorem fullAdder {a b k : X → Bool} (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S) :
    ∃ T, Grow S T 5 ∧ (fun x => sumWire (a x) (b x) (k x)) ∈ T ∧
      (fun x => carryWire (a x) (b x) (k x)) ∈ T := by
  obtain ⟨_, g₁, hx⟩ := singleGate (· ^^ ·) ha hb
  obtain ⟨_, g₂, hs⟩ := singleGate (· ^^ ·) hx (g₁.subset hk)
  have g₁₂ := g₁.trans g₂
  obtain ⟨_, g₃, hp⟩ := singleGate (· && ·) (g₁₂.subset ha) (g₁₂.subset hb)
  obtain ⟨_, g₄, hq⟩ := singleGate (· && ·) (g₃.subset (g₂.subset hx))
    (g₃.subset (g₁₂.subset hk))
  obtain ⟨_, g₅, hc⟩ := singleGate (· || ·) (g₄.subset hp) hq
  exact ⟨_, (((g₁₂.trans g₃).trans g₄).trans g₅),
    g₅.subset (g₄.subset (g₃.subset hs)), hc⟩

private theorem bitZeroValue (a : ℕ) : (a.testBit 0).toNat = a % 2 := by
  simp [Bool.toNat]
  split <;> omega

private theorem fullAdderValue (a b : ℕ) (k : Bool) :
    (a + b + k.toNat).testBit 0 = sumWire (a.testBit 0) (b.testBit 0) k ∧
    (a + b + k.toNat) / 2 =
      a / 2 + b / 2 + (carryWire (a.testBit 0) (b.testBit 0) k).toNat := by
  have ha := bitZeroValue a
  have hb := bitZeroValue b
  generalize a.testBit 0 = p at ha ⊢
  generalize b.testBit 0 = q at hb ⊢
  cases p <;> cases q <;> cases k <;> simp [sumWire, carryWire] at * <;> omega

private def BitsReady (S : Set (X → Bool)) (m : ℕ) (a : X → ℕ) : Prop :=
  ∀ i, i < m → (fun x => (a x).testBit i) ∈ S

private theorem shiftBits {a : X → ℕ} {m : ℕ}
    (ha : BitsReady S (m + 1) a) (hst : S ⊆ T) :
    BitsReady T m (fun x => a x / 2) := by
  intro i hi
  simp only [Nat.testBit_div_two]
  exact hst (ha (i+1) (by omega))

private theorem ripple (m : ℕ) (a b : X → ℕ) (k : X → Bool)
    (ha : BitsReady S m a) (hb : BitsReady S m b) (hk : k ∈ S) :
    ∃ T, Grow S T (5 * m) ∧ BitsReady T m (fun x => a x + b x + (k x).toNat) := by
  induction m generalizing S a b k with
  | zero => exact ⟨_, Grow.refl S, fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨U, g, hs, hc⟩ := fullAdder (ha 0 (by omega)) (hb 0 (by omega)) hk
    obtain ⟨T, t, hbit⟩ := ih _ _ _ (shiftBits ha g.subset) (shiftBits hb g.subset) hc
    refine ⟨T, (g.trans t).weaken (by omega), ?_⟩
    intro i hi
    cases i with
    | zero =>
      simp_rw [fun x => (fullAdderValue (a x) (b x) (k x)).1]
      exact t.subset hs
    | succ i =>
      simp_rw [Nat.testBit_succ, fun x => (fullAdderValue (a x) (b x) (k x)).2]
      exact hbit i (by omega)

private theorem controlledBits (m a : ℕ) {f : X → Bool}
    (hfalse : (fun _ => false) ∈ S) (hf : f ∈ S) :
    BitsReady S m (fun x => if f x then a else 0) := by
  intro i _
  by_cases ht : a.testBit i = true
  · have e : (fun x => (if f x then a else 0).testBit i) = f := by
      funext x
      cases f x <;> simp [ht]
    rwa [e]
  · have e : (fun x => (if f x then a else 0).testBit i) = (fun _ => false) := by
      funext x
      cases f x <;> simp [ht]
    rwa [e]

private theorem weightedBits {ι : Type} (m : ℕ) (s : Finset ι) (b : ι → X → Bool)
    (a : ι → ℕ) (hfalse : (fun _ => false) ∈ S) (hb : ∀ i, b i ∈ S) :
    ∃ T, Grow S T (s.card * (5 * m)) ∧
      BitsReady T m (fun x => ∑ i ∈ s, if b i x then a i else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨S, (Grow.refl S).weaken (by simp), ?_⟩
    intro i _
    simpa using hfalse
  | @insert i s hi ih =>
    obtain ⟨U, g, hs⟩ := ih
    have hzero := g.subset hfalse
    have hiBits := controlledBits m (a i) hzero (g.subset (hb i))
    obtain ⟨T, t, ht⟩ := ripple m _ _ _ hiBits hs hzero
    refine ⟨T, (g.trans t).weaken ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    · simpa only [Finset.sum_insert hi, Bool.toNat_false, Nat.add_zero] using ht

private def compareLow (m c : ℕ) : ℕ := if c ≤ 2^m then c else c - 2^m

private def compareOp (m c : ℕ) (low hi : Bool) : Bool :=
  if c ≤ 2^m then low || hi else low && hi

private theorem compareStep (a m c : ℕ) :
    decide (c ≤ a % 2^(m+1)) =
      compareOp m c (decide (compareLow m c ≤ a % 2^m)) (a.testBit m) := by
  rw [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt a (show 0 < 2^m by positivity)
  have hb : a / 2^m % 2 = 0 ∨ a / 2^m % 2 = 1 := by omega
  apply Bool.eq_iff_iff.mpr
  rcases hb with hb | hb <;> by_cases hc : c ≤ 2^m <;>
    simp [hb, compareOp, compareLow, hc] <;> omega

private theorem compareBits (m c : ℕ) (a : X → ℕ) (ha : BitsReady S m a)
    (hfalse : (fun _ => false) ∈ S) (htrue : (fun _ => true) ∈ S) :
    ∃ T, Grow S T m ∧ (fun x => decide (c ≤ a x % 2^m)) ∈ T := by
  induction m generalizing c with
  | zero =>
    refine ⟨S, Grow.refl S, ?_⟩
    cases c with
    | zero => simpa using htrue
    | succ c => simpa [Nat.mod_one] using hfalse
  | succ m ih =>
    obtain ⟨U, g, hl⟩ := ih (compareLow m c) (fun i hi => ha i (by omega))
    obtain ⟨T, t, ht⟩ := singleGate (compareOp m c) hl (g.subset (ha m (by omega)))
    refine ⟨T, g.trans t, ?_⟩
    simp_rw [fun x => compareStep (a x) m c]
    exact ht

/-- Compute a threshold of a modular weighted sum. The hardwired coefficients cost no gates.
Each term costs at most five gates per bit and the final comparison costs one per bit. -/
theorem threshold {ι : Type} [Fintype ι]
    (hfalse : (fun _ => false) ∈ S) (htrue : (fun _ => true) ∈ S)
    (b : ι → X → Bool) (hb : ∀ i, b i ∈ S) (a : ι → ℕ) (m c : ℕ) :
    ∃ T, Grow S T (8 * (Fintype.card ι + 1) * (m + 1)) ∧
      (fun x => decide (c ≤ (∑ i, if b i x then a i else 0) % 2^m)) ∈ T := by
  obtain ⟨U, g, hu⟩ := weightedBits m Finset.univ b a hfalse hb
  obtain ⟨T, t, ht⟩ := compareBits m c _ hu (g.subset hfalse) (g.subset htrue)
  refine ⟨T, (g.trans t).weaken ?_, ht⟩
  rw [Finset.card_univ]
  nlinarith [Nat.zero_le (Fintype.card ι * m)]

end MomentMatch

namespace MomentMatch

private theorem scExp (m : ℕ) (x : ℝ) (h : (m : ℝ) + x < 0) :
    (2 : ℝ)^m * Real.exp x < 1 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo m
  rw [← Real.exp_nat_mul, mul_one] at hpow
  calc
    (2 : ℝ)^m * Real.exp x ≤ Real.exp m * Real.exp x :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp ((m : ℝ)+x) := (Real.exp_add _ _).symm
    _ < 1 := Real.exp_lt_one_iff.mpr h

theorem scales (k D : ℕ) :
    ((2^(k+1) : ℝ)^D) * Real.exp (-(scaleM k D : ℝ)/12) < 1 ∧
      (2 : ℝ)^k * Real.exp (-(roundsM k D : ℝ) * (1/(1000*(scaleM k D : ℝ)^2))^2 / 4) < 1 := by
  constructor
  · rw [← pow_mul]
    apply scExp
    unfold scaleM
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) D,
      show 0 ≤ (k : ℝ) * D by positivity]
  · apply scExp
    have hn : (scaleM k D : ℝ) ≠ 0 := by unfold scaleM; positivity
    have he : -(roundsM k D : ℝ) * (1/(1000*(scaleM k D : ℝ)^2))^2 / 4 = -((k : ℝ)+1) := by
      unfold roundsM
      push_cast
      field_simp
    rw [he]
    linarith

end MomentMatch

namespace MomentMatch
open Finset

/-- Modular moment matching on *any* ordered set of at most 2^k points.
The consensus uses only modular threshold tests, not real-valued gates. -/
theorem learnM {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] (k : ℕ)
    (hsize : Fintype.card ι ≤ 2^k) (v : ι → κ → ZMod (2^(k+1))) (z : ι → Bool) :
    ∃ (f : ι → Bool) (b : Fin (roundsM k (Fintype.card κ)) → ι → Bool),
      (∑ j ∈ univ.filter (fun j => f j = true), v j) =
        (∑ j ∈ univ.filter (fun j => z j = true), v j) ∧
      (∀ t, voteM v (b t)) ∧
      ∀ j, 0 < ∑ t, (if f j = b t j then (1 : ℝ) else -1) := by
  classical
  obtain ⟨f,he,hban⟩ := lexPivot v z
  let D := Fintype.card κ
  let T : ℝ := scaleM k D
  let δ := 1/(1000*T^2)
  have hscale : 1 ≤ T := by
    have h : 0 < scaleM k D := by unfold scaleM; positivity
    unfold T
    exact_mod_cast (show 1 ≤ scaleM k D from h)
  have ht : 0 < T := by linarith
  have hd : δ ≤ 1 := by
    unfold δ
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hs : (Fintype.card (κ → ZMod (2^(k+1))) : ℝ) * Real.exp (-T/12) < 1 := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    exact (scales k D).1
  let H := {r : ι → ℝ | ∃ b, voteM v b ∧ marginM f b = r}
  have hsign : ∀ r ∈ H, ∀ i, r i = 1 ∨ r i = -1 := by
    rintro _ ⟨b,_,rfl⟩ i
    exact margin_sign f b i
  have weak (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
      ∃ r ∈ H, δ * (∑ i, w i) ≤ ∑ i, w i * r i := by
    obtain ⟨b,hb,h⟩ := weakM v f hban T hscale hs w hw
    exact ⟨_,⟨b,hb,rfl⟩,h⟩
  have hL : (Fintype.card ι : ℝ) * Real.exp (-(roundsM k D : ℝ) * δ^2 / 4) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize : (Fintype.card ι : ℝ) ≤ 2^k)
      (Real.exp_pos _).le) (scales k D).2
  obtain ⟨r,hr,hh⟩ := boost H δ (by unfold δ; positivity) hd hsign weak _ hL
  change ∀ t, ∃ b, voteM v b ∧ marginM f b = r t at hr
  choose b hb hr using hr
  refine ⟨f,b,he,hb,?_⟩
  intro j
  apply lt_of_lt_of_eq (hh j)
  apply sum_congr rfl
  intro t _
  rw [← hr t]
  unfold marginM signM
  cases f j <;> cases b t j <;> norm_num

end MomentMatch

namespace MomentMatch

open PEqualNP.MetaComplexity

def inputsM (k : ℕ) : Set ((Fin k → Bool) → Bool) :=
  {f | f = (fun _ => false) ∨ f = (fun _ => true) ∨ ∃ i : Fin k, f = (fun x => x i)}

private def cgRun {k : ℕ} (L : List BinaryGate) (x : Fin k → Bool) : List Bool :=
  (BinaryCircuit.mk L 0).wires (List.ofFn x)

private theorem cg_append {k : ℕ} (L : List BinaryGate) (b : BinaryGate) (x : Fin k → Bool) :
    cgRun (L ++ [b]) x =
      cgRun L x ++ [b.op ((cgRun L x).getD b.left false) ((cgRun L x).getD b.right false)] := by
  simp [cgRun, BinaryCircuit.wires, List.foldl_append]

private theorem cg_length {k : ℕ} (L : List BinaryGate) (x : Fin k → Bool) :
    (cgRun L x).length = k + L.length := by
  induction L using List.reverseRecOn with
  | nil => simp [cgRun, BinaryCircuit.wires]
  | append_singleton L b ih => simp [cg_append, ih, Nat.add_assoc]

private def cgReal {k : ℕ} (L : List BinaryGate) (S : Set ((Fin k → Bool) → Bool)) : Prop :=
  ∀ f ∈ S, ∃ i < k + L.length, ∀ x, (cgRun L x).getD i false = f x

private theorem cg_push {k : ℕ} {L : List BinaryGate} {S : Set ((Fin k → Bool) → Bool)}
    (h : cgReal L S) (b : BinaryGate) (f : (Fin k → Bool) → Bool)
    (hf : ∀ x, b.op ((cgRun L x).getD b.left false) ((cgRun L x).getD b.right false) = f x) :
    cgReal (L ++ [b]) (insert f S) := by
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg
  · refine ⟨k + L.length, by simp, ?_⟩
    intro x
    rw [cg_append, List.getD_append_right _ _ _ _ (by rw [cg_length]), cg_length, Nat.sub_self]
    exact hf x
  · obtain ⟨i, hi, he⟩ := h g hg
    refine ⟨i, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    intro x
    rw [cg_append, List.getD_append _ _ _ _ (by rwa [cg_length])]
    exact he x

private theorem cg_extend {k n : ℕ} {S T : Set ((Fin k → Bool) → Bool)} (h : Grow S T n)
    {L : List BinaryGate} (hl : cgReal L S) :
    ∃ M : List BinaryGate, M.length ≤ L.length + n ∧ cgReal M T := by
  induction h generalizing L with
  | refl => exact ⟨L, le_rfl, hl⟩
  | @gate S f g op hf hg =>
    obtain ⟨i, _, hi⟩ := hl f hf
    obtain ⟨j, _, hj⟩ := hl g hg
    refine ⟨L ++ [⟨op,i,j⟩], by simp, cg_push hl ⟨op,i,j⟩ _ ?_⟩
    intro x
    exact congrArg₂ op (hi x) (hj x)
  | trans _ _ ih ik =>
    obtain ⟨M, hm, hM⟩ := ih hl
    obtain ⟨N, hn, hN⟩ := ik hM
    exact ⟨N, by omega, hN⟩
  | weaken _ hle ih =>
    obtain ⟨M, hm, hM⟩ := ih hl
    exact ⟨M, by omega, hM⟩

theorem compileGrow {k n : ℕ} {S} {f} (h : Grow (inputsM k) S n) (hf : f ∈ S) :
    PEqualNP.MetaComplexity.HasBinarySize k f (n+2) := by
  let V : Set ((Fin k → Bool) → Bool) := {g | ∃ i : Fin k, g = (fun x => x i)}
  have hv : cgReal [] V := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i.val, i.isLt, ?_⟩
    intro x
    change (List.ofFn x).getD i.val false = x i
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  let t : BinaryGate := ⟨fun _ _ => true, 0, 0⟩
  let u : BinaryGate := ⟨fun _ _ => false, 0, 0⟩
  have ht := cg_push hv t (fun _ => true) (fun _ => rfl)
  have hu := cg_push ht u (fun _ => false) (fun _ => rfl)
  have hbase : cgReal [t,u] (inputsM k) := by
    intro g hg
    apply hu
    rcases hg with hg | hg | hg
    · exact Or.inl hg
    · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr hg)
  obtain ⟨M, hm, hM⟩ := cg_extend h hbase
  obtain ⟨i, _, hi⟩ := hM f hf
  refine ⟨⟨M,i⟩, ?_, hi⟩
  change M.length ≤ n+2
  simpa [Nat.add_comm] using hm

theorem Grow.gather {X I : Type} [Fintype I] {S : Set (X → Bool)} {N : ℕ}
    (f : I → X → Bool) (h : ∀ i, ∀ T, S ⊆ T → ∃ U, Grow T U N ∧ f i ∈ U) :
    ∃ U, Grow S U (Fintype.card I * N) ∧ ∀ i, f i ∈ U := by
  classical
  have aux (s : Finset I) : ∃ U, Grow S U (s.card * N) ∧ ∀ i ∈ s, f i ∈ U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨S, by simpa using Grow.refl S, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨T, hT, ht⟩ := ih
      obtain ⟨U, hU, hu⟩ := h i T hT.subset
      refine ⟨U, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
        exact hT.trans hU
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hu
        exact hU.subset (ht j hj)
  simpa using aux Finset.univ

end MomentMatch

namespace MomentMatch

def addr {k : ℕ} (x : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if x i then 2^i.val else 0

private theorem addr_succ {k : ℕ} (x : Fin (k+1) → Bool) :
    addr x = (if x 0 then 1 else 0) + 2 * addr (fun i : Fin k => x i.succ) := by
  unfold addr
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', mul_ite, mul_zero]

theorem addr_lt {k : ℕ} (x : Fin k → Bool) : addr x < 2^k := by
  induction k with
  | zero => simp [addr]
  | succ k ih =>
    have h := ih (fun i => x i.succ)
    rw [addr_succ, pow_succ']
    split <;> omega

theorem addr_injective {k : ℕ} : Function.Injective (@addr k) := by
  induction k with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro x y h
    rw [addr_succ, addr_succ] at h
    have h0 : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy] at h ⊢ <;> omega
    rw [h0] at h
    have ht : (fun i : Fin k => x i.succ) = (fun i : Fin k => y i.succ) := ih (by omega)
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

@[instance_reducible] def addrOrder {k : ℕ} (A : Finset (Fin k → Bool)) : LinearOrder (↥A) :=
  LinearOrder.lift' (fun x : ↥A => addr x.val) (fun _ _ h => Subtype.ext (addr_injective h))

private theorem addrCompare {k : ℕ} (T : Set ((Fin k → Bool) → Bool))
    (ht : inputsM k ⊆ T) (c : ℕ) :
    ∃ U, Grow T U (8 * (k+1) * (k+1)) ∧ (fun x => decide (c ≤ addr x)) ∈ U := by
  have hfalse : (fun _ => false) ∈ T := ht (Or.inl rfl)
  have htrue : (fun _ => true) ∈ T := ht (Or.inr (Or.inl rfl))
  obtain ⟨U, hu, hg⟩ := threshold hfalse htrue (fun (i : Fin k) x => x i)
    (fun i => ht (Or.inr (Or.inr ⟨i, rfl⟩))) (fun i => 2^i.val) k c
  rw [Fintype.card_fin] at hu
  refine ⟨U, hu, ?_⟩
  change (fun x => decide (c ≤ addr x % 2^k)) ∈ U at hg
  simpa only [fun x => Nat.mod_eq_of_lt (addr_lt x)] using hg

theorem addressGate {k : ℕ} (A : Finset (Fin k → Bool)) (i : ↥A)
    (T : Set ((Fin k → Bool) → Bool)) (ht : inputsM k ⊆ T) :
    letI : LinearOrder (↥A) := addrOrder A
    letI : LT (↥A) := (addrOrder A).toLT
    letI : DecidableLT (↥A) := (addrOrder A).toDecidableLT
    ∃ U, Grow T U (20 * (k+2)^2) ∧
      (∃ g ∈ U, ∀ j : ↥A, g j.val = decide (i < j)) ∧
      (∃ g ∈ U, ∀ j : ↥A, g j.val = decide (j = i)) := by
  let : LinearOrder (↥A) := addrOrder A
  obtain ⟨U, hu, hge⟩ := addrCompare T ht (addr i.val)
  obtain ⟨V, hv, hgt⟩ := addrCompare U (ht.trans hu.subset) (addr i.val + 1)
  have hw := Grow.gate (fun a b => a && !b) (hv.subset hge) hgt
  refine ⟨_, ((hu.trans hv).trans hw).weaken ?_, ⟨_, hw.subset hgt, ?_⟩, ⟨_, Set.mem_insert _ _, ?_⟩⟩
  · nlinarith [Nat.zero_le (k*k)]
  · intro j
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Nat.lt_iff_add_one_le.symm
  · intro j
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Subtype.ext (addr_injective (by omega))
    · rintro rfl
      omega

end MomentMatch

namespace MomentMatch

/-- Replay a construction with additional wires already available. -/
theorem Grow.replay {X : Type} {S T U : Set (X → Bool)} {n : ℕ}
    (h : Grow S U n) (ht : S ⊆ T) : ∃ V, Grow T V n ∧ U ⊆ V := by
  induction h generalizing T with
  | refl => exact ⟨T, Grow.refl T, ht⟩
  | gate op hf hg => exact ⟨_, Grow.gate op (ht hf) (ht hg), Set.insert_subset_insert ht⟩
  | trans _ _ ih ik =>
    obtain ⟨V, g, hv⟩ := ih ht
    obtain ⟨W, t, hw⟩ := ik hv
    exact ⟨W, g.trans t, hw⟩
  | weaken _ hle ih =>
    obtain ⟨V, g, hv⟩ := ih ht
    exact ⟨V, g.weaken hle, hv⟩

private theorem majorityCount {L : ℕ} (f : Bool) (v : Fin L → Bool)
    (hm : 0 < ∑ j, (if f = v j then (1 : ℝ) else -1)) :
    decide (L / 2 + 1 ≤ (∑ j, if v j then 1 else 0) % 2^(L+1)) = f := by
  let n : ℕ := ∑ j, if v j then 1 else 0
  have hn : n ≤ L := by
    calc
      _ ≤ ∑ _j : Fin L, (1 : ℕ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split <;> omega
      _ = L := by simp
  have hs : (∑ j, (if f = v j then (1 : ℝ) else -1)) =
      if f then (n : ℝ) * 2 - L else (L : ℝ) - n * 2 := by
    have h₁ : (L : ℝ) = ∑ _j : Fin L, (1 : ℝ) := by simp
    have h₂ : (n : ℝ) * 2 = ∑ j, (if v j then (2 : ℝ) else 0) := by
      unfold n
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases v j <;> norm_num
    rw [h₁, h₂]
    cases f <;> simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.sum_sub_distrib] <;>
      refine Finset.sum_congr rfl fun j _ => ?_ <;> cases v j <;> norm_num
  rw [hs] at hm
  change decide (L / 2 + 1 ≤ n % 2^(L+1)) = f
  have hn' : n < 2^(L+1) := lt_trans (Nat.lt_succ_of_le hn) Nat.lt_two_pow_self
  rw [Nat.mod_eq_of_lt hn']
  cases f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sub_pos] at hm
    have hsmall : n * 2 < L := by exact_mod_cast hm
    exact decide_eq_false (by omega)
  | true =>
    simp only [↓reduceIte, sub_pos] at hm
    have hlarge : L < n * 2 := by exact_mod_cast hm
    exact decide_eq_true (by omega)

/-- Compose votes that are constrained only on the embedded sample. -/
theorem majority {X ι : Type} {S : Set (X → Bool)} (emb : ι → X) (f : ι → Bool)
    {L N : ℕ} (hfalse : (fun _ => false) ∈ S) (htrue : (fun _ => true) ∈ S)
    (b : Fin L → ι → Bool)
    (h : ∀ j, ∀ T, S ⊆ T → ∃ U, Grow T U N ∧ ∃ g ∈ U, ∀ i, g (emb i) = b j i)
    (hm : ∀ i, 0 < ∑ j, (if f i = b j i then (1 : ℝ) else -1)) :
    ∃ U, Grow S U (L * N + 8 * (L+1) * (L+2)) ∧ ∃ g ∈ U, ∀ i, g (emb i) = f i := by
  have fixed (j : Fin L) : ∃ g : X → Bool, (∀ i, g (emb i) = b j i) ∧
      ∀ T, S ⊆ T → ∃ U, Grow T U N ∧ g ∈ U := by
    obtain ⟨V, hg, g, hmem, he⟩ := h j S Set.Subset.rfl
    refine ⟨g, he, fun T ht => ?_⟩
    obtain ⟨U, hu, hsub⟩ := hg.replay ht
    exact ⟨U, hu, hsub hmem⟩
  choose g he hg using fixed
  obtain ⟨T, gt, ht⟩ := Grow.gather g hg
  obtain ⟨U, gu, hu⟩ := threshold (gt.subset hfalse) (gt.subset htrue) g ht (fun _ => 1)
    (L + 1) (L / 2 + 1)
  refine ⟨U, ?_, _, hu, fun i => ?_⟩
  · simpa only [Fintype.card_fin] using gt.trans gu
  · simp_rw [fun j => he j i]
    exact majorityCount (f i) (fun j => b j i) (hm i)

end MomentMatch

namespace MomentMatch
open Finset

abbrev Features (k : ℕ) := { S : Finset (Fin k) // S.card ≤ Nat.clog 2 k }

def monomial {k : ℕ} (S : Finset (Fin k)) (x : Fin k → Bool) : Bool :=
  decide (∀ i ∈ S, x i = true)

def feature {k : ℕ} (x : Fin k → Bool) (s : Features k) : ZMod (2^(k+1)) :=
  if monomial s.val x then 1 else 0

def voteCost (k D : ℕ) : ℕ := 20*(k+2)^2 + D*k + 8*(D+1)*(k+2) + 2

theorem monoGrow {k : ℕ} (S : Finset (Fin k)) (T : Set ((Fin k → Bool) → Bool))
    (ht : inputsM k ⊆ T) : ∃ U, Grow T U S.card ∧ monomial S ∈ U := by
  induction S using Finset.induction_on with
  | empty =>
    have he : monomial (∅ : Finset (Fin k)) = fun _ => true := by ext; simp [monomial]
    rw [he, card_empty]
    exact ⟨T, Grow.refl T, ht (.inr (.inl rfl))⟩
  | @insert i S hi ih =>
    obtain ⟨U,hu,hm⟩ := ih
    have hx : (fun x : Fin k → Bool => x i) ∈ U := hu.subset (ht (.inr (.inr ⟨i,rfl⟩)))
    have he : monomial (insert i S) = fun x => x i && monomial S x := by
      ext x
      simp [monomial]
    rw [he, card_insert_of_notMem hi]
    exact ⟨_, hu.trans (Grow.gate (· && ·) hx hm), Set.mem_insert _ _⟩

theorem residueGate {k : ℕ} (θ : Features k → ZMod (2^(k+1))) (c : ℕ)
    (T : Set ((Fin k → Bool) → Bool)) (ht : inputsM k ⊆ T) :
    ∃ U, Grow T U (countM k*k + 8*(countM k+1)*(k+2)) ∧
      (fun x => decide (c ≤ (∑ a, θ a * feature x a).val)) ∈ U := by
  let b (a : Features k) := monomial a.val
  have hg (a : Features k) (V) (hv : T ⊆ V) : ∃ U, Grow V U k ∧ b a ∈ U := by
    obtain ⟨U,hu,hm⟩ := monoGrow a.val V (ht.trans hv)
    exact ⟨U,hu.weaken (card_finset_fin_le _),hm⟩
  obtain ⟨V,hv,hb⟩ := Grow.gather b hg
  have hfalse : (fun _ => false) ∈ V := hv.subset (ht (.inl rfl))
  have htrue : (fun _ => true) ∈ V := hv.subset (ht (.inr (.inl rfl)))
  obtain ⟨U,hu,he⟩ := threshold hfalse htrue b hb (fun i => (θ i).val) (k+1) c
  refine ⟨U,hv.trans hu,?_⟩
  have eq (x : Fin k → Bool) :
      (∑ i, θ i * feature x i).val =
        (∑ i, if b i x then (θ i).val else 0) % 2^(k+1) := by
    rw [← ZMod.val_natCast]
    congr 1
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : monomial i.val x = true <;> simp [feature,b,hi]
  simp_rw [eq]
  exact he

theorem voteGrow {k : ℕ} (A : Finset (Fin k → Bool)) (b : ↥A → Bool)
    (T : Set ((Fin k → Bool) → Bool)) (ht : inputsM k ⊆ T) :
    letI : LinearOrder (↥A) := addrOrder A
    voteM (fun j : ↥A => feature j.val) b →
    ∃ U, Grow T U (voteCost k (countM k)) ∧ ∃ g ∈ U, ∀ j : ↥A, g j.val = b j := by
  let : LinearOrder (↥A) := addrOrder A
  let : LT (↥A) := (addrOrder A).toLT
  let : DecidableLT (↥A) := (addrOrder A).toDecidableLT
  have ha (t : ↥A → Bool) (ht' : atomM (fun j : ↥A => feature j.val) t) :
      ∃ U, Grow T U (voteCost k (countM k) - 1) ∧ ∃ g ∈ U, ∀ j : ↥A, g j.val = t j := by
    rcases ht' with rfl | ⟨i,rfl⟩ | ⟨i,θ,c,rfl⟩
    · exact ⟨T, (Grow.refl T).weaken (Nat.zero_le _), _, ht (.inr (.inl rfl)), fun _ => rfl⟩
    · obtain ⟨U,hu,_,⟨g,hg,he⟩⟩ := addressGate A i T ht
      refine ⟨U, hu.weaken (by unfold voteCost; omega), g, hg, ?_⟩
      intro j
      rw [he]
      simp
    · obtain ⟨U,hu,⟨g,hg,he⟩,_⟩ := addressGate A i T ht
      obtain ⟨V,hv,hr⟩ := residueGate θ c U (ht.trans hu.subset)
      have h := Grow.gate (· && ·) (hv.subset hg) hr
      refine ⟨_, ((hu.trans hv).trans h).weaken (by unfold voteCost; omega),
        _, Set.mem_insert _ _, ?_⟩
      intro j
      rw [he]
      simp
  intro hb
  rcases hb with hb | ⟨t,ht',rfl⟩
  · obtain ⟨U,hu,h⟩ := ha b hb
    exact ⟨U, hu.weaken (Nat.sub_le _ _), h⟩
  · obtain ⟨U,hu,g,hg,h⟩ := ha t ht'
    refine ⟨_, (hu.trans (Grow.gate (fun a _ => !a) hg hg)).weaken (by unfold voteCost; omega),
      _, Set.mem_insert _ _, ?_⟩
    intro j
    rw [h]

theorem gateBudget (k D : ℕ) :
    roundsM k D * voteCost k D + 8 * (roundsM k D + 1) * (roundsM k D + 2) + 2 ≤
      costM k D := by
  unfold costM voteCost
  generalize roundsM k D = L
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

end MomentMatch

namespace MomentMatch
open Finset PEqualNP.MetaComplexity

/-- The lexicographic representative has the same *integer* counts.
Our modulus exceeds the size of the entire cube. -/
private theorem recoverM (k : ℕ) (A : Finset (Fin k → Bool))
    (hsize : A.card ≤ 2^k) (u z : (Fin k → Bool) → Bool)
    (he : (∑ j : ↥A with u j.val = true, feature j.val) =
          (∑ j : ↥A with z j.val = true, feature j.val))
    (S : Finset (Fin k)) (hs : S.card ≤ Nat.clog 2 k) :
    (∑ x ∈ A, if u x = true ∧ (∀ i ∈ S, x i = true) then (1 : ℕ) else 0) =
    (∑ x ∈ A, if z x = true ∧ (∀ i ∈ S, x i = true) then (1 : ℕ) else 0) := by
  let n (g : (Fin k → Bool) → Bool) :=
    ∑ x ∈ A, if g x = true ∧ (∀ i ∈ S, x i = true) then (1 : ℕ) else 0
  have small (g) : n g < 2^(k+1) := by
    unfold n
    rw [sum_boole, Nat.cast_id]
    exact lt_of_le_of_lt ((card_filter_le A _).trans hsize) (by
      rw [pow_succ]; have := Nat.two_pow_pos k; omega)
  have hcast (g : (Fin k → Bool) → Bool) : (n g : ZMod (2^(k+1))) =
      (∑ j : ↥A with g j.val = true, feature j.val) ⟨S,hs⟩ := by
    unfold n
    rw [← sum_attach, ← univ_eq_attach, Nat.cast_sum, Finset.sum_apply, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hg : g j.val = true <;> simp [feature, monomial, hg]
  exact ((ZMod.natCast_eq_natCast_iff (n u) (n z) (2^(k+1))).mp
    (by rw [hcast, hcast, he])).eq_of_lt_of_lt (small u) (small z)

/-- One binary circuit realizes every requested count on the given subset.
No hypothesis on the complexity of membership in A is used. -/
theorem matchM (k : ℕ) (A : Finset (Fin k → Bool)) (z : (Fin k → Bool) → Bool) :
    ∃ u : (Fin k → Bool) → Bool,
    HasBinarySize k u (costM k (countM k)) ∧
    ∀ S : Finset (Fin k), S.card ≤ Nat.clog 2 k →
    (∑ x ∈ A, if u x = true ∧ (∀ i ∈ S, x i = true) then (1 : ℕ) else 0) =
    (∑ x ∈ A, if z x = true ∧ (∀ i ∈ S, x i = true) then (1 : ℕ) else 0) := by
  let : LinearOrder (↥A) := addrOrder A
  have hsize : A.card ≤ 2^k := by simpa [Fintype.card_fun] using A.card_le_univ
  obtain ⟨f,b,he,hb,hm⟩ := learnM k (by simpa using hsize : Fintype.card (↥A) ≤ 2^k)
    (fun j : ↥A => feature j.val) (fun j => z j.val)
  obtain ⟨U,hU,g,hg,hfg⟩ := majority (S := inputsM k) (N := voteCost k (countM k))
    (fun j : ↥A => j.val) f (.inl rfl) (.inr (.inl rfl)) b
    (fun t T ht => voteGrow A (b t) T ht (hb t)) hm
  obtain ⟨C,hC,hgC⟩ := compileGrow hU hg
  refine ⟨g,⟨C,hC.trans (gateBudget k (countM k)),hgC⟩,?_⟩
  apply recoverM k A hsize
  simp_rw [hfg]
  exact he

end MomentMatch

namespace MomentMatch

private noncomputable def buCode {k d : ℕ}
    (S : {S : Finset (Fin k) // S.card ≤ d}) (i : Fin d) : Option (Fin k) :=
  if h : i.val < Fintype.card S.val then
    some (((Fintype.equivFin S.val).symm ⟨i.val,h⟩).val)
  else none

private theorem buMem {k d : ℕ} (S : {S : Finset (Fin k) // S.card ≤ d}) (x : Fin k) :
    x ∈ S.val ↔ ∃ i : Fin d, buCode S i = some x := by
  constructor
  · intro hx
    let y : S.val := ⟨x,hx⟩
    let j := (Fintype.equivFin S.val) y
    have hsize : Fintype.card S.val ≤ d := by simpa using S.property
    refine ⟨⟨j.val,j.isLt.trans_le hsize⟩,?_⟩
    unfold buCode
    rw [dite_eq_left j.isLt]
    change some (((Fintype.equivFin S.val).symm ((Fintype.equivFin S.val) y)).val) = some x
    rw [Equiv.symm_apply_apply]
  · rintro ⟨i,hi⟩
    unfold buCode at hi
    split at hi
    · next h =>
      rw [← Option.some.inj hi]
      exact ((Fintype.equivFin S.val).symm ⟨i.val,h⟩).property
    · contradiction

private theorem buCount (k : ℕ) : countM k ≤ (k+1)^(Nat.clog 2 k) := by
  have hin : Function.Injective (@buCode k (Nat.clog 2 k)) := by
    intro S T he
    apply Subtype.ext
    ext x
    rw [buMem S x,buMem T x,he]
  simpa [countM] using Fintype.card_le_of_injective _ hin

theorem quadraticGrowthM (m : ℕ) (hm : 20 ≤ m) : 41*(m+2)^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.pow_succ 2 m]
    nlinarith

private theorem buLog (k : ℕ) (hk : 2^20+1 ≤ k) : 41*(Nat.clog 2 k + 1)^2 ≤ k := by
  have ht : 20 < Nat.clog 2 k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hk
  have he := quadraticGrowthM (Nat.clog 2 k - 1) (by omega)
  rw [show Nat.clog 2 k - 1 + 2 = Nat.clog 2 k + 1 by omega] at he
  exact he.trans (Nat.pow_pred_clog_lt_self 2 (x := k) (by omega)).le

private theorem buMul {x y B i j : ℕ} (hx : x ≤ B^i) (hy : y ≤ B^j) :
    x*y ≤ B^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hx hy

private theorem buPow {x B i : ℕ} (hx : x ≤ B^i) (j : ℕ) : x^j ≤ B^(i*j) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left hx j

private theorem buPlus {x y B i : ℕ} (hB : 2 ≤ B) (hx : x ≤ B^i) (hy : y ≤ B^i) :
    x+y ≤ B^(i+1) := by
  rw [Nat.pow_succ]
  have := Nat.mul_le_mul_left (B^i) hB
  omega

private theorem buSucc {x B i : ℕ} (hB : 2 ≤ B) (hx : x ≤ B^i) :
    x+1 ≤ B^(i+1) :=
  buPlus hB hx (Nat.pow_pos (by omega))

private theorem buWork (k D B : ℕ) (hk : k+2 ≤ B) (hD : D+1 ≤ B) (hB : 1000 ≤ B) :
    costM k D ≤ B^38 := by
  have lin (x : ℕ) (hx : x ≤ B) : x ≤ B^1 := by simpa using hx
  have hk1 := lin (k+1) (by omega)
  have hd := lin (D+1) hD
  have h100 := lin 100 (by omega)
  have hs : scaleM k D ≤ B^3 := buMul (buMul h100 hd) hk1
  have hr : roundsM k D ≤ B^16 :=
    buMul (buMul (lin 4 (by omega)) hk1) (buPow (buMul (lin 1000 hB) (buPow hs 2)) 2)
  have hr' : roundsM k D + 1 ≤ B^17 := buSucc (by omega) hr
  exact buMul (buMul (buMul h100 (buPow hr' 2)) hd) (buPow (lin _ hk) 2)

theorem costBoundsM (k : ℕ) (hk0 : 1000 ≤ k) :
    let d := Nat.clog 2 k
    let B := 2^((d+1)^2)
    k+2 ≤ B ∧ k^(d+1) ≤ B ∧ costM k (countM k) ≤ B^38 := by
  let d := Nat.clog 2 k
  let R := 2^(d+1)
  let B := 2^((d+1)^2)
  have hR : k+2 ≤ R := by
    have h : k ≤ 2^d := Nat.le_pow_clog (by decide : 1 < 2) k
    unfold R
    rw [Nat.pow_succ]
    omega
  have hb : B = R^(d+1) := by unfold B R; rw [pow_two,Nat.pow_mul]
  have hkB : k+2 ≤ B := by
    rw [hb]
    have he := Nat.pow_le_pow_right (show 0 < R by omega) (show 1 ≤ d+1 by omega)
    rw [Nat.pow_one] at he
    exact hR.trans he
  have hB : 1000 ≤ B := by omega
  have hd : countM k + 1 ≤ B := by
    rw [hb]
    exact buSucc (by omega) ((buCount k).trans (Nat.pow_le_pow_left (by omega) d))
  have hkpow : k^(d+1) ≤ B := by
    rw [hb]
    exact Nat.pow_le_pow_left (by omega) _
  exact ⟨hkB,hkpow,buWork k (countM k) B hkB hd hB⟩

theorem budget : ∃ K : ℕ, ∀ k ≥ K,
    costM k (countM k) ≤ 2^k / (64*k) - k^(8*(Nat.clog 2 k+1)) := by
  refine ⟨2^20+1, ?_⟩
  intro k hk
  let d := Nat.clog 2 k
  let B := 2^((d+1)^2)
  have hk0 : 1000 ≤ k := le_trans (by decide : 1000 ≤ 2^20+1) hk
  obtain ⟨hkB, hkpow, hc⟩ := costBoundsM k hk0
  have hB : 1000 ≤ B := hk0.trans ((Nat.le_add_right k 2).trans hkB)
  have hm : k^(8*(d+1)) ≤ B^38 := by
    rw [Nat.mul_comm 8, Nat.pow_mul]
    exact (Nat.pow_le_pow_left hkpow 8).trans
      (Nat.pow_le_pow_right (show 0 < B by omega) (by decide))
  have hf : 64*k ≤ B^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul ((by decide : 64 ≤ 1000).trans hB) ((Nat.le_add_right k 2).trans hkB)
  apply Nat.le_sub_of_add_le
  apply (Nat.le_div_iff_mul_le (show 0 < 64*k by omega)).mpr
  calc
    (costM k (countM k) + k^(8*(d+1))) * (64*k) ≤ B^41 :=
      buMul (buPlus (show 2 ≤ B by omega) hc hm) hf
    _ = 2^((d+1)^2*41) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by
      rw [Nat.mul_comm]
      exact buLog k hk)

end MomentMatch

namespace MomentMatch

private theorem seHalf (n d : ℕ) (hd : 2*(20+4*n) < d) :
    38*(d+1)^2*n ≤ 2^(d-1) := by
  let m := (d-1)/2
  have hm : 20+4*n ≤ m := by unfold m; omega
  have hs : (d+1)^2 ≤ 4*(m+2)^2 := by
    calc
      (d+1)^2 ≤ (2*(m+2))^2 := Nat.pow_le_pow_left (by unfold m; omega) _
      _ = 4*(m+2)^2 := by ring
  have hmn : m < 2^m := Nat.lt_pow_self (by decide : 1 < 2)
  calc
    38*(d+1)^2*n ≤ 41*(4*(m+2)^2)*n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul (by decide) hs)
    _ = (41*(m+2)^2)*(4*n) := by ring
    _ ≤ 2^m * 2^m := Nat.mul_le_mul (quadraticGrowthM m (by omega)) (by omega)
    _ = 2^(m+m) := (Nat.pow_add _ _ _).symm
    _ ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide) (by unfold m; omega)

theorem subexp : ∀ n : ℕ, ∃ K : ℕ, ∀ k ≥ K, costM k (countM k) ^ n ≤ 2^k := by
  intro n
  refine ⟨2^(2*(20+4*n))+1,?_⟩
  intro k hk
  let d := Nat.clog 2 k
  have hp : (2:ℕ)^20 ≤ 2^(2*(20+4*n)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk0 : 1000 ≤ k := by omega
  have hd : 2*(20+4*n) < d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hk
  have he : 38*(d+1)^2*n ≤ k :=
    (seHalf n d hd).trans (Nat.pow_pred_clog_lt_self 2 (x := k) (by omega)).le
  calc
    costM k (countM k) ^ n ≤ ((2^((d+1)^2))^38)^n :=
      Nat.pow_le_pow_left (costBoundsM k hk0).2.2 n
    _ = 2^(38*(d+1)^2*n) := by
      rw [Nat.pow_mul 2 (38*(d+1)^2) n, Nat.mul_comm 38, Nat.pow_mul 2 ((d+1)^2) 38]
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) he

end MomentMatch

namespace MomentMatch

/-- A single subexponential circuit matches the counts of an arbitrary table
on an arbitrary subset, simultaneously for every low-degree conjunction. -/
theorem simultaneous :
    ∃ r : ℕ → ℕ, (∀ n : ℕ, ∃ K : ℕ, ∀ k ≥ K, r k ^ n ≤ 2^k) ∧
    ∀ (k : ℕ) (A : Finset (Fin k → Bool)) (z : (Fin k → Bool) → Bool),
    ∃ u : (Fin k → Bool) → Bool, PEqualNP.MetaComplexity.HasBinarySize k u (r k) ∧
    ∀ S : Finset (Fin k), S.card ≤ Nat.clog 2 k →
    (∑ x ∈ A, if u x = true ∧ (∀ i ∈ S, x i = true) then (1 : ℕ) else 0) =
    (∑ x ∈ A, if z x = true ∧ (∀ i ∈ S, x i = true) then (1 : ℕ) else 0) := by
  exact ⟨fun k => costM k (countM k), subexp, matchM⟩

end MomentMatch

end OG.S4b3c8fdf96a199c981509f3f07ea38ed_aux

theorem OG.S4b3c8fdf96a199c981509f3f07ea38ed : ∃ K : ℕ, ∀ k ≥ K, ∀ z : ((Fin k → Bool) → Bool), z (fun _ => false) = true → let poly : ((Fin k → Bool) → ℤ) → Prop := fun p => ∃ a : Finset (Fin k) → ℤ, ∀ x, p x = Finset.univ.sum (fun S : Finset (Fin k) => if S.card ≤ Nat.clog 2 k ∧ (∀ i ∈ S, x i = true) then a S else 0)
let sep : ((Fin k → Bool) → ℤ) → Prop := fun p => poly p ∧ (∃ x, p x ≠ 0) ∧ ∀ x, p x ≠ 0 → z x = decide (0 < p x)
¬ (∃ p : ((Fin k → Bool) → ℤ), sep p) →
(∃ μ : (Fin k → Bool) → ℤ, (∀ x, 0 < μ x) ∧ ∀ p, poly p →
  (∑ x, μ x * (if z x then p x else -p x)) = 0) →
¬ PEqualNP.MetaComplexity.HasBinarySize k z (2^k / (64*k)) →
let d := Nat.clog 2 k
let H : ℤ := 2 * ((2^(k-((d+1)^3+2*d+9)) : ℕ) : ℤ)
let bias := fun S : Finset (Fin k) => ∑ x : Fin k → Bool,
  if (∀ i ∈ S, x i = true) then (if z x then (1:ℤ) else -1) else 0
H < bias ∅ →
∃ w : ((Fin k → Bool) → Bool), PEqualNP.MetaComplexity.HasBinarySize k w (2^k / (64*k)) ∧ ∀ S : Finset (Fin k), S.card ≤ Nat.clog 2 k → (Finset.univ.sum (fun x : Fin k → Bool => if w x = true ∧ ∀ i ∈ S, x i = true then (1 : ℕ) else 0)) = (Finset.univ.sum (fun x : Fin k → Bool => if z x = true ∧ ∀ i ∈ S, x i = true then (1 : ℕ) else 0)) := by
  obtain ⟨K, hK⟩ := OG.S4b3c8fdf96a199c981509f3f07ea38ed_aux.MomentMatch.budget
  refine ⟨K, fun k hk z _hz _sep _mu _hard _bias => ?_⟩
  obtain ⟨w, ⟨C, hC, hEval⟩, hMom⟩ := OG.S4b3c8fdf96a199c981509f3f07ea38ed_aux.MomentMatch.matchM k Finset.univ z
  exact ⟨w, ⟨C, hC.trans ((hK k hk).trans (Nat.sub_le _ _)), hEval⟩, hMom⟩
