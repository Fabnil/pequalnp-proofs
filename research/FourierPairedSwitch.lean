import Mathlib

open Finset

namespace FourierPairedSwitch

private noncomputable def e (x : ZMod 3) : ℂ :=
  if x = 0 then 1
  else if x = 1 then ⟨-1 / 2, Real.sqrt 3 / 2⟩ else ⟨-1 / 2, -Real.sqrt 3 / 2⟩

private lemma e_zero : e 0 = 1 := by simp [e]

private lemma trit_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 :=
  (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) x

private lemma e_one : e 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  simp [e, show (1 : ZMod 3) ≠ 0 by decide]

private lemma e_two : e 2 = ⟨-1 / 2, -Real.sqrt 3 / 2⟩ := by
  simp [e, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]

private lemma trit_add11 : (1 : ZMod 3) + 1 = 2 := by decide
private lemma trit_add12 : (1 : ZMod 3) + 2 = 0 := by decide
private lemma trit_add21 : (2 : ZMod 3) + 1 = 0 := by decide
private lemma trit_add22 : (2 : ZMod 3) + 2 = 1 := by decide

private lemma e_add (x y : ZMod 3) : e (x + y) = e x * e y := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rcases trit_cases x with rfl | rfl | rfl <;>
    rcases trit_cases y with rfl | rfl | rfl <;>
    simp [trit_add11, trit_add12, trit_add21, trit_add22, e_zero, e_one, e_two] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im] <;> nlinarith

private lemma e_norm (x : ZMod 3) : ‖e x‖ = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  rcases trit_cases x with rfl | rfl | rfl <;> norm_num [e_zero, e_one, e_two] <;> nlinarith

private lemma trit_mul22 : (2 : ZMod 3) * 2 = 1 := by decide
private lemma e_three : e (3 : ZMod 3) = 1 := e_zero
private lemma e_four : e (4 : ZMod 3) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := e_one

private lemma sum_e_mul (x : ZMod 3) :
    (∑ y : ZMod 3, e (y * x)) = if x = 0 then 3 else 0 := by
  change (∑ y : Fin 3, e ((show ZMod 3 from y) * x)) = _
  rw [Fin.sum_univ_three]
  change e (0 * x) + e (1 * x) + e (2 * x) = _
  rcases trit_cases x with rfl | rfl | rfl <;>
    apply Complex.ext <;>
    norm_num [trit_mul22, e_zero, e_one, e_two, e_four, Complex.add_re, Complex.add_im,
      show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide] <;> ring

/-- The nine values of the weighted two-bit Fourier factor. -/
private theorem local_bound (x y : ZMod 3) :
    ‖1 + e x + e y - (2 / 3 : ℂ) * e x * e y‖ ≤ (7 / 3 : ℝ) := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7 / 3)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  rw [mul_assoc, ← e_add]
  rcases trit_cases x with rfl | rfl | rfl <;> rcases trit_cases y with rfl | rfl | rfl <;>
    norm_num [trit_add11, trit_add12, trit_add21, trit_add22, e_zero, e_one, e_two, e_three, e_four,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im, Complex.normSq] <;>
    nlinarith [sq_nonneg (Real.sqrt 3), congrArg (fun s : ℝ => s ^ 2) h]

private theorem weighted_local_bound (x y : ZMod 3) :
    ‖2 + e x + e y - e x * e y‖ ≤ (3 : ℝ) := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, ← e_add]
  rcases trit_cases x with rfl | rfl | rfl <;> rcases trit_cases y with rfl | rfl | rfl <;>
    norm_num [trit_add11, trit_add12, trit_add21, trit_add22, e_zero, e_one, e_two, e_three, e_four,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> nlinarith

private lemma e_sum {ι : Type*} (s : Finset ι) (a : ι → ZMod 3) :
    e (∑ i ∈ s, a i) = ∏ i ∈ s, e (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert i s hi ih => simp [hi, ih, e_add]

private def dot {r : ℕ} (v w : Fin r → ZMod 3) : ZMod 3 := ∑ j, v j * w j

private lemma dot_add {r : ℕ} (v y z : Fin r → ZMod 3) :
    dot v (y + z) = dot v y + dot v z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_sum {r : ℕ} {ι : Type*} (s : Finset ι) (v : Fin r → ZMod 3)
    (a : ι → Fin r → ZMod 3) : dot v (∑ i ∈ s, a i) = ∑ i ∈ s, dot v (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert i s hi ih => simp [hi, ih, dot_add]

private lemma orthogonality {r : ℕ} (v : Fin r → ZMod 3) :
    (∑ y : Fin r → ZMod 3, e (dot y v)) = if v = 0 then (3 : ℂ) ^ r else 0 := by
  classical
  simp_rw [dot, e_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => ZMod 3) (fun j y => e (y * v j))]
  simp_rw [sum_e_mul]
  split_ifs with hv
  · simp [hv]
  · have nonzero : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨j, hj⟩ := nonzero
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private def localValue {r : ℕ} (a b : Fin r → ZMod 3) (p : Bool × Bool) :
    Fin r → ZMod 3 := (if p.1 then a else 0) + (if p.2 then b else 0)

private noncomputable def localWeight (empty both : ℂ) (p : Bool × Bool) : ℂ :=
  if p = (true, true) then both else if p = (false, false) then empty else 1

private lemma local_sum {r : ℕ} (ν a b : Fin r → ZMod 3) (empty both : ℂ) :
    (∑ p : Bool × Bool, localWeight empty both p * e (dot ν (localValue a b p))) =
      empty + e (dot ν a) + e (dot ν b) + both * e (dot ν a) * e (dot ν b) := by
  rw [Fintype.sum_prod_type]
  have hzero : dot ν 0 = 0 := by simp [dot]
  simp [localWeight, localValue, hzero, dot_add, e_add, e_zero]
  ring

/-- The ordinary Boolean trace of an affine system in the paired-coordinate model. -/
def fibre {m r : ℕ} (a b : Fin m → Fin r → ZMod 3) (v : Fin r → ZMod 3) :
    Finset (Fin m → Bool × Bool) :=
  univ.filter (fun x => (∑ i, localValue (a i) (b i) (x i)) = v)

private theorem fibre_mass_le {m r : ℕ} (a b : Fin m → Fin r → ZMod 3) (v : Fin r → ZMod 3)
    (empty both : ℂ) (limit : ℝ)
    (hf : ∀ s t : ZMod 3, ‖empty + e s + e t + both * e s * e t‖ ≤ limit) :
    ‖∑ x ∈ fibre a b v, ∏ i, localWeight empty both (x i)‖ ≤ limit ^ m := by
  classical
  let code (x : Fin m → Bool × Bool) := ∑ i, localValue (a i) (b i) (x i)
  let weight (x : Fin m → Bool × Bool) := ∏ i, localWeight empty both (x i)
  have count :
      (∑ x ∈ fibre a b v, weight x) * (3 : ℂ) ^ r =
        ∑ x, weight x * ∑ ν : Fin r → ZMod 3, e (dot ν (code x - v)) := by
    simp_rw [orthogonality, sub_eq_zero]
    rw [Finset.sum_mul, fibre, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    change (if code x = v then weight x * (3 : ℂ) ^ r else 0) =
      weight x * if code x = v then (3 : ℂ) ^ r else 0
    by_cases hx : code x = v <;> simp [hx]
  have factor (ν : Fin r → ZMod 3) :
      (∑ x, weight x * e (dot ν (code x - v))) =
        e (dot ν (-v)) * ∏ i, ∑ p,
          localWeight empty both p * e (dot ν (localValue (a i) (b i) p)) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [sub_eq_add_neg, dot_add, e_add, weight, code, dot_sum, e_sum,
      Finset.prod_mul_distrib]
    ring
  simp_rw [Finset.mul_sum] at count
  rw [Finset.sum_comm] at count
  simp_rw [factor] at count
  have bound :
      ‖∑ ν : Fin r → ZMod 3,
        e (dot ν (-v)) * ∏ i, ∑ p,
          localWeight empty both p * e (dot ν (localValue (a i) (b i) p))‖
        ≤ (3 : ℝ) ^ r * limit ^ m := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ν : Fin r → ZMod 3, limit ^ m := by
        apply Finset.sum_le_sum
        intro ν _
        simp_rw [norm_mul, norm_prod, e_norm, one_mul, local_sum]
        calc
          _ ≤ ∏ _i : Fin m, limit := by
            gcongr with i hi
            exact hf _ _
          _ = _ := by simp
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  rw [← count, norm_mul, norm_pow, Complex.norm_ofNat] at bound
  exact (mul_le_mul_iff_left₀ (show (0 : ℝ) < (3 : ℝ) ^ r by positivity)).mp
    (by simpa only [mul_comm] using bound)

/-- A ternary affine fibre that excludes double occupancy has at most `(7 / 3) ^ m` points. -/
theorem fibre_card_le {m r : ℕ} (a b : Fin m → Fin r → ZMod 3) (v : Fin r → ZMod 3)
    (sound : ∀ x ∈ fibre a b v, ∀ j, x j ≠ (true, true)) :
    ((fibre a b v).card : ℝ) ≤ (7 / 3) ^ m := by
  have constant (x) (hx : x ∈ fibre a b v) :
      (∏ i : Fin m, localWeight 1 (-(2 / 3)) (x i)) = 1 := by
    simp [localWeight, sound x hx]
  have count : (∑ x ∈ fibre a b v, ∏ i : Fin m, localWeight 1 (-(2 / 3)) (x i)) =
      ((fibre a b v).card : ℂ) := by
    rw [Finset.sum_congr rfl constant]
    simp
  have bound := fibre_mass_le a b v 1 (-(2 / 3)) (7 / 3)
    (fun s t => by simpa only [neg_mul, sub_eq_add_neg] using local_bound s t)
  simpa only [count, Complex.norm_natCast] using bound

/-- Boolean points with at most one selected variable in every pair. -/
def goodPoints (m : ℕ) : Finset (Fin m → Bool × Bool) :=
  Fintype.piFinset fun _ => ({(false, false), (false, true), (true, false)} : Finset _)

private lemma mem_goodPoints {m : ℕ} (x : Fin m → Bool × Bool) :
    x ∈ goodPoints m ↔ ∀ j, x j ≠ (true, true) := by
  rw [goodPoints, Fintype.mem_piFinset]
  have localCases : ∀ p : Bool × Bool,
      p ∈ ({(false, false), (false, true), (true, false)} : Finset _) ↔
        p ≠ (true, true) := by decide
  simp_rw [localCases]

private lemma goodPoints_card (m : ℕ) : (goodPoints m).card = 3 ^ m := by
  rw [goodPoints, Fintype.card_piFinset_const]
  rfl

private def goodMassLocal (p : Bool × Bool) : ℕ := if p = (false, false) then 2 else 1

def goodMass {m : ℕ} (x : Fin m → Bool × Bool) : ℕ := ∏ i, goodMassLocal (x i)

/-- For the legal weights (2,1,1), the mass of a sound Boolean trace is at most `3^m`. -/
theorem fibre_good_mass_le {m r : ℕ} (a b : Fin m → Fin r → ZMod 3) (v : Fin r → ZMod 3)
    (sound : ∀ x ∈ fibre a b v, ∀ j, x j ≠ (true, true)) :
    ∑ x ∈ fibre a b v, goodMass x ≤ 3 ^ m := by
  have bound := fibre_mass_le a b v 2 (-1) 3
    (fun s t => by simpa only [neg_mul, one_mul, sub_eq_add_neg] using weighted_local_bound s t)
  have mass (x) (hx : x ∈ fibre a b v) :
      (∏ i : Fin m, localWeight 2 (-1) (x i)) = (goodMass x : ℂ) := by
    rw [goodMass, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [localWeight, goodMassLocal, sound x hx i]
  have count : (∑ x ∈ fibre a b v, ∏ i : Fin m, localWeight 2 (-1) (x i)) =
      ((∑ x ∈ fibre a b v, goodMass x : ℕ) : ℂ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl mass
  rw [count, Complex.norm_natCast] at bound
  exact_mod_cast bound

private lemma goodPoints_mass (m : ℕ) : ∑ x ∈ goodPoints m, goodMass x = 4 ^ m := by
  classical
  let w (p : Bool × Bool) : ℕ := if p = (true, true) then 0 else goodMassLocal p
  have w_sum : ∑ p, w p = 4 := by decide
  calc
    _ = ∑ x : Fin m → Bool × Bool, if x ∈ goodPoints m then goodMass x else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ x : Fin m → Bool × Bool, ∏ i, w (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ goodPoints m
      · simp [hx, goodMass, w, (mem_goodPoints x).mp hx]
      · obtain ⟨i, hi⟩ : ∃ j, x j = (true, true) := by
          by_contra! h
          exact hx ((mem_goodPoints x).mpr h)
        rw [ite_eq_right hx, Finset.prod_eq_zero (mem_univ i)]
        simp [w, hi]
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool × Bool) (fun _ p => w p)]
      simp [w_sum]

/-- A sound cover of all good points has at least `(9 / 7) ^ m` pieces.
Each piece may use its own number of affine equations. -/
theorem cover_card_ge {m : ℕ} {ι : Type*} [Fintype ι] (r : ι → ℕ)
    (a b : (i : ι) → Fin m → Fin (r i) → ZMod 3)
    (v : (i : ι) → Fin (r i) → ZMod 3)
    (sound : ∀ i x, x ∈ fibre (a i) (b i) (v i) → ∀ j, x j ≠ (true, true))
    (cover : ∀ x, (∀ j, x j ≠ (true, true)) → ∃ i, x ∈ fibre (a i) (b i) (v i)) :
    (9 / 7 : ℝ) ^ m ≤ Fintype.card ι := by
  classical
  let P (i : ι) := fibre (a i) (b i) (v i)
  have included : goodPoints m ⊆ univ.biUnion P := by
    intro x hx
    obtain ⟨i, hi⟩ := cover x ((mem_goodPoints x).mp hx)
    exact Finset.mem_biUnion.mpr ⟨i, mem_univ i, hi⟩
  have count : (3 : ℝ) ^ m ≤ ∑ i, ((P i).card : ℝ) := by
    have hc := (Finset.card_le_card included).trans (Finset.card_biUnion_le (s := univ) (t := P))
    rw [goodPoints_card] at hc
    exact_mod_cast hc
  have estimate : (3 : ℝ) ^ m ≤ Fintype.card ι * (7 / 3 : ℝ) ^ m := calc
    _ ≤ ∑ i, ((P i).card : ℝ) := count
    _ ≤ ∑ _i : ι, (7 / 3 : ℝ) ^ m := Finset.sum_le_sum fun i _ => fibre_card_le _ _ _ (sound i)
    _ = _ := by simp [nsmul_eq_mul]
  rw [show (9 / 7 : ℝ) = 3 / (7 / 3) by norm_num, div_pow]
  exact (div_le_iff₀ (by positivity)).2 estimate

/-- Every sound affine cover has at least `(4/3)^m` pieces, by the legal weights (2,1,1). -/
theorem weighted_cover_card_ge {m : ℕ} {ι : Type*} [Fintype ι] (r : ι → ℕ)
    (a b : (i : ι) → Fin m → Fin (r i) → ZMod 3)
    (v : (i : ι) → Fin (r i) → ZMod 3)
    (sound : ∀ i x, x ∈ fibre (a i) (b i) (v i) → ∀ j, x j ≠ (true, true))
    (cover : ∀ x, (∀ j, x j ≠ (true, true)) → ∃ i, x ∈ fibre (a i) (b i) (v i)) :
    (4 / 3 : ℝ) ^ m ≤ Fintype.card ι := by
  classical
  let P (i : ι) := fibre (a i) (b i) (v i)
  have estimate : 4 ^ m ≤ Fintype.card ι * 3 ^ m := calc
    _ = ∑ x ∈ goodPoints m, goodMass x := (goodPoints_mass m).symm
    _ = ∑ x : Fin m → Bool × Bool, if x ∈ goodPoints m then goodMass x else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ x : Fin m → Bool × Bool, ∑ i, if x ∈ P i then goodMass x else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ goodPoints m
      · obtain ⟨i, hi⟩ := cover x ((mem_goodPoints x).mp hx)
        have hPi : x ∈ P i := hi
        calc
          _ = (if x ∈ P i then goodMass x else 0) := by simp [hx, hPi]
          _ ≤ _ := Finset.single_le_sum (f := fun j : ι => if x ∈ P j then goodMass x else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ i)
      · simp [hx]
    _ = ∑ i, ∑ x ∈ P i, goodMass x := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ _i : ι, 3 ^ m := Finset.sum_le_sum fun i _ => fibre_good_mass_le _ _ _ (sound i)
    _ = _ := by simp
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).2
  exact_mod_cast estimate

namespace AffineHullCounterexample

private def a : Fin 4 → Fin 3 → ZMod 3 :=
  ![![1, 0, 0], ![0, 0, 1], ![0, 2, 1], ![0, 2, 1]]

private def b : Fin 4 → Fin 3 → ZMod 3 :=
  ![![0, 1, 0], ![1, 0, 0], ![1, 2, 2], ![2, 2, 2]]

private def v : Fin 3 → ZMod 3 := ![0, 2, 2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sound_size_seven :
    (fibre a b v).card = 7 ∧
      ∀ x ∈ fibre a b v, ∀ j, x j ≠ (true, true) := by
  decide

private def point : Fin 6 → Fin 4 → Bool × Bool :=
  ![![(false, false), (false, true), (false, false), (false, true)],
    ![(false, false), (true, false), (false, false), (true, false)],
    ![(false, false), (true, false), (true, false), (false, false)],
    ![(false, true), (false, false), (true, false), (true, false)],
    ![(false, true), (true, false), (false, true), (false, true)],
    ![(true, false), (false, false), (false, false), (false, true)]]

private def bit (x : Fin 4 → Bool × Bool) (j : Fin 5) : ZMod 3 :=
  let p := x ⟨j.val / 2, by omega⟩
  if (if j.val % 2 = 0 then p.1 else p.2) then 1 else 0

private def minor : Matrix (Fin 5) (Fin 5) (ZMod 3) := fun i j =>
  bit (point i.succ) j - bit (point 0) j

private def explicitMinor : Matrix (Fin 5) (Fin 5) (ZMod 3) :=
  !![0, 0, 1, 2, 0;
     0, 0, 1, 2, 1;
     0, 1, 0, 2, 1;
     0, 1, 1, 2, 0;
     1, 0, 0, 2, 0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem independent_differences :
    (∀ i, point i ∈ fibre a b v) ∧ minor.det = 2 := by
  constructor
  · decide
  · have same : minor = explicitMinor := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    rw [same, explicitMinor]
    norm_num [Matrix.det_succ_row_zero, Matrix.det_fin_two, Matrix.submatrix_apply,
      Fin.sum_univ_succ]
    decide

end AffineHullCounterexample

end FourierPairedSwitch
