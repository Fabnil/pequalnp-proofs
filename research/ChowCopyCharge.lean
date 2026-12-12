import Mathlib

open scoped BigOperators

namespace ChowCopyCharge

/-- The all-small event in a genuinely independent finite product contributes
at least half of the product probability under the stated one-copy budget. -/
theorem finite_independent_small_sum {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] (q : X → ℝ) (s b : ℝ) (m : ℕ)
    (hm : (m : ℝ) * s ≤ b)
    (hbudget : (m : ℝ) * (1 -
      ((Finset.univ.filter (fun x : X => |q x| ≤ s)).card : ℝ) /
        (Fintype.card X : ℝ)) ≤ 1 / 2) :
    1 / 2 ≤ ((Finset.univ.filter (fun u : Fin m → X => |∑ i, q (u i)| ≤ b)).card : ℝ) /
      (Fintype.card X : ℝ) ^ m := by
  classical
  let G := Finset.univ.filter (fun x : X => |q x| ≤ s)
  let good := Fintype.piFinset (fun _ : Fin m => G)
  have hsub : good ⊆ Finset.univ.filter (fun u : Fin m → X => |∑ i, q (u i)| ≤ b) := by
    intro u hu
    have hgood (i : Fin m) : |q (u i)| ≤ s :=
      (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hu) i)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      calc
        _ ≤ ∑ i : Fin m, |q (u i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (m : ℝ) * s := by
          simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ)
            (fun i _ => hgood i))
        _ ≤ b := hm⟩
  have hcard : good.card = G.card ^ m := by
    simp [good]
  let N : ℝ := Fintype.card X
  let u : ℝ := (G.card : ℝ) / N
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := X)
  have hbudget' : (m : ℝ) * (1-u) ≤ 1/2 := hbudget
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hbin := one_add_mul_le_pow (a := u-1) (show -2 ≤ u-1 by linarith) m
  calc
    1/2 ≤ 1 + (m : ℝ)*(u-1) := by linarith
    _ ≤ u ^ m := by simpa using hbin
    _ = (good.card : ℝ) / N ^ m := by simp [u, div_pow, hcard]
    _ ≤ _ := by gcongr

/-- Squaring the small-ball estimate converts the independent-copy lower
bound and the copy budget into a linear charge against the exceptional mass. -/
theorem rank_charge {δ m r j C : ℝ} (d : ℕ) (hδ : 0 ≤ δ)
    (hm : 0 < m) (hr : 0 < r) (hj : 0 ≤ j)
    (hcopy : 1 / 4 ≤ m * δ)
    (hsmall : 1 / 2 ≤ C * (2 : ℝ) ^ d * Real.sqrt (j / (m * r))) :
    r ≤ 16 * C^2 * (4 : ℝ)^d * j * δ := by
  have hmr : 0 < m * r := mul_pos hm hr
  have hsq := pow_le_pow_left₀ (show 0 ≤ (1/2 : ℝ) by norm_num) hsmall 2
  simp only [mul_pow, Real.sq_sqrt (div_nonneg hj hmr.le)] at hsq
  have hpow : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hpow] at hsq
  have hmul : (m*r)/4 ≤ C^2 * (4 : ℝ)^d * j := by
    rw [← mul_div_assoc] at hsq
    have h := (le_div_iff₀ hmr).mp hsq
    linarith
  have h1 := mul_le_mul_of_nonneg_right hmul hδ
  have h2 := mul_le_mul_of_nonneg_right hcopy hr.le
  nlinarith only [h1, h2]

end ChowCopyCharge
