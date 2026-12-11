import Mathlib

namespace PEqualNP.Research.AdaptiveSeparatorTail

/-- A common median for the two marginals leaves at most half the product mass
    in the two same-side strict branches. -/
theorem comparison_continuation_le_half (leftA leftB rightA rightB : ℝ)
    (hlA : 0 ≤ leftA) (hlB : 0 ≤ leftB) (hrA : 0 ≤ rightA) (hrB : 0 ≤ rightB)
    (hleft : leftA + leftB ≤ 1) (hright : rightA + rightB ≤ 1) :
    leftA * leftB + rightA * rightB ≤ 1 / 2 := by
  have hquarter (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 1) :
      4 * a * b ≤ 1 := by
    have hproduct := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1 + a + b by positivity)
    nlinarith [sq_nonneg (a - b)]
  linarith [hquarter leftA leftB hlA hlB hleft, hquarter rightA rightB hrA hrB hright]

def histories : ℕ → List Bool → List (List Bool)
  | 0, path => [path]
  | n + 1, path =>
    histories n (path ++ [false]) ++ histories n (path ++ [true])

private theorem step_bound (m no yes δ θ : ℝ) (hsplit : no + yes = m)
    (hyes : δ * m ≤ yes) (hθ : θ ≤ 1) :
    no + θ * yes ≤ (1 - δ + δ * θ) * m := by
  have h := mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hyes)
  nlinarith

private theorem weighted_from (mass : List Bool → ℝ) (δ θ : ℝ)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hsplit : ∀ path, mass (path ++ [false]) + mass (path ++ [true]) = mass path)
    (hyes : ∀ path, δ * mass path ≤ mass (path ++ [true])) :
    ∀ n path,
      ((histories n path).map (fun p => θ ^ p.count true * mass p)).sum ≤
        (1 - δ + δ * θ) ^ n * θ ^ path.count true * mass path := by
  have hfactor : 0 ≤ 1 - δ + δ * θ :=
    add_nonneg (sub_nonneg.mpr hδ₁) (mul_nonneg hδ₀ hθ₀)
  intro n
  induction n with
  | zero =>
    intro path
    simp [histories]
  | succ n ih =>
    intro path
    simp only [histories, List.map_append, List.sum_append]
    calc
      _ ≤ (1 - δ + δ * θ) ^ n * θ ^ (path ++ [false]).count true * mass (path ++ [false]) +
            (1 - δ + δ * θ) ^ n * θ ^ (path ++ [true]).count true * mass (path ++ [true]) :=
        add_le_add (ih _) (ih _)
      _ = (1 - δ + δ * θ) ^ n * θ ^ path.count true *
            (mass (path ++ [false]) + θ * mass (path ++ [true])) := by
        simp [pow_succ]
        ring
      _ ≤ (1 - δ + δ * θ) ^ n * θ ^ path.count true * ((1 - δ + δ * θ) * mass path) :=
        mul_le_mul_of_nonneg_left
          (step_bound _ _ _ _ _ (hsplit path) (hyes path) hθ₁)
          (mul_nonneg (pow_nonneg hfactor _) (pow_nonneg hθ₀ _))
      _ = _ := by rw [pow_succ]; ring

private theorem list_sum_le {α : Type*} (xs : List α) (f g : α → ℝ)
    (hle : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hle x (by simp)) (ih fun y hy => hle y (by simp [hy]))

private theorem list_sum_mul {α : Type*} (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map f).sum * c = (xs.map (fun x => f x * c)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

/-- A lower bound on the conditional success probability suffices even when
    the outcome of each trial depends on the entire history. -/
theorem weighted_tail (n a : ℕ) (mass : List Bool → ℝ) (δ θ : ℝ)
    (hmass : ∀ path, 0 ≤ mass path) (hroot : mass [] = 1)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hsplit : ∀ path, mass (path ++ [false]) + mass (path ++ [true]) = mass path)
    (hyes : ∀ path, δ * mass path ≤ mass (path ++ [true])) :
    (((histories n []).map (fun p => if p.count true ≤ a then mass p else 0)).sum) ≤
      (1 - δ + δ * θ) ^ n / θ ^ a := by
  have hw := weighted_from mass δ θ hδ₀ hδ₁ hθ₀.le hθ₁ hsplit hyes n []
  simp only [List.count_nil, pow_zero, mul_one, hroot] at hw
  rw [le_div_iff₀ (pow_pos hθ₀ _)]
  rw [list_sum_mul]
  refine le_trans (list_sum_le _ _ _ fun p _ => ?_) hw
  by_cases hp : p.count true ≤ a
  · simp only [hp, ite_true]
    have hpow : θ ^ a ≤ θ ^ p.count true := pow_le_pow_of_le_one hθ₀.le hθ₁ hp
    calc
      _ = θ ^ a * mass p := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (hmass p)
  · simp only [hp, ite_false, zero_mul]
    exact mul_nonneg (pow_nonneg hθ₀.le _) (hmass p)

#print axioms comparison_continuation_le_half
#print axioms weighted_tail

end PEqualNP.Research.AdaptiveSeparatorTail
