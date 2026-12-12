import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

namespace PEqualNP.Research.FiniteRevealEntropy

open scoped BigOperators

/-- A finite reveal tree. At a branch only the listed labels are allowed. The other continuation
values are irrelevant. For a fixed-order accepted set, use its trie and let each accepting
leaf stand for one complete accepted input. -/
inductive RevealTree (A : Type*) where
  | leaf : RevealTree A
  | branch (choices : Finset A) (next : A → RevealTree A) : RevealTree A

variable {A : Type*}

/-- Sum of the product-law weights of the leaves. -/
noncomputable def mass (weight : A → ℝ) (tree : RevealTree A) : ℝ :=
  tree.rec (motive := fun _ => ℝ) 1 (fun choices _ below =>
    ∑ a ∈ choices, weight a * below a)

/-- Sum of leaf weight times total log loss along that leaf, before normalizing by `mass`.
The loss of a branch whose allowed mass is `Z` is `-Real.log Z`. -/
noncomputable def lossMass (weight : A → ℝ) (tree : RevealTree A) : ℝ :=
  tree.rec (motive := fun _ => ℝ) 0 (fun choices next below =>
    ∑ a ∈ choices, weight a * (below a - mass weight (next a) *
      Real.log (∑ v ∈ choices, weight v)))

theorem mass_nonneg (weight : A → ℝ) (nonnegative : ∀ a, 0 ≤ weight a)
    (tree : RevealTree A) : 0 ≤ mass weight tree := by
  induction tree with
  | leaf => exact zero_le_one
  | branch choices next ih =>
      change 0 ≤ ∑ a ∈ choices, weight a * mass weight (next a)
      exact Finset.sum_nonneg fun a _ => mul_nonneg (nonnegative a) (ih a)

/-- A finite log-sum estimate for one reveal step with arbitrary nonnegative weights. -/
theorem branch_log_loss_bound (choices : Finset A) (weight child : A → ℝ)
    (nonnegativeW : ∀ a ∈ choices, 0 ≤ weight a)
    (nonnegativeC : ∀ a ∈ choices, 0 ≤ child a) :
    let Z := ∑ a ∈ choices, weight a
    let M := ∑ a ∈ choices, weight a * child a
    (∑ a ∈ choices, weight a *
      (-(child a * Real.log (child a)) - child a * Real.log Z)) ≤ -(M * Real.log M) := by
  classical
  let Z := ∑ a ∈ choices, weight a
  let M := ∑ a ∈ choices, weight a * child a
  change (∑ a ∈ choices, weight a *
    (-(child a * Real.log (child a)) - child a * Real.log Z)) ≤ -(M * Real.log M)
  have Znonnegative : 0 ≤ Z := Finset.sum_nonneg nonnegativeW
  by_cases hZ : Z = 0
  · have weightZero (a : A) (ha : a ∈ choices) : weight a = 0 := by
      exact le_antisymm ((Finset.single_le_sum nonnegativeW ha).trans_eq hZ) (nonnegativeW a ha)
    have massZero : M = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [weightZero a ha, zero_mul]
    rw [massZero]
    have allZero : (∑ a ∈ choices, weight a *
        (-(child a * Real.log (child a)) - child a * Real.log Z)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [weightZero a ha, zero_mul]
    simp [allZero]
  have Zpositive := lt_of_le_of_ne Znonnegative (Ne.symm hZ)
  have normalized : ∑ a ∈ choices, weight a / Z = 1 := by
    rw [← Finset.sum_div]
    exact div_self hZ
  have normalize (f : A → ℝ) : ∑ a ∈ choices, (weight a / Z) * f a =
      (∑ a ∈ choices, weight a * f a) / Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have jensen := Real.convexOn_mul_log.map_sum_le (t := choices)
    (w := fun a => weight a / Z) (p := child)
    (fun a ha => div_nonneg (nonnegativeW a ha) Znonnegative) normalized
    (fun a ha => nonnegativeC a ha)
  simp only [smul_eq_mul, normalize] at jensen
  have entropy : M * Real.log (M / Z) ≤
      ∑ a ∈ choices, weight a * (child a * Real.log (child a)) := by
    calc
      _ = (M / Z * Real.log (M / Z)) * Z := by
        field_simp [hZ]
      _ ≤ _ := (le_div_iff₀ Zpositive).mp jensen
  have splitLog : M * Real.log (M / Z) = M * Real.log M - M * Real.log Z := by
    by_cases hM : M = 0
    · simp [hM]
    · rw [Real.log_div hM hZ]
      ring
  rw [splitLog] at entropy
  calc
    _ = -(∑ a ∈ choices, weight a * (child a * Real.log (child a))) - M * Real.log Z := by
      rw [show M = ∑ a ∈ choices, weight a * child a from rfl, Finset.sum_mul,
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ _ := by linarith only [entropy]

/-- The finite reveal-counting inequality, in unnormalized form. -/
theorem log_loss_mass_le (weight : A → ℝ) (nonnegative : ∀ a, 0 ≤ weight a)
    (tree : RevealTree A) :
    lossMass weight tree ≤ -(mass weight tree * Real.log (mass weight tree)) := by
  induction tree with
  | leaf => change (0 : ℝ) ≤ -(1 * Real.log 1); simp
  | branch choices next ih =>
      change (∑ a ∈ choices, weight a * (lossMass weight (next a) -
          mass weight (next a) * Real.log (∑ v ∈ choices, weight v))) ≤ _
      calc
        _ ≤ ∑ a ∈ choices, weight a * (-(mass weight (next a) *
            Real.log (mass weight (next a))) - mass weight (next a) *
              Real.log (∑ v ∈ choices, weight v)) := by
          apply Finset.sum_le_sum
          intro a _
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right (ih a) _) (nonnegative a)
        _ ≤ _ := branch_log_loss_bound choices weight (fun a => mass weight (next a))
          (fun a _ => nonnegative a) (fun a _ => mass_nonneg weight nonnegative (next a))

/-- For positive accepted mass, the expected log loss under the conditional product law
is at most minus the logarithm of the accepted mass. -/
theorem average_log_loss_le (weight : A → ℝ) (nonnegative : ∀ a, 0 ≤ weight a)
    (tree : RevealTree A) (positive : 0 < mass weight tree) :
    lossMass weight tree / mass weight tree ≤ -Real.log (mass weight tree) := by
  apply (div_le_iff₀ positive).mpr
  calc
    _ ≤ -(mass weight tree * Real.log (mass weight tree)) := log_loss_mass_le weight nonnegative tree
    _ = _ := by ring

end PEqualNP.Research.FiniteRevealEntropy

#print axioms PEqualNP.Research.FiniteRevealEntropy.branch_log_loss_bound
#print axioms PEqualNP.Research.FiniteRevealEntropy.log_loss_mass_le
#print axioms PEqualNP.Research.FiniteRevealEntropy.average_log_loss_le
