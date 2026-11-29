import NewtonFlow
import Mathlib.Analysis.Convex.Combination

namespace PEqualNP.ResolutionCover.NewtonFlow

open scoped Pointwise BigOperators

variable {V : Type} {s : Nat}

private noncomputable def edgeUse (C : Circuit V s) (z : Flow s) (p g : Fin s) : ℝ :=
  (if C.leftChild p = some g then leftUse z p else 0) +
  (if C.rightChild p = some g then rightUse z p else 0)

private theorem leftEdge_nonnegative (C : Circuit V s) {z : Flow s}
    (nonnegative : ∀ i, 0 ≤ z i) (p g : Fin s) :
    0 ≤ (if C.leftChild p = some g then leftUse z p else 0) := by
  split
  · exact nonnegative (p,1)
  · rfl

private theorem rightEdge_nonnegative (C : Circuit V s) {z : Flow s}
    (nonnegative : ∀ i, 0 ≤ z i) (p g : Fin s) :
    0 ≤ (if C.rightChild p = some g then rightUse z p else 0) := by
  split
  · exact nonnegative (p,2)
  · rfl

private theorem edgeUse_nonnegative (C : Circuit V s) {z : Flow s}
    (nonnegative : ∀ i, 0 ≤ z i) (p g : Fin s) : 0 ≤ edgeUse C z p g :=
  add_nonneg (leftEdge_nonnegative C nonnegative p g) (rightEdge_nonnegative C nonnegative p g)

private theorem impulse_nonnegative (root g : Fin s) : 0 ≤ impulse root g := by
  unfold impulse
  split <;> norm_num

private theorem edgeUse_le_use (C : Circuit V s) {root : Fin s} {z : Flow s}
    (valid : Feasible C root z) (p g : Fin s) : edgeUse C z p g ≤ use z g := by
  calc
    _ ≤ incoming C z g := Finset.single_le_sum
      (f := fun p => edgeUse C z p g) (fun q _ => edgeUse_nonnegative C valid.1 q g)
      (Finset.mem_univ p)
    _ ≤ _ := by
      rw [valid.2.2 g]
      exact le_add_of_nonneg_left (impulse_nonnegative root g)

private theorem left_le_use (C : Circuit V s) {root : Fin s} {z : Flow s}
    (valid : Feasible C root z) {p g : Fin s} (same : C.leftChild p = some g) :
    leftUse z p ≤ use z g := by
  apply le_trans _ (edgeUse_le_use C valid p g)
  rw [edgeUse,ite_eq_left same]
  exact le_add_of_nonneg_right (rightEdge_nonnegative C valid.1 p g)

private theorem right_le_use (C : Circuit V s) {root : Fin s} {z : Flow s}
    (valid : Feasible C root z) {p g : Fin s} (same : C.rightChild p = some g) :
    rightUse z p ≤ use z g := by
  apply le_trans _ (edgeUse_le_use C valid p g)
  rw [edgeUse,ite_eq_left same]
  exact le_add_of_nonneg_left (leftEdge_nonnegative C valid.1 p g)

private theorem root_use_pos (C : Circuit V s) {root : Fin s} {z : Flow s}
    (valid : Feasible C root z) : 0 < use z root := by
  rw [valid.2.2 root,impulse,ite_eq_left rfl]
  exact zero_lt_one.trans_le (le_add_of_nonneg_right
    (Finset.sum_nonneg fun p _ => edgeUse_nonnegative C valid.1 p root))

private noncomputable def average (C : Circuit V s) (z : Flow s) (g : Fin s) : V → ℝ :=
  match C.gates g with
  | .zero => 0
  | .monomial a => Circuit.exponent a
  | .add l r => (leftUse z g / use z g) • average C z (child g l) +
      (rightUse z g / use z g) • average C z (child g r)
  | .mul l r => average C z (child g l) + average C z (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem average_mem (C : Circuit V s) (root : Fin s) (z : Flow s)
    (valid : Feasible C root z) (g : Fin s) (positive : 0 < use z g) :
    average C z g ∈ C.newton g := by
  rw [average]
  cases step : C.gates g with
  | zero =>
    have eq : use z g = 0 ∧ leftUse z g = 0 ∧ rightUse z g = 0 := by
      simpa only [gateEquations,step] using valid.2.1 g
    exact (positive.ne' eq.1).elim
  | monomial a =>
    apply subset_convexHull ℝ _
    exact ⟨a,by simp [Circuit.monomials,step],rfl⟩
  | add l r =>
    have support : C.monomials g = C.monomials (child g l) ∪ C.monomials (child g r) := by
      rw [Circuit.monomials,step]
    have keepL : C.newton (child g l) ⊆ C.newton g := by
      apply convexHull_mono
      apply Set.image_mono
      rw [support]
      exact Set.subset_union_left
    have keepR : C.newton (child g r) ⊆ C.newton g := by
      apply convexHull_mono
      apply Set.image_mono
      rw [support]
      exact Set.subset_union_right
    have rates : leftUse z g + rightUse z g = use z g := by
      simpa only [gateEquations,step] using valid.2.1 g
    have leL : leftUse z g ≤ use z (child g l) :=
      left_le_use C valid (by simp [Circuit.leftChild,step])
    have leR : rightUse z g ≤ use z (child g r) :=
      right_le_use C valid (by simp [Circuit.rightChild,step])
    by_cases noL : leftUse z g = 0
    · have fullR : rightUse z g = use z g := by linarith
      have posR : 0 < use z (child g r) := by linarith
      have memR := average_mem C root z valid (child g r) posR
      simpa [noL,fullR,div_self positive.ne'] using keepR memR
    · by_cases noR : rightUse z g = 0
      · have fullL : leftUse z g = use z g := by linarith
        have posL : 0 < use z (child g l) := by linarith
        have memL := average_mem C root z valid (child g l) posL
        simpa [noR,fullL,div_self positive.ne'] using keepL memL
      · have nonnegL : 0 ≤ leftUse z g := valid.1 (g,1)
        have nonnegR : 0 ≤ rightUse z g := valid.1 (g,2)
        have posL := (lt_of_le_of_ne nonnegL (Ne.symm noL)).trans_le leL
        have posR := (lt_of_le_of_ne nonnegR (Ne.symm noR)).trans_le leR
        have memL := average_mem C root z valid (child g l) posL
        have memR := average_mem C root z valid (child g r) posR
        exact (convex_convexHull ℝ _) (keepL memL) (keepR memR)
          (div_nonneg nonnegL positive.le) (div_nonneg nonnegR positive.le) (by
            rw [← add_div,rates,div_self positive.ne'])
  | mul l r =>
    have support : C.monomials g = C.monomials (child g l) + C.monomials (child g r) := by
      rw [Circuit.monomials,step]
    have rates : leftUse z g = use z g ∧ rightUse z g = use z g := by
      simpa only [gateEquations,step] using valid.2.1 g
    have leL : leftUse z g ≤ use z (child g l) :=
      left_le_use C valid (by simp [Circuit.leftChild,step])
    have leR : rightUse z g ≤ use z (child g r) :=
      right_le_use C valid (by simp [Circuit.rightChild,step])
    have posL : 0 < use z (child g l) := positive.trans_le (rates.1 ▸ leL)
    have posR : 0 < use z (child g r) := positive.trans_le (rates.2 ▸ leR)
    have memL := average_mem C root z valid (child g l) posL
    have memR := average_mem C root z valid (child g r) posR
    let L := Circuit.exponent '' C.monomials (child g l)
    let R := Circuit.exponent '' C.monomials (child g r)
    have inside : L + R ⊆ Circuit.exponent '' C.monomials g := by
      rintro _ ⟨x,⟨a,ha,rfl⟩,y,⟨b,hb,rfl⟩,rfl⟩
      refine ⟨a+b,?_,exponent_add _ _⟩
      rw [support]
      exact Set.add_mem_add ha hb
    have sum_mem : average C z (child g l) + average C z (child g r) ∈ convexHull ℝ (L+R) := by
      rw [convexHull_add]
      exact Set.add_mem_add memL memR
    exact convexHull_mono inside sum_mem
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private noncomputable def branchPoint (C : Circuit V s) (z : Flow s) (x : Fin s → V → ℝ)
    (g : Fin s) : V → ℝ :=
  leftUse z g • (C.leftChild g).elim 0 x + rightUse z g • (C.rightChild g).elim 0 x

private theorem weighted_average (C : Circuit V s) (root : Fin s) (z : Flow s)
    (valid : Feasible C root z) (g : Fin s) :
    use z g • average C z g = use z g • C.leafExponent g + branchPoint C z (average C z) g := by
  rw [average]
  cases step : C.gates g with
  | zero => simp [Circuit.leafExponent,Circuit.leftChild,Circuit.rightChild,branchPoint,step]
  | monomial _ => simp [Circuit.leafExponent,Circuit.leftChild,Circuit.rightChild,branchPoint,step]
  | add l r =>
    have rates : leftUse z g + rightUse z g = use z g := by
      simpa only [gateEquations,step] using valid.2.1 g
    simp only [Circuit.leafExponent,Circuit.leftChild,Circuit.rightChild,branchPoint,step,
      smul_zero,zero_add,Option.elim]
    by_cases zero : use z g = 0
    · have nonnegL : 0 ≤ leftUse z g := valid.1 (g,1)
      have nonnegR : 0 ≤ rightUse z g := valid.1 (g,2)
      have noL : leftUse z g = 0 := by linarith
      have noR : rightUse z g = 0 := by linarith
      simp [zero,noL,noR]
    · have cancel (a : ℝ) : use z g * (a / use z g) = a := by
        rw [mul_comm,div_mul_cancel₀ _ zero]
      rw [smul_add,smul_smul,smul_smul,cancel,cancel]
  | mul l r =>
    have rates : leftUse z g = use z g ∧ rightUse z g = use z g := by
      simpa only [gateEquations,step] using valid.2.1 g
    simp [Circuit.leafExponent,Circuit.leftChild,Circuit.rightChild,branchPoint,step,
      rates.1,rates.2,smul_add]

private theorem use_option_sum (o : Option (Fin s)) (w : ℝ) (x : Fin s → V → ℝ) :
    (∑ g : Fin s, (if o = some g then w else 0) • x g) = w • o.elim 0 x := by
  cases o with
  | none => simp
  | some j =>
    rw [Finset.sum_eq_single j]
    · simp
    · intro g _ different
      simp [Ne.symm different]
    · simp

private theorem branch_sum (C : Circuit V s) (z : Flow s) (x : Fin s → V → ℝ) :
    (∑ g : Fin s, incoming C z g • x g) = ∑ p : Fin s, branchPoint C z x p := by
  simp only [incoming,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [add_smul,Finset.sum_add_distrib,use_option_sum,branchPoint]

private theorem impulse_sum (root : Fin s) (x : Fin s → V → ℝ) :
    (∑ g : Fin s, impulse root g • x g) = x root := by
  rw [Finset.sum_eq_single root]
  · simp [impulse]
  · intro g _ different
    simp [impulse,different]
  · simp

/-- The projected leaf vector of each feasible flow belongs to the root Newton polytope. -/
theorem flow_sound_at (C : Circuit V s) (root : Fin s) {z : Flow s}
    (valid : Feasible C root z) : flowPoint C z ∈ C.newton root := by
  let x := average C z
  have conserve : (∑ g : Fin s, use z g • x g) = x root + ∑ g : Fin s, branchPoint C z x g := by
    calc
      _ = ∑ g : Fin s, (impulse root g • x g + incoming C z g • x g) :=
        Finset.sum_congr rfl fun g _ => by rw [valid.2.2 g,add_smul]
      _ = _ := by rw [Finset.sum_add_distrib,impulse_sum,branch_sum]
  have totals : (∑ g : Fin s, use z g • x g) = flowPoint C z + ∑ g : Fin s, branchPoint C z x g := by
    calc
      _ = ∑ g : Fin s, (use z g • C.leafExponent g + branchPoint C z x g) :=
        Finset.sum_congr rfl fun g _ => weighted_average C root z valid g
      _ = _ := by rw [Finset.sum_add_distrib,flowPoint]
  have same : x root = flowPoint C z := add_right_cancel (conserve.symm.trans totals)
  rw [← same]
  exact average_mem C root z valid root (root_use_pos C valid)

end PEqualNP.ResolutionCover.NewtonFlow
