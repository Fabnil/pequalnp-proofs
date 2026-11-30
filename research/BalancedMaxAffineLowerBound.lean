import BalancedAffineLowerBound
import AffineMaximumAlgebra
import MaxAffinePaths

namespace PEqualNP.ResolutionCover.BalancedSlice

open ExplicitReal
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)
open ConnectedGap (BoardConnected)

private theorem affine_row_forms {V : Type} [Fintype V] {j : ℕ}
    (domain : (V → ℝ) → Prop) (read : Fin j → (V → ℝ) → ℝ) (budget : ℕ)
    (one : 1 ≤ budget) (terms : List (Fin j × Weight)) (short : terms.length ≤ 2)
    (forms : ∀ term ∈ terms, AffineMaximumOn domain (read term.1) budget) (bias : ℝ) :
    AffineMaximumOn domain (fun w => bias +
      (terms.map fun term => (term.2.val : ℝ) * read term.1 w).sum) (budget * budget) := by
  have square : budget ≤ budget * budget := by
    simpa only [mul_one] using Nat.mul_le_mul_left budget one
  cases terms with
  | nil =>
    exact ((AffineMaximumOn.constant domain bias).weaken (one.trans square)).congr (by simp)
  | cons a tail =>
    have fa := forms a (by simp)
    have aNonneg : (0 : ℝ) ≤ (a.2.val : ℝ) := by exact_mod_cast a.2.property
    cases tail with
    | nil =>
      exact ((fa.affine_unary bias _ aNonneg).weaken square).congr (by simp)
    | cons b tail =>
      have fb := forms b (by simp)
      have bNonneg : (0 : ℝ) ≤ (b.2.val : ℝ) := by exact_mod_cast b.2.property
      have empty : tail = [] := by
        cases tail with
        | nil => rfl
        | cons c tail => simp at short
      subst tail
      exact (fa.affine_binary fb bias _ _ aNonneg bNonneg).congr (by
        intro w _
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        ring)

private theorem exponent_succ (d : ℕ) :
    (2 ^ (d + 1) - 1) + (2 ^ (d + 1) - 1) + 1 = 2 ^ (d + 1 + 1) - 1 := by
  have positive : 0 < (2 : ℕ) ^ (d + 1) := pow_pos (by decide) _
  rw [pow_succ 2 (d + 1)]
  omega

private theorem max_leaves_forms {V : Type} [Fintype V] {s m : ℕ} (C : Circuit V s)
    (domain : (V → ℝ) → Prop) (g : Fin s)
    (forms : ∀ i : ↥(maxLeaves C g), AffineMaximumOn domain (fun w => eval C w i.val) m) :
    AffineMaximumOn domain (fun w => eval C w g) (s * m) := by
  have cover := AffineMaximumOn.max_family (fun _ : ↥(maxLeaves C g) => m) forms
    (value := fun w => eval C w g) (fun w _ => by
      obtain ⟨leaf, mem, attains⟩ := exists_maxLeaf_eval_eq C w g
      exact ⟨fun i => maxLeaves_eval_le C w g i.property, ⟨⟨leaf, mem⟩, attains⟩⟩)
  have cap : Fintype.card ↥(maxLeaves C g) ≤ s := by simpa using maxLeaves_card_le C g
  exact cover.weaken (by simpa using Nat.mul_le_mul_right m cap)

/-- A shared region of maximum gates can be treated as a maximum over its
distinct exit gates. An affine gate with at most two arguments multiplies their term counts. -/
theorem binary_max_affine_forms {V : Type} [Fintype V] {s : ℕ}
    (C : Circuit V s) (binary : BinaryMaxAffine C) (domain : (V → ℝ) → Prop)
    (d : ℕ) (g : Fin s) (within : affineDepth C g ≤ d) :
    AffineMaximumOn domain (fun w => eval C w g) (s ^ (2 ^ (d + 1) - 1)) := by
  classical
  have sPos : 0 < s := Nat.zero_lt_of_lt C.output.isLt
  induction d generalizing g with
  | zero =>
    suffices bound : AffineMaximumOn domain (fun w => eval C w g) (s * 1) by
      simpa using bound
    apply max_leaves_forms C domain g
    intro i
    have depth := (maxLeaves_depth_le C g i.property).trans within
    have admissible := binary i.val
    have nonmax := maxLeaves_nonmax C g i.property
    cases hg : C.gates i.val with
    | input v =>
      exact (AffineMaximumOn.coordinate domain v).congr (by
        intro w _
        rw [eval, hg])
    | affine bias terms =>
      have positive := affineDepth_affine_pos C i.val hg
      omega
    | maximum a b => simp [hg, Gate.isMaximum] at nonmax
    | clamp a | minimum a b | neg a => simp [hg, Gate.IsBinaryMaxAffine] at admissible
  | succ d ih =>
    let k := s ^ (2 ^ (d + 1) - 1)
    have one : 1 ≤ k := pow_pos sPos _
    have cover : AffineMaximumOn domain (fun w => eval C w g) (s * (k * k)) := by
      apply max_leaves_forms C domain g
      intro i
      have depth := (maxLeaves_depth_le C g i.property).trans within
      have admissible := binary i.val
      have nonmax := maxLeaves_nonmax C g i.property
      cases hg : C.gates i.val with
      | input v =>
        have square : 1 ≤ k * k := by
          simpa only [one_mul] using Nat.mul_le_mul one one
        exact ((AffineMaximumOn.coordinate domain v).weaken square).congr (by
          intro w _
          conv_rhs => rw [eval, hg])
      | affine bias terms =>
        have short : terms.length ≤ 2 := by simpa [hg, Gate.IsBinaryMaxAffine] using admissible
        have rows := affine_row_forms domain (fun a w => eval C w (child i.val a)) k one
            terms short (fun term inTerms => ih (child i.val term.1) (by
              have strict := affineDepth_affine_child_lt C i.val hg inTerms
              omega)) (bias : ℝ)
        exact rows.congr (by
          intro w _
          rw [eval, hg])
      | maximum a b => simp [hg, Gate.isMaximum] at nonmax
      | clamp a | minimum a b | neg a => simp [hg, Gate.IsBinaryMaxAffine] at admissible
    have power : s * (k * k) = s ^ (2 ^ (d + 1 + 1) - 1) := by
      rw [Nat.mul_comm s]
      dsimp [k]
      rw [← pow_add, ← pow_succ, exponent_succ]
    simpa only [power] using cover

/-- A gate-count lower bound at any affine depth for balanced 3DM approximation. -/
theorem exists_balanced_max_affine_lower_bound (n : ℕ) (large : 65536 ≤ n) :
    ∃ D : Finset Triple, D.card ≤ affineBoardSizeBound.eval n ∧ Even D.card ∧ BoardConnected D ∧
      NoShort (D.card.log2 / 2) D ∧ (∀ i j, (degreeFiber D i j).card ≤ 3) ∧ Satisfiable (perfectCNF D) ∧
      ∀ (s d : ℕ) (C : Circuit ↥D s) (ε : ℝ), BinaryMaxAffine C →
        affineDepth C C.output ≤ d → 1024 * ε ≤ D.card →
        ApproximatesBalanced D (fun w => eval C w C.output) ε →
          2 ^ (n.choose 2) ≤ 255 * s ^ (2 ^ (d + 1) - 1) := by
  obtain ⟨D, size, even, connected, girth, degree, sat, bound⟩ :=
    exists_balanced_affine_lower_bound n large
  refine ⟨D, size, even, connected, girth, degree, sat, ?_⟩
  intro s d C ε binary depth radius approx
  exact bound (fun w => eval C w C.output) ε _ radius approx
    (binary_max_affine_forms C binary (BalancedInput D) d C.output depth)

end PEqualNP.ResolutionCover.BalancedSlice
