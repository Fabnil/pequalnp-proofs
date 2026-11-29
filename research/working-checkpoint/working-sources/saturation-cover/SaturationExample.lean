import DensityLower

namespace PEqualNP.ResolutionCover.Saturation

open Assignment (Input Approximates BipartitePerfect AtMostMatched matrixWires
  matrix_assignment_caps matrix_inputWeights_true)
open MonotoneReal (inputWeights bitValue)

variable {n : ℕ}

/-- Add a positive bonus on a single assignment entry. -/
noncomputable def edgeBoost (F : (Input n 1 → ℝ) → ℝ) (δ : ℝ) (i j : Fin n)
    (w : Input n 1 → ℝ) : ℝ := F w + δ * w (0,(i,j))

theorem edgeBoost_approximates (F : (Input n 1 → ℝ) → ℝ) (δ : ℝ) (i j : Fin n)
    (nonnegative : 0 ≤ δ) (fExact : Approximates n 1 F 0) :
    Approximates n 1 (edgeBoost F δ i j) δ := by
  intro w binary
  obtain ⟨lower, P, upper⟩ := fExact w binary
  simp only [add_zero] at lower upper
  have gain : 0 ≤ δ*w (0,(i,j)) ∧ δ*w (0,(i,j)) ≤ δ := by
    rcases binary (0,(i,j)) with off | on
    · simp [off, nonnegative]
    · simp [on, nonnegative]
  refine ⟨fun Q => ?_, P, ?_⟩
  · have bound := lower Q
    unfold edgeBoost
    linarith only [bound, gain.1, nonnegative]
  · unfold edgeBoost
    linarith only [upper, gain.2]

private theorem exact_top_on_perfect (F : (Input n 1 → ℝ) → ℝ) (fExact : Approximates n 1 F 0)
    (x : Fin n × Fin n → Bool) (perfect : BipartitePerfect x) :
    F (inputWeights (matrixWires n 1) x) = (n : ℝ) := by
  have limited : AtMostMatched n x := by
    intro p
    simpa only [Fintype.card_fin] using (Finset.univ.filter (fun i : Fin n => x (i,p i) = true)).card_le_univ
  obtain ⟨lower, upper⟩ := matrix_assignment_caps n 1 n F 0 fExact x
  apply le_antisymm
  · simpa only [Nat.cast_one, one_mul, add_zero] using upper limited
  · simpa only [Nat.cast_one, one_mul, sub_zero] using lower perfect

theorem mem_edgeBoost_saturators (F : (Input n 1 → ℝ) → ℝ) (δ : ℝ) (i j : Fin n)
    (fExact : Approximates n 1 F 0) (positive : 0 < δ) (p : Equiv.Perm (Fin n)) :
    p ∈ permSaturators n (edgeBoost F δ i j) ↔ p i = j := by
  have perfect : BipartitePerfect (permMatrix p) := ⟨p, fun k => by simp [permMatrix]⟩
  have topPerfect : BipartitePerfect (fun _ : Fin n × Fin n => true) := ⟨Equiv.refl _, fun _ => rfl⟩
  have top : F (fun _ => 1) = (n : ℝ) := by
    simpa only [matrix_inputWeights_true] using exact_top_on_perfect F fExact _ topPerfect
  rw [mem_permSaturators]
  unfold edgeBoost
  rw [exact_top_on_perfect F fExact _ perfect, top]
  change (n : ℝ) + δ*bitValue (permMatrix p (i,j)) = (n : ℝ) + δ*1 ↔ p i = j
  by_cases same : p i = j
  · simp [permMatrix, bitValue, same]
  · have different : j ≠ p i := Ne.symm same
    have strict : (n : ℝ) ≠ (n : ℝ) + δ := ne_of_lt (lt_add_of_pos_right _ positive)
    simp [permMatrix, bitValue, same, different, strict]

/-- A specified column in one row accounts for exactly a `1/n` fraction of the permutations. -/
theorem edgeBoost_saturators_count (F : (Input n 1 → ℝ) → ℝ) (δ : ℝ) (i j : Fin n)
    (fExact : Approximates n 1 F 0) (positive : 0 < δ) :
    n.factorial = n*(permSaturators n (edgeBoost F δ i j)).card := by
  let sat := permSaturators n (edgeBoost F δ i j)
  have mem (p : Equiv.Perm (Fin n)) : p ∈ sat ↔ p i = j := mem_edgeBoost_saturators F δ i j fExact positive p
  let e : Equiv.Perm (Fin n) ≃ Fin n × ↥sat :=
    { toFun := fun p => (p i, ⟨p.trans (Equiv.swap (p i) j), (mem _).mpr (by simp)⟩)
      invFun := fun u => u.2.val.trans (Equiv.swap u.1 j)
      left_inv := by
        intro p
        apply Equiv.ext
        intro k
        exact Equiv.swap_apply_self (p i) j (p k)
      right_inv := by
        rintro ⟨k, p⟩
        have fixed : p.val i = j := (mem p.val).mp p.property
        have recovered : (p.val.trans (Equiv.swap k j)) i = k := by simp [fixed]
        apply Prod.ext recovered
        apply Subtype.ext
        apply Equiv.ext
        intro t
        change Equiv.swap ((p.val.trans (Equiv.swap k j)) i) j (Equiv.swap k j (p.val t)) = p.val t
        rw [recovered, Equiv.swap_apply_self] }
  simpa only [Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e

theorem edgeBoost_misses_some_permutation (F : (Input n 1 → ℝ) → ℝ) (δ : ℝ) (i j : Fin n)
    (fExact : Approximates n 1 F 0) (positive : 0 < δ) (nLarge : 2 ≤ n) :
    ∃ p, p ∉ permSaturators n (edgeBoost F δ i j) := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp only [Fintype.card_fin]; omega)
  obtain ⟨k, different⟩ := exists_ne j
  refine ⟨Equiv.swap i k, ?_⟩
  rw [mem_edgeBoost_saturators F δ i j fExact positive]
  simpa using different

end PEqualNP.ResolutionCover.Saturation
