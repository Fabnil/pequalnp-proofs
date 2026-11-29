namespace PEqualNP.ResolutionCover.Assignment

open AffineMonotone (Circuit MaxOnly eval)

variable {s : ℕ}

/-- A gate bound with explicit error tradeoff for disjoint binary affine
summands. The integer radius covers the exchange error at cutoff 1/4096. -/
theorem disjoint_binary_assignment_gate_bound (t r : ℕ) (positive : 0 < t)
    (sparse : r ≤ 4 * t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (error_nonneg : 0 ≤ ε) (radius : 4 * ε + (t : ℝ) / 4 < (r : ℝ) + 1)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε)
    (shape : ∀ p : MaxPolicy C, PolicyDisjointBinary C p) :
    2 ^ (104 * t - 22 * r) ≤ (512 * t + 1) * s := by
  apply balanced_assignment_gate_bound t r sparse C maxOnly ε error_nonneg radius approx
  intro P
  obtain ⟨p, attains⟩ := exists_exact_policy C maxOnly (permutationMask (fun _ => P))
  have hit := attains C.output
  let marked := rowsAbove (policyPiece C p C.output) 1 (1/4096) P
  have deficit := attaining_piece_row_deficit C maxOnly ε approx P p hit (1/4096)
  change (1 - (1/4096 : ℝ)) * ((markedᶜ).card : ℝ) ≤ 2 * ε at deficit
  have radius_cap : (r : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast sparse
  have size_pos : (1 : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (show 1 ≤ t by omega)
  have unmarked : (markedᶜ).card ≤ 4 * t := by
    exact_mod_cast (show ((markedᶜ).card : ℝ) ≤ 4 * (t : ℝ) by
      linarith only [deficit, radius, radius_cap, size_pos,
        Nat.cast_nonneg (α := ℝ) (markedᶜ).card])
  have card_compl : (markedᶜ).card = 512 * t - marked.card := by
    simp only [Finset.card_compl, Fintype.card_fin]
  have card_cap : marked.card ≤ 512 * t := by
    simpa only [Fintype.card_fin] using marked.card_le_univ
  have heavy : (512 * t) / 4 < marked.card := by omega
  obtain ⟨h, low, high, disjoint⟩ := balanced_policy_cut C p (shape p) (1/4096)
    (by norm_num) P (by omega) heavy
  have residual := Finset.card_le_card disjoint
  exact ⟨p, h, hit, by omega, by omega⟩

/-- At error at most n/4096 the exponential term is 2^(82t). -/
theorem disjoint_binary_assignment_small_error (t : ℕ) (positive : 0 < t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (error_nonneg : 0 ≤ ε) (error : ε ≤ (t : ℝ) / 8)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε)
    (shape : ∀ p : MaxPolicy C, PolicyDisjointBinary C p) :
    2 ^ (82 * t) ≤ (512 * t + 1) * s := by
  have bound := disjoint_binary_assignment_gate_bound t t positive (by omega) C maxOnly ε
    error_nonneg (by linarith only [error, Nat.cast_nonneg (α := ℝ) t]) approx shape
  rwa [show 104 * t - 22 * t = 82 * t by omega] at bound

/-- At error at most 15n/8192 the exponential term is 2^(16t). -/
theorem disjoint_binary_assignment_larger_error (t : ℕ) (positive : 0 < t)
    (C : Circuit (Input (512 * t) 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (error_nonneg : 0 ≤ ε) (error : ε ≤ 15 * (t : ℝ) / 16)
    (approx : Approximates (512 * t) 1 (fun w => eval C w C.output) ε)
    (shape : ∀ p : MaxPolicy C, PolicyDisjointBinary C p) :
    2 ^ (16 * t) ≤ (512 * t + 1) * s := by
  have radius : 4 * ε + (t : ℝ) / 4 < ((4 * t : ℕ) : ℝ) + 1 := by
    push_cast
    linarith only [error]
  have bound := disjoint_binary_assignment_gate_bound t (4 * t) positive le_rfl C maxOnly ε
    error_nonneg radius approx shape
  rwa [show 104 * t - 22 * (4 * t) = 16 * t by omega] at bound

end PEqualNP.ResolutionCover.Assignment
