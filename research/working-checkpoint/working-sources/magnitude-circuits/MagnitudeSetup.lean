import RelativeDeficitAssignment

namespace PEqualNP.ResolutionCover.LevelCircuits

open AffineMonotone (Circuit CutInputs cutCoeff child)

variable {V : Type} {s : ℕ}

/-- A bound on the coefficients of the cuts used by the compiler. -/
structure BoundedCutCoefficients (C : Circuit V s) (U : ℝ) : Prop where
  operands : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
      (∀ b, cutCoeff C (child g.val l) b ≤ U) ∧
      (∀ b, cutCoeff C (child g.val r) b ≤ U)
  output : ∀ b, cutCoeff C C.output b ≤ U

noncomputable def cutMagnitude (C : Circuit V s) [Fintype V] (U : ℝ) : ℝ :=
  1 + ((Fintype.card V + C.nonlinearGates.card : ℕ) : ℝ) * U

theorem one_le_cutMagnitude (C : Circuit V s) [Fintype V] (U : ℝ) (nonneg : 0 ≤ U) :
    1 ≤ cutMagnitude C U := by
  simp only [cutMagnitude, le_add_iff_nonneg_right]
  exact mul_nonneg (Nat.cast_nonneg _) nonneg

theorem count_mul_add_one_le_cutMagnitude (C : Circuit V s) [Fintype V] (U : ℝ)
    (nonneg : 0 ≤ U) : (C.nonlinearGates.card : ℝ)*U + 1 ≤ cutMagnitude C U := by
  have count : (C.nonlinearGates.card : ℝ) ≤ ((Fintype.card V + C.nonlinearGates.card : ℕ) : ℝ) := by
    exact_mod_cast (show C.nonlinearGates.card ≤ Fintype.card V + C.nonlinearGates.card by omega)
  calc
    (C.nonlinearGates.card : ℝ)*U + 1 = 1 + (C.nonlinearGates.card : ℝ)*U := add_comm _ _
    _ ≤ cutMagnitude C U := add_le_add le_rfl (mul_le_mul_of_nonneg_right count nonneg)

private theorem nonlinear_rank_add_one_le (C : Circuit V s) (h : ↥C.nonlinearGates)
    (S : Finset (Fin s)) (contains : h.val ∈ S)
    (included : C.nonlinearGates.filter (fun i => i.val < h.val.val) ⊆ S) :
    nonlinearRank C h.val + 1 ≤ S.card := by
  let earlier := C.nonlinearGates.filter (fun i => i.val < h.val.val)
  have absent : h.val ∉ earlier := by simp [earlier]
  have card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨contains, included⟩)
  rw [Finset.card_insert_of_notMem absent] at card
  exact card

theorem nonlinear_rank_lt (C : Circuit V s) (h : ↥C.nonlinearGates) (g : Fin s)
    (earlier : h.val.val < g.val) : nonlinearRank C h.val + 1 ≤ nonlinearRank C g := by
  change nonlinearRank C h.val + 1 ≤ (C.nonlinearGates.filter (fun i => i.val < g.val)).card
  refine nonlinear_rank_add_one_le C h _ (Finset.mem_filter.mpr ⟨h.property, earlier⟩) ?_
  intro j hj
  obtain ⟨present, below⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨present, below.trans earlier⟩

theorem nonlinear_rank_cap (C : Circuit V s) (h : ↥C.nonlinearGates) :
    nonlinearRank C h.val + 1 ≤ C.nonlinearGates.card :=
  nonlinear_rank_add_one_le C h _ h.property (Finset.filter_subset _ _)

theorem counted_gate_shape (C : Circuit V s) (g : ↥C.nonlinearGates) :
    ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val.val),
      C.gates g.val = .nonlinear f mono l r := by
  have nonlinear := (C.mem_nonlinearGates g.val).mp g.property
  cases gate : C.gates g.val with
  | input i => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | affine bias weight nonneg => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | nonlinear f mono l r => exact ⟨f, mono, l, r, rfl⟩

end PEqualNP.ResolutionCover.LevelCircuits
