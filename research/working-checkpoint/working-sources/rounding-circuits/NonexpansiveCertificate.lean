import RoundingError

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

noncomputable def cutMass (C : AffineMonotone.Circuit V s) (u : Fin s) : ℝ :=
  ∑ h : ↥C.nonlinearGates, AffineMonotone.cutCoeff C u (.inr h)

private def earlierNonlinear (C : AffineMonotone.Circuit V s) (u : Fin s) : Finset (Fin s) :=
  C.nonlinearGates.filter fun j => j.val < u.val

def nonlinearRank (C : AffineMonotone.Circuit V s) (u : Fin s) : ℕ :=
  (earlierNonlinear C u).card

noncomputable def nonexpansiveAllowance (C : AffineMonotone.Circuit V s) (δ : ℝ)
    (g : ↥C.nonlinearGates) : ℝ :=
  2 * δ * ((nonlinearRank C g.val + 1 : ℕ) : ℝ)

private theorem rank_succ_le_of_subset (C : AffineMonotone.Circuit V s)
    (h : ↥C.nonlinearGates) (S : Finset (Fin s)) (contains : h.val ∈ S)
    (preceding : earlierNonlinear C h.val ⊆ S) : nonlinearRank C h.val + 1 ≤ S.card := by
  have absent : h.val ∉ earlierNonlinear C h.val := by simp [earlierNonlinear]
  have sub : insert h.val (earlierNonlinear C h.val) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨contains, preceding⟩
  have card := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem absent] at card
  exact card

private theorem rank_succ_le_rank (C : AffineMonotone.Circuit V s) (h : ↥C.nonlinearGates)
    (g : Fin s) (earlier : h.val.val < g.val) : nonlinearRank C h.val + 1 ≤ nonlinearRank C g := by
  apply rank_succ_le_of_subset C h (earlierNonlinear C g)
  · exact Finset.mem_filter.mpr ⟨h.property, earlier⟩
  · intro j hj
    obtain ⟨present, below⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨present, below.trans earlier⟩

private theorem rank_succ_le_count (C : AffineMonotone.Circuit V s) (h : ↥C.nonlinearGates) :
    nonlinearRank C h.val + 1 ≤ C.nonlinearGates.card :=
  rank_succ_le_of_subset C h C.nonlinearGates h.property (Finset.filter_subset _ _)

/-- A bound on each nonlinear error that can affect this cut bounds their weighted sum. -/
private theorem cutError_le_mul_mass (C : AffineMonotone.Circuit V s)
    (E : ↥C.nonlinearGates → ℝ) (u : Fin s) (cap : ℝ)
    (earlier_bound : ∀ h : ↥C.nonlinearGates, h.val.val ≤ u.val → E h ≤ cap) :
    cutError C E u ≤ cap * cutMass C u := by
  unfold cutError cutMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases earlier : h.val.val ≤ u.val
  · rw [mul_comm cap]
    exact mul_le_mul_of_nonneg_left (earlier_bound h earlier) (AffineMonotone.cutCoeff_nonneg C u _)
  · simp [AffineMonotone.cutCoeff_zero_of_later C u h (Nat.lt_of_not_ge earlier)]

private theorem operand_error_bound (C : AffineMonotone.Circuit V s) (δ : ℝ) (δNonneg : 0 ≤ δ)
    (g u : Fin s) (earlier : u.val < g.val) (mass : cutMass C u ≤ 1) :
    cutError C (nonexpansiveAllowance C δ) u ≤ 2 * δ * (nonlinearRank C g : ℝ) := by
  let cap : ℝ := 2 * δ * (nonlinearRank C g : ℝ)
  have cap_nonneg : 0 ≤ cap := by dsimp [cap]; positivity
  have allowances (h : ↥C.nonlinearGates) (seen : h.val.val ≤ u.val) :
      nonexpansiveAllowance C δ h ≤ cap := by
    have count := rank_succ_le_rank C h g (seen.trans_lt earlier)
    have count_real : ((nonlinearRank C h.val + 1 : ℕ) : ℝ) ≤ (nonlinearRank C g : ℝ) := by
      exact_mod_cast count
    exact mul_le_mul_of_nonneg_left count_real (by positivity)
  calc
    _ ≤ cap * cutMass C u := cutError_le_mul_mass C _ u cap allowances
    _ ≤ cap * 1 := mul_le_mul_of_nonneg_left mass cap_nonneg
    _ = _ := mul_one _

theorem nonexpansive_cutError_bound (C : AffineMonotone.Circuit V s) (δ : ℝ) (δNonneg : 0 ≤ δ)
    (u : Fin s) : cutError C (nonexpansiveAllowance C δ) u ≤
      2 * δ * (C.nonlinearGates.card : ℝ) * cutMass C u := by
  apply cutError_le_mul_mass
  intro h _
  have count_real : ((nonlinearRank C h.val + 1 : ℕ) : ℝ) ≤ (C.nonlinearGates.card : ℝ) := by
    exact_mod_cast rank_succ_le_count C h
  exact mul_le_mul_of_nonneg_left count_real (by positivity)

/-- Nonexpansive nonlinear gates with operand-cut masses at most one each
accumulate at most two mesh steps of additional error in topological order. -/
theorem nonexpansive_rounding_certificate (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (δ : ℝ) (δNonneg : 0 ≤ δ) (spacing : ∀ i : Fin m, A.delta i ≤ δ)
    (boundary : ∀ (x : V → Bool) (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
      (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
      Within A (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val l)) ∧
      Within A (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val r)) ∧
      Within A (AffineMonotone.eval C (MonotoneReal.binary x) g.val))
    (lipschitz : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
      (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
      ∀ p q : ℝ × ℝ, |f p - f q| ≤ max (|p.1 - q.1|) (|p.2 - q.2|))
    (operandMass : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
      (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
      cutMass C (AffineMonotone.child g.val l) ≤ 1 ∧ cutMass C (AffineMonotone.child g.val r) ≤ 1) :
    RoundingCertificate C A δ (nonexpansiveAllowance C δ) (fun _ => 1) ∧
      cutError C (nonexpansiveAllowance C δ) C.output ≤
        2 * δ * (C.nonlinearGates.card : ℝ) * cutMass C C.output := by
  refine ⟨⟨δNonneg, spacing, fun _ => zero_le_one, boundary, ?_, ?_⟩,
    nonexpansive_cutError_bound C δ δNonneg C.output⟩
  · intro g f mono l r gate p q
    simpa only [one_mul] using lipschitz g f mono l r gate p q
  · intro g f mono l r gate
    obtain ⟨left_mass, right_mass⟩ := operandMass g f mono l r gate
    have left_error := operand_error_bound C δ δNonneg g.val (AffineMonotone.child g.val l)
      (AffineMonotone.child_lt g.val l) left_mass
    have right_error := operand_error_bound C δ δNonneg g.val (AffineMonotone.child g.val r)
      (AffineMonotone.child_lt g.val r) right_mass
    have error := max_le left_error right_error
    calc
      _ ≤ δ + 1 * (δ + 2 * δ * (nonlinearRank C g.val : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl error) zero_le_one)
      _ = nonexpansiveAllowance C δ g := by
        simp only [nonexpansiveAllowance, Nat.cast_add, Nat.cast_one]
        ring

end PEqualNP.ResolutionCover.LevelCircuits
