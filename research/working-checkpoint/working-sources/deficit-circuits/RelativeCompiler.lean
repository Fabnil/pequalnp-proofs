import RelativeCutBound
import RelativeGrid

namespace PEqualNP.ResolutionCover.LevelCircuits

variable {V : Type} {s m : ℕ}

/-- An exact signal is either zero or remains above the first positive grid
level even after division by the full error factor. -/
def GridFit (A : Alphabet (m+1)) (p y : ℝ) : Prop :=
  y ≤ A.value (Fin.last (m+1)) ∧ (y = 0 ∨ p * A.value (0 : Fin (m+1)).succ ≤ y)

structure RelativeCertificate (C : AffineMonotone.Circuit V s) (A : Alphabet (m+1))
    (R : ℝ) : Prop where
  factor : 1 ≤ R
  zero : A.value 0 = 0
  spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc
  offset : ∀ u, 0 ≤ AffineMonotone.cutBias C u
  positive : ∀ (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r → PositiveScale f
  ranges : ∀ (x : V → Bool) (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val), C.gates g.val = .nonlinear f mono l r →
    GridFit A (R^(2*C.nonlinearGates.card))
      (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val l)) ∧
    GridFit A (R^(2*C.nonlinearGates.card))
      (AffineMonotone.eval C (MonotoneReal.binary x) (AffineMonotone.child g.val r)) ∧
    GridFit A (R^(2*C.nonlinearGates.card))
      (AffineMonotone.eval C (MonotoneReal.binary x) g.val)

private theorem round_relative_bound (A : Alphabet (m+1)) {R p full u v : ℝ}
    (ratio : 1 ≤ R) (zero : A.value 0 = 0)
    (spacing : ∀ j : Fin (m+1), 0 < j.val → A.value j.succ ≤ R * A.value j.castSucc)
    (factor : 1 ≤ p) (withinFactor : p ≤ full) (exactRange : GridFit A full v)
    (bound : RelativeBound p u v) : RelativeBound (p*R) (A.roundDown u) v := by
  have factorPos := zero_lt_one.trans_le factor
  have firstNonneg : 0 ≤ A.value (0 : Fin (m+1)).succ := by
    rw [← zero]
    exact A.strict.monotone (Fin.zero_le _)
  have range : u = 0 ∨ A.value (0 : Fin (m+1)).succ ≤ u := by
    rcases exactRange.2 with same | above
    · exact Or.inl (le_antisymm (bound.2.1.trans (le_of_eq same)) bound.1)
    · right
      have scaled : p * A.value (0 : Fin (m+1)).succ ≤ p * u :=
        (mul_le_mul_of_nonneg_right withinFactor firstNonneg).trans (above.trans bound.2.2)
      exact le_of_not_gt fun below => (not_lt_of_ge scaled) (mul_lt_mul_of_pos_left below factorPos)
  obtain ⟨nonneg, lower, upper⟩ := relative_roundDown A R ratio zero spacing u
    (bound.2.1.trans exactRange.1) range
  refine ⟨nonneg, lower.trans bound.2.1, ?_⟩
  calc
    v ≤ p * u := bound.2.2
    _ ≤ p * (R * A.roundDown u) := mul_le_mul_of_nonneg_left upper factorPos.le
    _ = _ := (mul_assoc _ _ _).symm

private theorem relative_rank_le_card (C : AffineMonotone.Circuit V s)
    (h : ↥C.nonlinearGates) (S : Finset (Fin s)) (contains : h.val ∈ S)
    (included : C.nonlinearGates.filter (fun i => i.val < h.val.val) ⊆ S) :
    nonlinearRank C h.val + 1 ≤ S.card := by
  let earlier := C.nonlinearGates.filter (fun i => i.val < h.val.val)
  have absent : h.val ∉ earlier := by simp [earlier]
  have sub : insert h.val earlier ⊆ S := Finset.insert_subset_iff.mpr ⟨contains, included⟩
  have card := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem absent] at card
  exact card

private theorem relative_rank_lt (C : AffineMonotone.Circuit V s) (h : ↥C.nonlinearGates)
    (g : Fin s) (earlier : h.val.val < g.val) :
    nonlinearRank C h.val + 1 ≤ nonlinearRank C g := by
  change nonlinearRank C h.val + 1 ≤ (C.nonlinearGates.filter (fun i => i.val < g.val)).card
  refine relative_rank_le_card C h _ (Finset.mem_filter.mpr ⟨h.property, earlier⟩) ?_
  intro j hj
  obtain ⟨present, below⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨present, below.trans earlier⟩

private theorem relative_gate_shape (C : AffineMonotone.Circuit V s) (g : ↥C.nonlinearGates) :
    ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val.val),
      C.gates g.val = .nonlinear f mono l r := by
  have nonlinear := (C.mem_nonlinearGates g.val).mp g.property
  cases gate : C.gates g.val with
  | input i => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | affine bias weight nonneg => simp [AffineMonotone.Circuit.isNonlinear, gate] at nonlinear
  | nonlinear f mono l r => exact ⟨f, mono, l, r, rfl⟩

/-- Relative rounding loses at most two factors of R per counted gate.
Affine cuts preserve the factor regardless of the size of their coefficients. -/
theorem relative_compilation [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet (m+1))
    (θ R : ℝ) (certificate : RelativeCertificate C A R) (x : V → Bool) :
    RelativeBound (R^(2*C.nonlinearGates.card)) (roundedValue C A θ x)
      (AffineMonotone.eval C (MonotoneReal.binary x) C.output) := by
  let P := roundedCompile C A θ
  let ideal := AffineMonotone.eval C (MonotoneReal.binary x)
  have factorRank (k : ℕ) : 1 ≤ R^k := one_le_pow₀ certificate.factor
  have factorOrder {j k : ℕ} (le : j ≤ k) : R^j ≤ R^k :=
    pow_le_pow_right₀ certificate.factor le
  have rankCap (g : ↥C.nonlinearGates) : nonlinearRank C g.val + 1 ≤ C.nonlinearGates.card :=
    relative_rank_le_card C g _ g.property (Finset.filter_subset _ _)
  have localBound : ∀ g : ↥C.nonlinearGates,
      RelativeBound (R^(2*(nonlinearRank C g.val+1)))
        (decodeInputs C A (P.finalBits x) (.inr g)) (ideal g.val) := by
    suffices ∀ k : ℕ, ∀ g : ↥C.nonlinearGates, g.val.val = k →
        RelativeBound (R^(2*(nonlinearRank C g.val+1)))
          (decodeInputs C A (P.finalBits x) (.inr g)) (ideal g.val) by
      exact fun g => this g.val.val g rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro g index
      obtain ⟨f, mono, l, r, gate⟩ := relative_gate_shape C g
      let z := P.priorBits x g
      let rank := nonlinearRank C g.val
      let p := R^(2*rank)
      have nextCap : rank + 1 ≤ C.nonlinearGates.card := rankCap g
      have oneStep : 1 ≤ p*R := by
        change 1 ≤ R^(2*rank)*R
        rw [← pow_succ]
        exact factorRank _
      have beforeCap : p ≤ R^(2*C.nonlinearGates.card) := factorOrder (by omega)
      have afterCap : p*R ≤ R^(2*C.nonlinearGates.card) := by
        change R^(2*rank)*R ≤ _
        rw [← pow_succ]
        exact factorOrder (by omega)
      have operand (i : Fin g.val.val) :
          RelativeBound p (cutValue C A (AffineMonotone.child g.val i) z)
            (ideal (AffineMonotone.child g.val i)) := by
        refine affine_cut_relative C A _ x z p (factorRank _) (certificate.offset _) (fun _ => rfl) ?_
        intro h seen
        have earlier := seen.trans_lt (AffineMonotone.child_lt g.val i)
        have decodePrior : decodeInputs C A z (.inr h) = decodeInputs C A (P.finalBits x) (.inr h) := by
          simp only [decodeInputs, z, Program.priorBits_inr, ite_eq_left earlier, Program.finalBits_inr]
        rw [decodePrior]
        have rankLe : nonlinearRank C h.val + 1 ≤ rank := relative_rank_lt C h g.val earlier
        exact (ih h.val.val (index ▸ earlier) h rfl).weaken (factorOrder (by omega))
      have actual : ideal g.val =
          f (ideal (AffineMonotone.child g.val l), ideal (AffineMonotone.child g.val r)) := by
        dsimp only [ideal]
        rw [AffineMonotone.eval, gate]
      obtain ⟨left, right, result⟩ := certificate.ranges x g f mono l r gate
      have roundOperand (i : Fin g.val.val)
          (range : GridFit A (R^(2*C.nonlinearGates.card)) (ideal (AffineMonotone.child g.val i))) :
          RelativeBound (p*R) (A.roundDown (cutValue C A (AffineMonotone.child g.val i) z))
            (ideal (AffineMonotone.child g.val i)) :=
        round_relative_bound A certificate.factor certificate.zero certificate.spacing
          (factorRank _) beforeCap range (operand i)
      have gateBound := (certificate.positive g f mono l r gate).propagate mono oneStep
        (roundOperand l left) (roundOperand r right)
      rw [← actual] at gateBound
      have rounded := round_relative_bound A certificate.factor certificate.zero certificate.spacing
        oneStep afterCap result gateBound
      have exponent : p*R*R = R^(2*(rank+1)) := by
        dsimp only [p]
        rw [← pow_succ, ← pow_succ]
        exact congrArg (fun j : ℕ => R^j) (by omega)
      change RelativeBound (R^(2*(rank+1)))
        (decodeInputs C A ((roundedCompile C A θ).finalBits x) (.inr g)) (ideal g.val)
      rw [rounded_gate_value C A θ x g f mono l r gate, ← exponent]
      exact rounded
  refine affine_cut_relative C A C.output x (P.finalBits x) _ (factorRank _)
    (certificate.offset _) (fun _ => rfl) ?_
  intro h _
  exact (localBound h).weaken (factorOrder (Nat.mul_le_mul_left 2 (rankCap h)))

end PEqualNP.ResolutionCover.LevelCircuits
