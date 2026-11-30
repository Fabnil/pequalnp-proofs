import PaddedCliqueLanguage

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.MonotoneMatching (Edge clique_weight_board)
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies noShort_matchingCopies
  degree_matchingCopies)
open ExplicitReal BinaryWeights

/-- Compile the gap on disjoint copies into a Boolean decision circuit.
The upper bound on the number of copied rows can be any polynomial. -/
theorem cb_of_copied_oneTwo_threshold {U : Type} {r q n s : ℕ}
    (B : Finset Triple) (wires : ↥B → Bool ⊕ U) (qPos : 0<q)
    (bank : (B.image (fun t => t 0)).card = q)
    {predicate : (U → Bool) → Bool}
    (correct : ∀ x, FullyEnabled B (enabled wires x) ↔ predicate x = true)
    {p T : Polynomial ℕ} (dCap : (matchingCopies r B).card ≤ T.eval n)
    (C : ExplicitReal.Circuit ↥(matchingCopies r B) s)
    (size : DescriptionBound C (p.eval (matchingCopies r B).card))
    (ε : ℝ) (gap : 2*ε < (r:ℝ))
    (approx : ApproximatesOneTwo (matchingCopies r B) (fun w => eval C w C.output) ε) :
    Cb U ((optimizerGatePolynomial p T).eval n) predicate := by
  let D := matchingCopies r B
  have qLe : q ≤ B.card := bank.symm ▸ Finset.card_image_le
  let num : ℤ := (r:ℤ)*(4*(q:ℤ)-1)
  have numNonneg : 0≤num := mul_nonneg (Int.natCast_nonneg r) (by omega)
  have numCap : num.natAbs≤4*D.card := by
    have bnd : num ≤ 4*(D.card:ℤ) := calc
      num ≤ (r:ℤ)*(4*(B.card:ℤ)) := mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      _ = 4*(D.card:ℤ) := by rw [card_matchingCopies]; push_cast; ring
    rw [← Int.natAbs_of_nonneg numNonneg] at bnd
    exact_mod_cast bnd
  let t := (4*D.card).log2+1
  have pWidth : num.natAbs≤2^t := numCap.trans (Nat.le_of_lt Nat.lt_log2_self)
  have tPos : 1≤t := by dsimp [t]; omega
  have qWidth : 2≤2^t := Nat.pow_le_pow_right (by decide : 0<2) tPos
  obtain ⟨test, compiled, agrees⟩ :=
    cb_oneTwo_fraction (copyWires r B wires) C (p.eval D.card) t size num 2 (by decide) pWidth qWidth
  have exactDecision := Cb.congr compiled (φ':=predicate) (by
    intro x
    have threshold : (num:ℝ)/((2:ℕ):ℝ) = 2*(r:ℝ)*(q:ℝ)-(r:ℝ)/2 := by
      dsimp [num]
      push_cast
      ring
    rw [Bool.eq_iff_iff, agrees, threshold]
    exact (copied_one_two_score_threshold r B q bank wires
      (fun w => eval C w C.output) ε gap approx x).trans (correct x))
  have tCap : t ≤ 4*D.card+1 := Nat.add_le_add_right (Nat.log2_le_self _) 1
  refine cb_mono_optimizerGatePolynomial dCap size tCap ?_
  simpa only [Fintype.card_coe] using exactDecision

/-- Allow absolute error as large as the square root of the number of triples. -/
def OneTwoRootErrorOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), NoShort (B.card.log2 / 7) B →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : ExplicitReal.Circuit ↥B s) (ε : ℝ),
      DescriptionBound C (p.eval B.card) ∧ ε^2 ≤ B.card ∧
      ApproximatesOneTwo B (fun w => eval C w C.output) ε

private theorem copies_card_quadratic (B : Finset Triple) (nonempty : 0<B.card) :
    (matchingCopies (4*B.card+1) B).card ≤ 5*B.card^2 := by
  rw [card_matchingCopies]
  have rBound : 4*B.card+1 ≤ 5*B.card := by omega
  exact (Nat.mul_le_mul_right _ rBound).trans_eq (by ring)

private theorem copies_square_root_gap (B : Finset Triple) {ε : ℝ}
    (err : ε^2 ≤ ((matchingCopies (4*B.card+1) B).card : ℝ)) :
    2*ε < ((4*B.card+1:ℕ) : ℝ) := by
  let r : ℝ := ((4*B.card+1:ℕ) : ℝ)
  change 2*ε < r
  have rPos : 0<r := by dsimp [r]; positivity
  have below : 4*(B.card:ℝ)<r := by simp [r]
  have multiple : r*(4*(B.card:ℝ)) < r*r :=
    mul_lt_mul_of_pos_left below rPos
  have err' : ε^2 ≤ r*(B.card:ℝ) := by
    simpa only [card_matchingCopies, Nat.cast_mul, r] using err
  by_contra! tooLarge
  have squared : r^2≤(2*ε)^2 := pow_le_pow_left₀ rPos.le tooLarge 2
  nlinarith only [multiple, squared, err']

/-- Disjoint degree-three copies amplify the CLIQUE gap while preserving
logarithmic incidence girth and polynomial circuit cost. -/
theorem clique_fixed_size_of_oneTwo_root_error_optimizers {p : Polynomial ℕ}
    (opt : OneTwoRootErrorOptimizers p) :
    ∃ b : Polynomial ℕ, ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k) := by
  let T := 5*cliqueBoardPolynomial^2
  refine ⟨optimizerGatePolynomial p T, ?_⟩
  intro n k
  let h := 8+(n+1).log2
  obtain ⟨B, wires, q, _, upper, girth, degree, possible, qPos, balanced, reads⟩ :=
    clique_weight_board k h (by dsimp [h]; omega)
  have qLe : q ≤ B.card := (balanced 0).symm ▸ Finset.card_image_le
  let r := 4*B.card+1
  let D := matchingCopies r B
  have dCard : D.card = r*B.card := card_matchingCopies r B
  have dPos : 0<D.card := by rw [dCard]; exact Nat.mul_pos (by dsimp [r]; omega) (qPos.trans_le qLe)
  have copiesBound : D.card ≤ 5*B.card^2 := copies_card_quadratic B (qPos.trans_le qLe)
  have dCap : D.card ≤ T.eval n := by
    rw [show T.eval n = 5*(cliqueBoardPolynomial.eval n)^2 by
      simp [T, Polynomial.eval_mul, Polynomial.eval_pow]]
    exact copiesBound.trans (by gcongr; exact clique_board_card_le upper)
  have small : B.card ≤ 2^(3*h) := clique_board_card_le_pow upper
  have dPow : D.card ≤ 2^(7*h) := calc
    D.card ≤ 5*B.card^2 := copiesBound
    _ ≤ 2^3*(2^(3*h))^2 := by gcongr; norm_num
    _ = 2^(3+(3*h)*2) := by rw [pow_add 2 3 ((3*h)*2), pow_mul 2 (3*h) 2]
    _ ≤ 2^(7*h) := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [h]
      omega
  have dGirth := noShort_of_card_le_pow (by omega : D.card ≠ 0) (by decide : 0<7) dPow
    (noShort_matchingCopies r girth)
  obtain ⟨s, C, ε, size, err, approx⟩ :=
    opt D dGirth (degree_matchingCopies r B degree) (copies_satisfiable r B possible)
  have gap : 2*ε<(r:ℝ) := copies_square_root_gap B err
  refine cb_of_copied_oneTwo_threshold B wires qPos (balanced 0) ?_ dCap C size ε gap approx
  intro x
  rw [cliqueDecision_true]
  exact reads x

theorem paddedClique_in_PPoly_of_oneTwo_root_error_optimizers {p : Polynomial ℕ}
    (opt : OneTwoRootErrorOptimizers p) : PaddedClique ∈ PEqualNP.CircuitLowerBounds.PPoly := by
  obtain ⟨b, fixed⟩ := clique_fixed_size_of_oneTwo_root_error_optimizers opt
  exact paddedClique_in_PPoly_of_slices fixed

end PEqualNP.ResolutionCover.RationalSimulation
