import NPOneTwoEquivalence

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.MonotoneMatching (Edge clique_weight_board)
open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP L032)
open PEqualNP.PaddedClique (ksat3_in_PPoly_of_clique_slices)
open PEqualNP.PaddedClique.RawCliqueGraph (rawEdgeSlice edgeMaskAtWidth_correct)
open PEqualNP.PaddedClique.RawEdgeCompiler (polynomial_rawEdgeSlice)
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies noShort_matchingCopies
  degree_matchingCopies)
open ExplicitReal BinaryWeights

/-- For positive d, the allowed absolute error is T^(1-1/d).
The prescribed logarithmic girth coefficient is a/(a*d+1). -/
def OneTwoPowerErrorOptimizers (d a : ℕ) (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), NoShort (a*B.card.log2/(a*d+1)) B →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : ExplicitReal.Circuit ↥B s) (ε : ℝ),
      DescriptionBound C (p.eval B.card) ∧ ε^d ≤ (B.card:ℝ)^(d-1) ∧
      ApproximatesOneTwo B (fun w => eval C w C.output) ε

private def copiesForError (d T : ℕ) : ℕ := 2^d*T^(d-1)+1

private theorem copies_bound {d T : ℕ} (dPos : 0<d) (positive : 0<T) :
    copiesForError d T*T ≤ (2^d+1)*T^d := by
  have pp : 1≤T^(d-1) := Nat.pow_pos positive
  have cap : copiesForError d T ≤ (2^d+1)*T^(d-1) := by
    rw [copiesForError, Nat.add_mul, Nat.one_mul]
    omega
  calc
    _ ≤ ((2^d+1)*T^(d-1))*T := Nat.mul_le_mul_right _ cap
    _ = (2^d+1)*T^d := by rw [Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel dPos]

private theorem copies_gap {d T : ℕ} {ε : ℝ} (dPos : 0<d)
    (err : ε^d ≤ ((copiesForError d T*T : ℕ):ℝ)^(d-1)) :
    2*ε < (copiesForError d T:ℝ) := by
  let r := copiesForError d T
  have positive : (0:ℝ)<r := by dsimp [r, copiesForError]; positivity
  have gap : (2:ℝ)^d*(T:ℝ)^(d-1) < (r:ℝ) := by
    dsimp [r, copiesForError]
    push_cast
    linarith
  have separated : (2:ℝ)^d*((r:ℝ)*(T:ℝ))^(d-1) < (r:ℝ)^d := calc
    _ = (r:ℝ)^(d-1)*((2:ℝ)^d*(T:ℝ)^(d-1)) := by rw [mul_pow]; ring
    _ < (r:ℝ)^(d-1)*(r:ℝ) := mul_lt_mul_of_pos_left gap (pow_pos positive _)
    _ = (r:ℝ)^d := by rw [← pow_succ, Nat.sub_add_cancel dPos]
  by_contra! overlap
  have upper := mul_le_mul_of_nonneg_left err (by positivity : (0:ℝ)≤2^d)
  have lower := pow_le_pow_left₀ positive.le overlap d
  rw [mul_pow] at lower
  exact (lower.trans (by simpa only [Nat.cast_mul, r] using upper)).not_gt separated

private theorem board_bound_exponent {n h T : ℕ}
    (upper : T≤5880*2^h*(n+1)^2) : T≤2^(h+15+2*(n+1).log2) := by
  let L := (n+1).log2
  have power : n+1 ≤ 2^(L+1) := Nat.le_of_lt Nat.lt_log2_self
  calc
    T ≤ 5880*2^h*(n+1)^2 := upper
    _ ≤ 2^13*2^h*(2^(L+1))^2 := by gcongr; norm_num
    _ = 2^(13+h+(L+1)*2) := by
      rw [pow_add 2 (13+h) ((L+1)*2), pow_add 2 13 h, pow_mul 2 (L+1) 2]
    _ = 2^(h+15+2*L) := by congr 1; omega

private theorem noShort_of_scaled_log {B : Finset Triple} {a c h : ℕ}
    (cPos : 0<c) (bound : a*B.card.log2≤c*h) (girth : NoShort h B) :
    NoShort (a*B.card.log2/c) B := by
  have small : a*B.card.log2/c ≤ h := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul cPos, Nat.succ_mul, Nat.mul_comm h c]
    omega
  exact fun l hl => girth l (hl.trans small)

/-- Copies realize any fixed power-error exponent strictly below one,
with tunable logarithmic incidence girth. -/
theorem clique_fixed_size_of_oneTwo_power_error_optimizers {d a : ℕ} (dPos : 0<d)
    {p : Polynomial ℕ} (opt : OneTwoPowerErrorOptimizers d a p) :
    ∃ b : Polynomial ℕ, ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k) := by
  let c := a*(16*d+1)+2
  let b := 2*a*d
  let base : Polynomial ℕ := Polynomial.C (5880*2^c)*(Polynomial.X+1)^(b+2)
  let T : Polynomial ℕ := Polynomial.C (2^d+1)*base^d
  refine ⟨optimizerGatePolynomial p T, ?_⟩
  intro n k
  let L := (n+1).log2
  let h := c+b*L
  have hTwo : 2≤h := by dsimp [h, c]; omega
  obtain ⟨B, wires, q, _, upper, girth, degree, possible, qPos, balanced, reads⟩ :=
    clique_weight_board k h hTwo
  have qLe : q ≤ B.card := (balanced 0).symm ▸ Finset.card_image_le
  have basePos : 0<B.card := qPos.trans_le qLe
  let r := copiesForError d B.card
  let D := matchingCopies r B
  have rPos : 0<r := by dsimp [r, copiesForError]; omega
  have dCard : D.card = r*B.card := card_matchingCopies r B
  have dNonempty : D.card ≠ 0 := by rw [dCard]; exact (Nat.mul_pos rPos basePos).ne'
  have growth : D.card ≤ (2^d+1)*B.card^d := dCard ▸ copies_bound dPos basePos
  have baseCap : B.card ≤ base.eval n := calc
    B.card ≤ 5880*2^h*(n+1)^2 := upper
    _ = (5880*2^c)*(2^L)^b*(n+1)^2 := by
      have power : (2:ℕ)^(b*L) = (2^L)^b := by rw [Nat.mul_comm b L, pow_mul]
      dsimp only [h]
      rw [pow_add, power]
      ring
    _ ≤ (5880*2^c)*(n+1)^b*(n+1)^2 := by
      gcongr
      exact Nat.log2_self_le (by omega)
    _ = base.eval n := by simp [base, Polynomial.eval_mul, Polynomial.eval_pow, pow_add, Nat.mul_assoc]
  have dCap : D.card ≤ T.eval n := by
    rw [show T.eval n = (2^d+1)*(base.eval n)^d by simp [T, Polynomial.eval_mul, Polynomial.eval_pow]]
    exact growth.trans (by gcongr)
  let u := h+15+2*L
  have expCap : D.card ≤ 2^(d+1+u*d) := calc
    D.card ≤ (2^d+1)*B.card^d := growth
    _ ≤ 2^(d+1)*(2^u)^d := by
      have factor : 2^d+1≤2^(d+1) := by
        rw [pow_succ]
        have := Nat.two_pow_pos d
        omega
      have basePower : B.card ≤ 2^u := board_bound_exponent upper
      gcongr
    _ = 2^(d+1+u*d) := by rw [pow_add 2 (d+1) (u*d), pow_mul 2 u d]
  have logCap : D.card.log2 ≤ d+1+u*d := by
    have strict := (Nat.log2_lt dNonempty).2
      (expCap.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
    omega
  have hBudget : h = a*(d*(15+2*L)+d+1)+2 := by
    dsimp [h, c, b]
    ring
  have weighted : a*D.card.log2 ≤ (a*d+1)*h := calc
    _ ≤ a*(d+1+u*d) := Nat.mul_le_mul_left _ logCap
    _ = a*d*h + a*(d*(15+2*L)+d+1) := by dsimp [u]; ring
    _ ≤ a*d*h+h := Nat.add_le_add_left (by rw [hBudget]; omega) _
    _ = _ := by ring
  have joinedGirth := noShort_of_scaled_log (by omega : 0<a*d+1) weighted
    (noShort_matchingCopies r girth)
  obtain ⟨s, C, ε, size, error, approx⟩ :=
    opt D joinedGirth (degree_matchingCopies r B degree) (copies_satisfiable r B possible)
  have gap : 2*ε < (r:ℝ) := copies_gap dPos (by rwa [dCard] at error)
  refine cb_of_copied_oneTwo_threshold B wires qPos (balanced 0) ?_ dCap C size ε gap approx
  intro x
  rw [cliqueDecision_true]
  exact reads x

theorem np_subset_pPoly_iff_power_error_optimizers {d a : ℕ} (dPos : 0<d) :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, OneTwoPowerErrorOptimizers d a p := by
  constructor
  · intro h
    obtain ⟨p, exactCircuit⟩ := exact_optimizers_of_ksat3_in_PPoly (h L032.1)
    refine ⟨p, ?_⟩
    intro B _ degree possible
    obtain ⟨s, C, size, exactEval⟩ := exactCircuit B degree possible
    exact ⟨s, C, 0, size, by rw [zero_pow dPos.ne']; positivity, exactEval⟩
  · rintro ⟨p, optimizer⟩
    obtain ⟨b, fixed⟩ := clique_fixed_size_of_oneTwo_power_error_optimizers dPos optimizer
    apply PEqualNP.ResolutionCover.ClassBridge.np_subset_pPoly_of_npHard L032.2
    exact ksat3_in_PPoly_of_clique_slices fixed rawEdgeSlice polynomial_rawEdgeSlice
      (fun n x => edgeMaskAtWidth_correct (List.ofFn x) n List.length_ofFn)

theorem p_ne_np_of_no_power_error_optimizers {d a : ℕ} (dPos : 0<d)
    (absent : ∀ p : Polynomial ℕ, ¬ OneTwoPowerErrorOptimizers d a p) : P ≠ NP := by
  intro equal
  have inclusion : NP ⊆ PPoly := equal ▸ PEqualNP.CircuitLowerBounds.L006
  obtain ⟨p, opt⟩ := (np_subset_pPoly_iff_power_error_optimizers dPos).mp inclusion
  exact absent p opt

end PEqualNP.ResolutionCover.RationalSimulation
