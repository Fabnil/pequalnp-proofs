import NPOneTwoEquivalence

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP L032)
open PEqualNP.PaddedClique (ksat3_in_PPoly_of_clique_slices)
open PEqualNP.PaddedClique.RawCliqueGraph (rawEdgeSlice edgeMaskAtWidth_correct)
open PEqualNP.PaddedClique.RawEdgeCompiler (polynomial_rawEdgeSlice)
open PerfectCover (Triple perfectCNF)
open ExplicitReal BinaryWeights Polytope

theorem cmp_polarized_code {ι I : Type} {m g : ℕ} {encode : (ι → Bool) → Fin m → Bool}
    (compiled : Cmp ι (Fin m) g encode) (coordinate : I → Fin m) :
    Cmp ι (I × Bool) (g+2*m) (fun x p => encode x (coordinate p.1) == p.2) := by
  have bit (p : Fin m × Bool) : Cb (Fin m) 1 (fun x => x p.1 == p.2) := by
    rcases p with ⟨i, a⟩
    cases a
    · simpa using Cb.not (Cb.var i)
    · simpa using (Cb.var i).mono (by decide : 0≤1)
  have both : Cmp (Fin m) (Fin m × Bool) (2*m) (fun x p => x p.1 == p.2) := by
    simpa [Fintype.card_prod, Nat.mul_comm] using Cmp.ofBits bit
  have taps := Cmp.wire (fun p : I × Bool => (coordinate p.1,p.2))
  simpa only [Nat.add_zero] using Cmp.comp (Cmp.comp compiled both) taps

/-- A board of T triples admits absolute score error T/1024. -/
def OneTwoLinearErrorOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), NoShort (B.card.log2/2) B →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : ExplicitReal.Circuit ↥B s) (ε : ℝ),
      DescriptionBound C (p.eval B.card) ∧ 1024*ε ≤ B.card ∧
      ApproximatesOneTwo B (fun w => eval C w C.output) ε

/-- The prescribed Boolean preprocessing produces probe weights. A yes
input attains the full bonus, and a no input loses at least a quarter. -/
structure OneTwoQuarterGap {ι κ : Type} (B : Finset Triple) (wires : ↥B → Bool ⊕ κ)
    (prepare : (ι → Bool) → κ → Bool) (test : (ι → Bool) → Bool) (q bonus : ℕ) : Prop where
  nonzero : 0<bonus
  base_le : q≤B.card
  bonus_le : bonus≤B.card
  input_le : B.card≤84*bonus
  yes : ∀ x, test x = true → ∃ flags, Satisfies flags (perfectCNF B) ∧
    (q:ℝ)+bonus ≤ weightedScore (oneTwoProbe wires (prepare x)) (point flags)
  no : ∀ x, test x = false → ∀ flags, Satisfies flags (perfectCNF B) →
    weightedScore (oneTwoProbe wires (prepare x)) (point flags) ≤ (q:ℝ)+3*bonus/4

/-- Compile a quarter-gap decision using an optimizer certified on the prepared weights. -/
theorem cb_of_oneTwo_quarter_gap_on_probes {ι κ : Type} {s n g q bonus : ℕ}
    {B : Finset Triple} {wires : ↥B → Bool ⊕ κ}
    {prepare : (ι → Bool) → κ → Bool} {test : (ι → Bool) → Bool}
    {p R : Polynomial ℕ} {C : ExplicitReal.Circuit ↥B s}
    (positive : 0<bonus) (base_le : q≤2*B.card) (bonus_le : bonus≤B.card)
    (yes : ∀ x, test x = true → ∃ flags, Satisfies flags (perfectCNF B) ∧
      (q:ℝ)+bonus ≤ weightedScore (oneTwoProbe wires (prepare x)) (point flags))
    (no : ∀ x, test x = false → ∀ flags, Satisfies flags (perfectCNF B) →
      weightedScore (oneTwoProbe wires (prepare x)) (point flags) ≤ (q:ℝ)+3*bonus/4)
    (prep : Cmp ι κ g prepare) (arity : B.card≤R.eval n)
    (size : DescriptionBound C (p.eval B.card)) {ε : ℝ} (error_lt : ε<(bonus:ℝ)/8)
    (approx : ∀ x, let w := oneTwoProbe wires (prepare x)
      (∀ flags, Satisfies flags (perfectCNF B) → weightedScore w (point flags) ≤ eval C w C.output + ε) ∧
      ∃ flags, Satisfies flags (perfectCNF B) ∧ eval C w C.output ≤ weightedScore w (point flags) + ε) :
    Cb ι (g+(optimizerGatePolynomial p R).eval n) test := by
  let t := 4*B.card+1
  let numerator := 8*q+7*bonus
  have rows : 1≤B.card := positive.trans_le bonus_le
  have large : 32*B.card≤2^t := by
    by_cases one : B.card = 1
    · norm_num [t, one]
    · calc
        _ ≤ 32*2^B.card := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
        _ = 2^(5+B.card) := by rw [pow_add]; norm_num
        _ ≤ 2^t := Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
  have numerator_le : numerator≤2^t := by
    exact (show numerator≤32*B.card by dsimp [numerator]; omega).trans large
  have denominator_le : 8≤2^t := by
    have three : 3≤t := by dsimp [t]; omega
    exact Nat.pow_le_pow_right (by decide : 0<2) three
  obtain ⟨decision, compiled, decides⟩ := cb_oneTwo_fraction wires C (p.eval B.card) t
    size (numerator:ℤ) 8 (by decide) (by simpa using numerator_le) denominator_le
  have compiled' : Cb κ ((optimizerGatePolynomial p R).eval n) decision := by
    refine cb_mono_optimizerGatePolynomial arity size (le_refl t) ?_
    simpa only [Fintype.card_coe] using compiled
  refine Cb.congr (Cb.comp prep compiled') ?_
  intro x
  rw [Bool.eq_iff_iff, decides]
  have threshold : ((numerator:ℤ):ℝ)/((8:ℕ):ℝ) = (q:ℝ)+7*(bonus:ℝ)/8 := by
    dsimp [numerator]
    push_cast
    ring
  rw [threshold]
  obtain ⟨below, flags, valid, above⟩ := approx x
  constructor
  · intro accepts
    cases polarity : test x with
    | false =>
      have small := no x polarity flags valid
      exfalso
      linarith
    | true => rfl
  · intro accepts
    obtain ⟨witness, legal, high⟩ := yes x accepts
    have score := below witness legal
    linarith

/-- An optimizer certified on all two-weight inputs also works on the prepared weights. -/
theorem cb_of_oneTwo_quarter_gap_explicit {ι κ : Type} {s n g q bonus : ℕ}
    {B : Finset Triple} {wires : ↥B → Bool ⊕ κ}
    {prepare : (ι → Bool) → κ → Bool} {test : (ι → Bool) → Bool}
    {p R : Polynomial ℕ} {C : ExplicitReal.Circuit ↥B s}
    (positive : 0<bonus) (base_le : q≤B.card) (bonus_le : bonus≤B.card)
    (yes : ∀ x, test x = true → ∃ flags, Satisfies flags (perfectCNF B) ∧
      (q:ℝ)+bonus ≤ weightedScore (oneTwoProbe wires (prepare x)) (point flags))
    (no : ∀ x, test x = false → ∀ flags, Satisfies flags (perfectCNF B) →
      weightedScore (oneTwoProbe wires (prepare x)) (point flags) ≤ (q:ℝ)+3*bonus/4)
    (prep : Cmp ι κ g prepare) (arity : B.card≤R.eval n)
    (size : DescriptionBound C (p.eval B.card)) {ε : ℝ} (error_lt : ε<(bonus:ℝ)/8)
    (approx : ApproximatesOneTwo B (fun w => eval C w C.output) ε) :
    Cb ι (g+(optimizerGatePolynomial p R).eval n) test :=
  cb_of_oneTwo_quarter_gap_on_probes positive (by omega) bonus_le yes no prep arity size error_lt
    (fun x => approx (oneTwoProbe wires (prepare x)) (oneTwoProbe_range wires (prepare x)))

theorem cb_of_oneTwo_quarter_gap {ι κ : Type} {s n g q bonus : ℕ}
    {B : Finset Triple} {wires : ↥B → Bool ⊕ κ}
    {prepare : (ι → Bool) → κ → Bool} {test : (ι → Bool) → Bool}
    {p R : Polynomial ℕ} {C : ExplicitReal.Circuit ↥B s}
    (separation : OneTwoQuarterGap B wires prepare test q bonus)
    (prep : Cmp ι κ g prepare) (arity : B.card≤R.eval n)
    (size : DescriptionBound C (p.eval B.card)) {ε : ℝ} (err : 1024*ε ≤ B.card)
    (approx : ApproximatesOneTwo B (fun w => eval C w C.output) ε) :
    Cb ι (g+(optimizerGatePolynomial p R).eval n) test := by
  have error_lt : ε<(bonus:ℝ)/8 := by
    have positive : (0:ℝ)<bonus := by exact_mod_cast separation.nonzero
    have small : (B.card:ℝ)≤84*(bonus:ℝ) := by exact_mod_cast separation.input_le
    linarith
  exact cb_of_oneTwo_quarter_gap_explicit separation.nonzero separation.base_le
    separation.bonus_le separation.yes separation.no prep arity size error_lt approx

/-- A fixed board and its preprocessing circuit for one clique slice. -/
structure CliqueGapEncoding {n : ℕ} (k : Fin (n+1)) (h rowCap gateCap : ℕ) where
  Ports : Type
  board : Finset Triple
  wires : ↥board → Bool ⊕ Ports
  prepare : (Edge n → Bool) → Ports → Bool
  q : ℕ
  bonus : ℕ
  rows : board.card≤rowCap
  girth : NoShort h board
  degree : ∀ i j, (degreeFiber board i j).card≤3
  possible : Satisfiable (perfectCNF board)
  preprocessing : Cmp (Edge n) Ports gateCap prepare
  gap : OneTwoQuarterGap board wires prepare (cliqueDecision k) q bonus

/-- Exponential cost in the prescribed girth suffices. Set the girth
logarithmically in the polynomial part of the row bound. -/
theorem clique_fixed_size_of_oneTwo_linear_optimizers {p : Polynomial ℕ}
    (opt : OneTwoLinearErrorOptimizers p) (rows gates : Polynomial ℕ)
    (encodes : ∀ (n : ℕ) (k : Fin (n+1)) (h : ℕ), 2≤h →
      Nonempty (CliqueGapEncoding k h (2^h*rows.eval n) (gates.eval n))) :
    ∃ b : Polynomial ℕ, ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k) := by
  let R : Polynomial ℕ := 4*(rows+1)*rows
  refine ⟨gates+optimizerGatePolynomial p R, ?_⟩
  intro n k
  let L := (rows.eval n+1).log2
  let h := 2+L
  obtain ⟨encoding⟩ := encodes n k h (by dsimp [h]; omega)
  have nonempty : 0<encoding.board.card := encoding.gap.nonzero.trans_le encoding.gap.bonus_le
  have power : encoding.board.card≤2^(2*h) := calc
    _ ≤ 2^h*rows.eval n := encoding.rows
    _ ≤ 2^h*2^(L+1) := by
      have cap : rows.eval n < 2^(L+1) :=
        (Nat.lt_succ_self _).trans Nat.lt_log2_self
      gcongr
    _ = 2^(h+(L+1)) := by rw [pow_add 2 h (L+1)]
    _ ≤ 2^(2*h) := Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega)
  have girth := noShort_of_card_le_pow nonempty.ne' (by decide : 0<2) power encoding.girth
  have cap : encoding.board.card≤R.eval n := calc
    _ ≤ 2^h*rows.eval n := encoding.rows
    _ = 4*2^L*rows.eval n := by dsimp [h]; rw [pow_add]; norm_num
    _ ≤ 4*(rows.eval n+1)*rows.eval n := by
      gcongr
      exact Nat.log2_self_le (by omega)
    _ = R.eval n := by simp [R, Polynomial.eval_mul]
  obtain ⟨s, C, ε, size, err, approx⟩ :=
    opt encoding.board girth encoding.degree encoding.possible
  simpa only [Polynomial.eval_add] using
    cb_of_oneTwo_quarter_gap encoding.gap encoding.preprocessing cap size err approx

theorem linear_error_optimizers_of_np_subset_pPoly (small : NP ⊆ PPoly) :
    ∃ p : Polynomial ℕ, OneTwoLinearErrorOptimizers p := by
  obtain ⟨p, exactOptimizer⟩ := exact_optimizers_of_ksat3_in_PPoly (small L032.1)
  refine ⟨p, ?_⟩
  intro B _ degree possible
  obtain ⟨s, C, size, exactEval⟩ := exactOptimizer B degree possible
  exact ⟨s, C, 0, size, by norm_num, exactEval⟩

end PEqualNP.ResolutionCover.RationalSimulation
