import ConstantErrorTransfer
import ComponentPorts
import BridgeGeometry
import BridgeRows

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (NP L032)
open PEqualNP.PaddedClique (ksat3_in_PPoly_of_clique_slices)
open PEqualNP.PaddedClique.RawCliqueGraph (rawEdgeSlice edgeMaskAtWidth_correct)
open PEqualNP.PaddedClique.RawEdgeCompiler (polynomial_rawEdgeSlice)
open PerfectCover (Triple perfectCNF incident)
open ConnectedGap ExplicitReal BinaryWeights Polytope

/-- A connected board of `T` triples has an optimizer with absolute error at
most `T/1024` on weights 1 and 2. -/
def OneTwoConnectedErrorOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2/2) B →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : ExplicitReal.Circuit ↥B s) (ε : ℝ),
      DescriptionBound C (p.eval B.card) ∧ 1024*ε ≤ B.card ∧
      ApproximatesOneTwo B (fun w => eval C w C.output) ε

private theorem extended_gap {ι κ : Type} {B : Finset Triple} {c q bonus : ℕ}
    {wires : ↥B → Bool ⊕ κ} {prepare : (ι → Bool) → κ → Bool} {test : (ι → Bool) → Bool}
    (port : Fin c → Label) (occurs : ∀ i, incident B (port i))
    (gap : OneTwoQuarterGap B wires prepare test q bonus) :
    (∀ x, test x = true → ∃ flags, Satisfies flags (perfectCNF (extendBoard B port)) ∧
      ((q+c+1 : ℕ):ℝ)+bonus ≤
        weightedScore (oneTwoProbe (extendWires B port wires) (prepare x)) (point flags)) ∧
    (∀ x, test x = false → ∀ flags, Satisfies flags (perfectCNF (extendBoard B port)) →
      weightedScore (oneTwoProbe (extendWires B port wires) (prepare x)) (point flags) ≤
        ((q+c+1 : ℕ):ℝ)+3*bonus/4) := by
  constructor
  · intro x yes
    obtain ⟨flags, valid, score⟩ := gap.yes x yes
    refine ⟨extendFlags B port flags, (extendFlags_satisfies_iff B port occurs flags).mpr valid, ?_⟩
    rw [score_extend_probe B port wires (prepare x) flags]
    push_cast
    linarith only [score]
  · intro x no flags valid
    let old := restrictFlags B port flags
    have oldValid : Satisfies old (perfectCNF B) := satisfies_restrictFlags B port occurs valid
    have score := gap.no x no old oldValid
    have same : extendFlags B port old = flags := extendFlags_restrictFlags B port occurs valid
    rw [← same, score_extend_probe B port wires (prepare x) old]
    push_cast
    linarith only [score]

/-- The connector adds at most two rows per original row plus one.
The resulting error is strictly below one eighth of the bonus. -/
theorem clique_fixed_size_of_oneTwo_connected_error_optimizers {p : Polynomial ℕ}
    (opt : OneTwoConnectedErrorOptimizers p) (rows gates : Polynomial ℕ)
    (encodes : ∀ (n : ℕ) (k : Fin (n+1)) (h : ℕ), 2≤h →
      ∃ E : CliqueGapEncoding k h (2^h*rows.eval n) (gates.eval n),
        HasSpareComponents E.board ∧ E.board.card≤42*E.bonus) :
    ∃ b : Polynomial ℕ, ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k) := by
  let R : Polynomial ℕ := 32*(rows+1)*rows
  refine ⟨gates+optimizerGatePolynomial p R, ?_⟩
  intro n k
  let L := (rows.eval n+1).log2
  let h := 3+L
  obtain ⟨E, spare, sourceCap⟩ := encodes n k h (by dsimp [h]; omega)
  obtain ⟨c, port, cBound, occurs, distinct, slack, separated, covers⟩ :=
    component_ports_exists E.board spare
  let D := extendBoard E.board port
  have positive : 0<E.board.card := E.gap.nonzero.trans_le E.gap.bonus_le
  have count : D.card = E.board.card+2*c+1 := extendBoard_card E.board port occurs
  have nonempty : D.card≠0 := by omega
  have four : D.card≤4*E.board.card := by omega
  have rowCap : D.card≤4*(2^h*rows.eval n) := four.trans (Nat.mul_le_mul_left 4 E.rows)
  have rowsLt : rows.eval n < 2^(L+1) :=
    (Nat.lt_succ_self _).trans Nat.lt_log2_self
  have power : D.card≤2^(2*h) := calc
    _ ≤ 4*(2^h*rows.eval n) := rowCap
    _ ≤ 4*(2^h*2^(L+1)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ rowsLt.le)
    _ = 2^(2*h) := by
      rw [show (4:ℕ)=2^2 by decide, ← pow_add 2 h (L+1), ← pow_add 2 2 (h+(L+1))]
      congr 1
      dsimp [h]
      omega
  have girth := noShort_of_card_le_pow nonempty (by decide : 0<2) power
    (extendBoard_noShort E.board port occurs separated E.girth)
  have cap : D.card≤R.eval n := calc
    _ ≤ 4*(2^h*rows.eval n) := rowCap
    _ = 32*2^L*rows.eval n := by
      dsimp only [h]
      rw [pow_add, show (2:ℕ)^3=8 by decide]
      ring
    _ ≤ 32*(rows.eval n+1)*rows.eval n := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.log2_self_le (by omega)))
    _ = R.eval n := by simp [R, Polynomial.eval_mul]
  have connected : BoardConnected D := extendBoard_connected E.board port covers
  have degree := extendBoard_degree E.board port occurs distinct slack E.degree
  have possible : Satisfiable (perfectCNF D) :=
    (extendBoard_satisfiable_iff E.board port occurs).mpr E.possible
  obtain ⟨s, C, ε, size, err, approx⟩ := opt D connected girth degree possible
  have error_lt : ε<(E.bonus:ℝ)/8 := by
    have small : D.card≤127*E.bonus := by
      have bonusPos := E.gap.nonzero
      omega
    have capReal : (D.card:ℝ)≤127*(E.bonus:ℝ) := by exact_mod_cast small
    have bonusPos : (0:ℝ)<E.bonus := by exact_mod_cast E.gap.nonzero
    linarith only [err, capReal, bonusPos]
  have qBound : E.q+c+1≤D.card := by
    have base := E.gap.base_le
    omega
  have bonusBound : E.bonus≤D.card := by
    have base := E.gap.bonus_le
    omega
  obtain ⟨yes, no⟩ := extended_gap port occurs E.gap
  simpa only [Polynomial.eval_add] using
    (cb_of_oneTwo_quarter_gap_explicit (n:=n) (R:=R) (p:=p) E.gap.nonzero qBound bonusBound
      yes no E.preprocessing cap size error_lt approx)

theorem connected_error_optimizers_of_np_subset_pPoly (small : NP ⊆ PPoly) :
    ∃ p : Polynomial ℕ, OneTwoConnectedErrorOptimizers p := by
  obtain ⟨p, exactOptimizer⟩ := exact_optimizers_of_ksat3_in_PPoly (small L032.1)
  refine ⟨p, ?_⟩
  intro B _ _ degree possible
  obtain ⟨s, C, size, exactEval⟩ := exactOptimizer B degree possible
  exact ⟨s, C, 0, size, by norm_num, exactEval⟩

theorem np_subset_pPoly_of_connected_error_optimizers {p : Polynomial ℕ}
    (opt : OneTwoConnectedErrorOptimizers p) (rows gates : Polynomial ℕ)
    (encodes : ∀ (n : ℕ) (k : Fin (n+1)) (h : ℕ), 2≤h →
      ∃ E : CliqueGapEncoding k h (2^h*rows.eval n) (gates.eval n),
        HasSpareComponents E.board ∧ E.board.card≤42*E.bonus) :
    NP ⊆ PPoly := by
  obtain ⟨b, fixed⟩ := clique_fixed_size_of_oneTwo_connected_error_optimizers opt rows gates encodes
  apply PEqualNP.ResolutionCover.ClassBridge.np_subset_pPoly_of_npHard L032.2
  exact ksat3_in_PPoly_of_clique_slices fixed rawEdgeSlice polynomial_rawEdgeSlice
    (fun n x => edgeMaskAtWidth_correct (List.ofFn x) n List.length_ofFn)

end PEqualNP.ResolutionCover.RationalSimulation
