import BalancedConnectedExtension
import BalancedWeights
import CodeBoardGap
import FixedSumOptimizers
import OccurrenceSparePorts

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.CircuitLowerBounds (PPoly L006)
open PEqualNP.Library (P NP L032)
open PEqualNP.PaddedClique (ksat3_in_PPoly_of_clique_slices)
open PEqualNP.PaddedClique.RawCliqueGraph (rawEdgeSlice edgeMaskAtWidth_correct)
open PEqualNP.PaddedClique.RawEdgeCompiler (polynomial_rawEdgeSlice)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open BinaryWeights (oneTwoProbe oneTwoProbe_range cliqueDecision)
open ConnectedGap (BoardConnected HasSpareComponents occurrence_has_spare_components)
open BalancedSlice (exists_balanced_connected_extension half_padding_count)
open ExplicitReal (Circuit eval)
open scoped BigOperators

/-- On the balanced binary layer, exactly half the rows have weight two. -/
def OneTwoBalancedMonotoneOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2/2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card≤3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : Circuit ↥B s) (ε : ℝ),
      DescriptionBound C (p.eval B.card) ∧ C.notGates = ∅ ∧ 1024*ε ≤ B.card ∧
      ∀ w, (∀ t, w t=1 ∨ w t=2) → (∑ t, w t) = ((B.card+B.card/2 : ℕ) : ℝ) →
        (∀ flags, Satisfies flags (perfectCNF B) → weightedScore w (point flags) ≤ eval C w C.output + ε) ∧
        ∃ flags, Satisfies flags (perfectCNF B) ∧ eval C w C.output ≤ weightedScore w (point flags) + ε

/-- One fixed connected balanced-weight board suffices for each clique slice.
Its oracle needs to be correct on that layer only. -/
theorem clique_fixed_size_of_balanced_optimizers {p : Polynomial ℕ} (opt : OneTwoBalancedMonotoneOptimizers p)
    (rows gates : Polynomial ℕ)
    (encodes : ∀ (n : ℕ) (k : Fin (n+1)) (h : ℕ), 2≤h →
      ∃ E : CliqueGapEncoding k h (2^h*rows.eval n) (gates.eval n),
        HasSpareComponents E.board ∧ E.board.card≤42*E.bonus ∧ 4≤E.bonus ∧
        ∀ x, (∑ t, oneTwoProbe E.wires (E.prepare x) t) = ((E.board.card+E.bonus : ℕ) : ℝ)) :
    ∃ b : Polynomial ℕ, ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k) := by
  classical
  let R : Polynomial ℕ := 32*(rows+1)*rows
  refine ⟨gates+optimizerGatePolynomial p R,?_⟩
  intro n k
  let L := (rows.eval n+1).log2
  let h := 3+L
  obtain ⟨E,spare,sourceCap,bonusFour,sourceTotal⟩ := encodes n k h (by dsimp [h]; omega)
  have sourceNonempty := E.gap.nonzero.trans_le E.gap.bonus_le
  obtain ⟨D,⟨extension⟩,lower,upper,even,connected,long,degree⟩ :=
    exists_balanced_connected_extension E.board sourceNonempty spare E.degree E.girth
  have original_le : E.board.card≤D.card := Finset.card_le_card extension.included
  have nonempty : D.card≠0 := by omega
  have sourceFour : 4≤E.board.card := bonusFour.trans E.gap.bonus_le
  have four : D.card≤4*E.board.card := by omega
  have rowCap : D.card≤4*(2^h*rows.eval n) := four.trans (Nat.mul_le_mul_left 4 E.rows)
  have rowsLt : rows.eval n < 2^(L+1) := (Nat.lt_succ_self _).trans Nat.lt_log2_self
  have power : D.card≤2^(2*h) := calc
    _ ≤ 4*(2^h*rows.eval n) := rowCap
    _ ≤ 4*(2^h*2^(L+1)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ rowsLt.le)
    _ = 2^(2*h) := by
      rw [show (4:ℕ)=2^2 by decide, ← pow_add 2 h (L+1), ← pow_add 2 2 (h+(L+1))]
      congr 1
      dsimp [h]
      omega
  have girth := noShort_of_card_le_pow nonempty (by decide : 0<2) power long
  have cap : D.card≤R.eval n := calc
    _ ≤ 4*(2^h*rows.eval n) := rowCap
    _ = 32*2^L*rows.eval n := by
      dsimp only [h]
      rw [pow_add, show (2:ℕ)^3=8 by decide]
      ring
    _ ≤ 32*(rows.eval n+1)*rows.eval n := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.log2_self_le (by omega)))
    _ = R.eval n := by simp [R, Polynomial.eval_mul]
  have available := half_padding_count (T:=E.board.card) (D:=D.card) lower even E.gap.bonus_le
  have room : D.card/2-E.bonus ≤ (D \ E.board).card := by
    rw [Finset.card_sdiff_of_subset extension.included]
    exact available.1
  obtain ⟨H,subset,card⟩ := Finset.exists_subset_card_eq room
  let wires := extension.probeWires H E.wires
  have fixedTotal (x : Edge n → Bool) :
      (∑ t, oneTwoProbe wires (E.prepare x) t) = ((D.card+D.card/2 : ℕ) : ℝ) := by
    rw [extension.probe_sum_extend H subset E.wires (E.prepare x), sourceTotal x]
    have half : E.bonus+H.card = D.card/2 := by omega
    have mass : E.board.card+E.bonus+(D.card-E.board.card)+H.card = D.card+D.card/2 := by omega
    exact_mod_cast mass
  let baseline := E.q+extension.addedScore H
  have baseline_le : baseline≤2*D.card := by
    have weight_le := extension.addedScore_le H
    have base := E.gap.base_le
    dsimp [baseline]
    omega
  have yes (x) (accepted : cliqueDecision k x = true) :
      ∃ flags, Satisfies flags (perfectCNF D) ∧
        (baseline:ℝ)+E.bonus ≤ weightedScore (oneTwoProbe wires (E.prepare x)) (point flags) := by
    obtain ⟨flags,valid,score⟩ := E.gap.yes x accepted
    refine ⟨extension.extend flags,extension.extend_satisfies valid,?_⟩
    rw [extension.probe_score_extend H E.wires (E.prepare x) _ (extension.extend_satisfies valid),
      extension.restrict_extend]
    dsimp [baseline]
    push_cast
    linarith only [score]
  have no (x) (rejected : cliqueDecision k x = false) (flags) (valid : Satisfies flags (perfectCNF D)) :
      weightedScore (oneTwoProbe wires (E.prepare x)) (point flags) ≤
        (baseline:ℝ)+3*E.bonus/4 := by
    have score := E.gap.no x rejected (extension.restrict flags) (extension.restrict_satisfies valid)
    rw [extension.probe_score_extend H E.wires (E.prepare x) flags valid]
    dsimp [baseline]
    push_cast
    linarith only [score]
  obtain ⟨s,C,ε,size,_,error,approx⟩ := opt D connected girth even degree (extension.satisfiable E.possible)
  have error_lt : ε < (E.bonus:ℝ)/8 := by
    have small : D.card≤127*E.bonus := by omega
    have capReal : (D.card:ℝ)≤127*(E.bonus:ℝ) := by exact_mod_cast small
    have positive : (0:ℝ)<E.bonus := by exact_mod_cast E.gap.nonzero
    linarith only [capReal,error,positive]
  simpa only [Polynomial.eval_add] using
    (cb_of_oneTwo_quarter_gap_on_probes (n:=n) (R:=R) (p:=p) E.gap.nonzero baseline_le
      (E.gap.bonus_le.trans original_le) yes no E.preprocessing cap size error_lt
      (fun x => approx _ (oneTwoProbe_range wires (E.prepare x)) (fixedTotal x)))

theorem np_subset_pPoly_iff_balanced_monotone_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, OneTwoBalancedMonotoneOptimizers p := by
  constructor
  · intro small
    obtain ⟨p,fixed⟩ := fixed_sum_optimizers_of_np_subset_pPoly small
    refine ⟨p,?_⟩
    intro B _ _ _ degree possible
    exact fixed B degree possible (B.card+B.card/2) (by omega)
  · rintro ⟨p,opt⟩
    obtain ⟨b,sliced⟩ := clique_fixed_size_of_balanced_optimizers opt encodingRows encodingGates
      (code_clique_gap_encodings_with_total HasSpareComponents occurrence_has_spare_components)
    apply PEqualNP.ResolutionCover.ClassBridge.np_subset_pPoly_of_npHard L032.2
    exact ksat3_in_PPoly_of_clique_slices sliced rawEdgeSlice polynomial_rawEdgeSlice
      (fun n x => edgeMaskAtWidth_correct (List.ofFn x) n List.length_ofFn)

theorem p_ne_np_of_no_balanced_monotone_optimizers
    (absent : ∀ p : Polynomial ℕ, ¬OneTwoBalancedMonotoneOptimizers p) : P ≠ NP := by
  intro equal
  have small : NP ⊆ PPoly := equal ▸ L006
  obtain ⟨p,opt⟩ := np_subset_pPoly_iff_balanced_monotone_optimizers.mp small
  exact absent p opt

end PEqualNP.ResolutionCover.RationalSimulation
