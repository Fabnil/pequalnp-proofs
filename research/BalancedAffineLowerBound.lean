import AffineMaximumCounting
import CodeBoardGap
import RotatedProbes
import ExtendAffineProbe
import OccurrenceSparePorts
import CliqueColorRobustMatching

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.PaddedClique.DistanceCode (distance rotatedWord rotated_agreement_lt)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open BinaryWeights (oneTwoProbe oneTwoProbe_range enabled)
open ConnectedGap (BoardConnected HasSpareComponents occurrence_has_spare_components)
open CliqueValue (edgeCard)
open RationalSimulation (SingletonCodeBoard singleton_code_board_with CodeMark codedProbe codeAgreement
  encodingRows noShort_of_card_le_pow)
open scoped BigOperators

def BalancedInput (B : Finset Triple) (w : ↥B → ℝ) : Prop :=
  (∀ t, w t=1 ∨ w t=2) ∧ (∑ t, w t) = ((B.card+B.card/2 : ℕ) : ℝ)

def ApproximatesBalanced (B : Finset Triple) (F : (↥B → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ w, BalancedInput B w →
    (∀ flags, Satisfies flags (perfectCNF B) → weightedScore w (point flags) ≤ F w+ε) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧ F w ≤ weightedScore w (point flags)+ε

private theorem sum_rotatedProbes {n h : ℕ} (E : SingletonCodeBoard n h)
    (group : Fin 256 → Edge n → Bool) (t : ↥E.board) :
    (∑ j, codedProbe E.wires (fun i => E.enc (group j) i.1) t) =
      ∑ j, codedProbe E.wires (rotatedWord (fun a => E.enc (group a)) j) t := by
  classical
  cases wire : E.wires t with
  | inl b => simp only [codedProbe, oneTwoProbe, point, enabled, wire, Sum.elim_inl]
  | inr p =>
    let offset : Fin 256 := ⟨p.1.2.1.val%256, Nat.mod_lt _ (by decide)⟩
    let f (j : Fin 256) : ℝ := 1 + if E.enc (group j) p.1.1 == p.2 then 1 else 0
    simp only [codedProbe, oneTwoProbe, enabled, wire, Sum.elim_inr, point, rotatedWord]
    change (∑ j, f j) = ∑ j, f (j+offset)
    exact (Equiv.sum_comp (Equiv.addRight offset) f).symm

noncomputable def affineBoardSizeBound : Polynomial ℕ := 32*(encodingRows+1)*encodingRows

/-- The shared code board for lower bounds on the balanced layer. -/
theorem exists_balanced_code_board (n : ℕ) (nPositive : 0<n) :
    ∃ (E : SingletonCodeBoard n (3+(encodingRows.eval n+1).log2)) (D : Finset Triple)
      (_ : PEqualNP.ResolutionCover.ConnectedGap.FixedCoverExtension E.board D) (H : Finset Triple),
      n≤D.card ∧ D.card≤affineBoardSizeBound.eval n ∧ D.card≤127*E.bonus ∧
      E.bonus≤D.card/2 ∧ Even D.card ∧ BoardConnected D ∧ NoShort (D.card.log2/2) D ∧
      (∀ i j, (degreeFiber D i j).card≤3) ∧ H ⊆ D \ E.board ∧ H.card=D.card/2-E.bonus := by
  classical
  let L := (encodingRows.eval n+1).log2
  let h := 3+L
  obtain ⟨E,spare⟩ := singleton_code_board_with HasSpareComponents occurrence_has_spare_components
    n h nPositive (by dsimp [h]; omega)
  have positive : 0<E.board.card := by have := E.bonus_ge; have := E.bonus_le; omega
  obtain ⟨D,extension,H,lower,upper,even,connected,long,degree,subset,heavy⟩ :=
    exists_balanced_affine_extension E.board positive spare E.degree E.girth E.bonus E.bonus_le
  have sourceFour : 4≤E.board.card := E.bonus_ge.trans E.bonus_le
  have four : D.card≤4*E.board.card := by omega
  have nonempty : D.card≠0 := by
    have original := Finset.card_le_card extension.included
    omega
  have rowCap : D.card≤4*(2^h*encodingRows.eval n) := four.trans (Nat.mul_le_mul_left 4 E.rows)
  have rowsLt : encodingRows.eval n < 2^(L+1) :=
    (Nat.lt_succ_self _).trans Nat.lt_log2_self
  have power : D.card≤2^(2*h) := calc
    _ ≤ 4*(2^h*encodingRows.eval n) := rowCap
    _ ≤ 4*(2^h*2^(L+1)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ rowsLt.le)
    _ = 2^(2*h) := by
      rw [show (4:ℕ)=2^2 by decide, ← pow_add 2 h (L+1), ← pow_add 2 2 (h+(L+1))]
      congr 1
      dsimp [h]
      omega
  have girth := noShort_of_card_le_pow nonempty (by decide : 0<2) power long
  have cap : D.card≤affineBoardSizeBound.eval n := calc
    _ ≤ 4*(2^h*encodingRows.eval n) := rowCap
    _ = 32*2^L*encodingRows.eval n := by
      dsimp only [h]
      rw [pow_add, show (2:ℕ)^3=8 by decide]
      ring
    _ ≤ 32*(encodingRows.eval n+1)*encodingRows.eval n := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.log2_self_le (by omega)))
    _ = affineBoardSizeBound.eval n := by simp [affineBoardSizeBound, Polynomial.eval_mul]
  have enough : E.bonus ≤ D.card/2 := by have := E.bonus_le; omega
  have close : D.card≤127*E.bonus := by
    have size := E.row_bonus
    have bonus := E.bonus_ge
    omega
  have count : E.R≤Fintype.card (CodeMark E.c E.R) := by
    have size : E.R≤E.c*(E.R*2) := calc
      _ ≤ E.R*2 := by omega
      _ ≤ _ := by
        simpa only [one_mul] using Nat.mul_le_mul_right (E.R*2) (show 1≤E.c by have := E.c_ge; omega)
    simpa [CodeMark, Fintype.card_prod, Fintype.card_bool] using size
  have mark_le : Fintype.card (CodeMark E.c E.R) ≤ E.bonus := by
    rw [E.bonus_eq]
    simpa only [one_mul] using Nat.mul_le_mul_right _ (show 1≤E.s from E.switch_pos)
  have grow : n≤D.card := E.copies_ge.trans (count.trans (mark_le.trans (E.bonus_le.trans
    (Finset.card_le_card extension.included))))
  exact ⟨E,D,extension,H,grow,cap,close,enough,even,connected,girth,degree,subset,heavy⟩

/-- The balanced-weight layer already requires exponentially many terms in an
explicit maximum of affine forms, even with arbitrary real coefficients. -/
theorem exists_balanced_affine_lower_bound (n : ℕ) (large : 65536≤n) :
    ∃ D : Finset Triple, D.card≤affineBoardSizeBound.eval n ∧ Even D.card ∧ BoardConnected D ∧
      NoShort (D.card.log2/2) D ∧ (∀ i j, (degreeFiber D i j).card≤3) ∧ Satisfiable (perfectCNF D) ∧
      ∀ (F : (↥D → ℝ) → ℝ) (ε : ℝ) (terms : ℕ), 1024*ε≤D.card →
        ApproximatesBalanced D F ε → AffineMaximumOn (BalancedInput D) F terms →
          2^(n.choose 2) ≤ 255*terms := by
  classical
  obtain ⟨E,D,extension,H,_,cap,close,enough,even,connected,girth,degree,subset,heavy⟩ :=
    exists_balanced_code_board n (by omega)
  refine ⟨D,cap,even,connected,girth,degree,extension.satisfiable E.possible,?_⟩
  intro F ε terms radius approx representation
  let query (z : CodeMark E.c E.R → Bool) := extension.extendInputWeights H (codedProbe E.wires z)
  have onLayer (z : CodeMark E.c E.R → Bool) : BalancedInput D (query z) :=
    extension.balanced_extendInputWeights H subset heavy enough (codedProbe E.wires z)
      (oneTwoProbe_range E.wires (fun p => z p.1 == p.2)) (E.probe_total z)
  have capReal : (D.card:ℝ)≤127*(E.bonus:ℝ) := by exact_mod_cast close
  have loss : 2*ε≤127*(E.bonus:ℝ)/512 := by linarith only [radius,capReal]
  let baseline : ℝ := (E.q:ℝ) + (extension.addedScore H:ℝ)
  let threshold : ℝ := baseline + (E.bonus:ℝ)-ε
  let high (x : Edge n → Bool) := query (fun i => E.enc x i.1)
  have above (x : Edge n → Bool) : BalancedInput D (high x) ∧ threshold≤F (high x) := by
    refine ⟨onLayer _,?_⟩
    obtain ⟨flags,fit,score⟩ := E.diagonal x
    let new := extension.extend flags
    have newFit := extension.extend_satisfies fit
    have maximum := (approx (high x) (onLayer _)).1 new newFit
    change weightedScore (extension.extendInputWeights H (codedProbe E.wires (fun i => E.enc x i.1)))
      (point new) ≤ F (high x)+ε at maximum
    rw [extension.extendInputWeights_score H _ new newFit, extension.restrict_extend, score] at maximum
    dsimp [threshold, baseline]
    linarith only [maximum]
  have encoder_inj : Function.Injective E.enc := by
    intro x y same
    by_contra distinct
    have dist := E.apart x y distinct
    rw [same] at dist
    have positive := E.c_ge
    simp [distance] at dist
    omega
  have mixed (group : Fin 256 ↪ (Edge n → Bool)) : ∃ low : Fin 256 → ↥D → ℝ,
      (∀ j, BalancedInput D (low j) ∧ F (low j)<threshold) ∧
        ∀ t : ↥D, (∑ j, high (group j) t) = ∑ j, low j t := by
    let view : Fin 256 → Fin E.c → Bool := E.enc ∘ group
    let low (j : Fin 256) := query (rotatedWord view j)
    refine ⟨low,?_,?_⟩
    · intro j
      refine ⟨onLayer _,?_⟩
      obtain ⟨flags,fit,value⟩ := (approx (low j) (onLayer _)).2
      obtain ⟨y,read⟩ := E.score_of_cover (extension.restrict flags) (extension.restrict_satisfies fit)
      have markLoss : 512 * codeAgreement (E.enc y) (rotatedWord view j) <
          385*Fintype.card (CodeMark E.c E.R) :=
        rotated_agreement_lt view (encoder_inj.comp group.injective) j (E.enc y)
          (large.trans E.copies_ge) (by have := E.c_ge; omega)
          (fun a neq => E.apart _ _ (fun eq => neq (congrArg E.enc eq)))
      have realLoss : (512:ℝ) * codeAgreement (E.enc y) (rotatedWord (r:=E.R) view j) <
          385*Fintype.card (CodeMark E.c E.R) := by exact_mod_cast markLoss
      have scaled := mul_lt_mul_of_pos_left realLoss (show (0:ℝ)<E.s from by exact_mod_cast E.switch_pos)
      have bonus_eq : (E.bonus:ℝ) = (E.s:ℝ)*Fintype.card (CodeMark E.c E.R) := by
        exact_mod_cast E.bonus_eq
      change F (low j) ≤ weightedScore (extension.extendInputWeights H
        (codedProbe E.wires (rotatedWord view j))) (point flags)+ε at value
      rw [extension.extendInputWeights_score H _ flags fit, read (rotatedWord view j)] at value
      dsimp [threshold, baseline]
      linarith only [value,scaled,bonus_eq,loss]
    · exact extension.extendInputWeights_sum_eq H (codedProbe E.wires)
        (fun j i => E.enc (group j) i.1) (rotatedWord view) (sum_rotatedProbes E group)
  have bound := card_le_affine_terms_mul (k:=256) (by decide) (BalancedInput D) F threshold
    high above mixed representation
  simpa [Fintype.card_fun, edgeCard, Nat.mul_comm] using bound

end PEqualNP.ResolutionCover.BalancedSlice
