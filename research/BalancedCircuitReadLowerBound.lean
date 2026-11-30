import BalancedReadCertificates
import CircuitInputSupport
import HalfAgreementProbe

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open BinaryWeights (oneTwoProbe_range)
open ConnectedGap (BoardConnected)
open RationalSimulation (CodeMark codedProbe halfProbeWord)
open ExplicitReal (Circuit eval inputCoordinates_card_le eval_eq_of_inputs_eq)

/-- On these boards, any set of weights that prevents the estimator's
value from decreasing at the designated balanced input has more than T/512 rows. -/
theorem exists_balanced_one_sided_read_certificate_lower_bound (n : ℕ) (positive : 0<n) :
    ∃ D : Finset Triple, n≤D.card ∧ D.card≤affineBoardSizeBound.eval n ∧ Even D.card ∧
      BoardConnected D ∧ NoShort (D.card.log2/2) D ∧ (∀ i j, (degreeFiber D i j).card≤3) ∧
      Satisfiable (perfectCNF D) ∧ ∃ high : ↥D → ℝ, BalancedInput D high ∧
        ∀ (F : (↥D → ℝ) → ℝ) (ε : ℝ), 1024*ε≤D.card → ApproximatesBalanced D F ε →
          ∀ S : Finset ↥D, (∀ w, BalancedInput D w → (∀ t∈S, w t=high t) → F high≤F w) →
            D.card < 512*S.card := by
  classical
  obtain ⟨E,D,extension,H,grow,cap,close,enough,even,connected,girth,degree,subset,heavy⟩ :=
    exists_balanced_code_board n positive
  let x : Edge n → Bool := fun _ => false
  let query (z : CodeMark E.c E.R → Bool) := extension.extendInputWeights H (codedProbe E.wires z)
  have onLayer (z : CodeMark E.c E.R → Bool) : BalancedInput D (query z) :=
    extension.balanced_extendInputWeights H subset heavy enough (codedProbe E.wires z)
      (oneTwoProbe_range E.wires (fun p => z p.1 == p.2)) (E.probe_total z)
  let high := query (fun i => E.enc x i.1)
  let low := query halfProbeWord
  let a : ℝ := (E.q:ℝ) + (E.bonus:ℝ) + (extension.addedScore H:ℝ)
  let b : ℝ := (E.q:ℝ) + (E.bonus:ℝ)/2 + (extension.addedScore H:ℝ)
  have above : ∃ flags, Satisfies flags (perfectCNF D) ∧ a≤weightedScore high (point flags) := by
    obtain ⟨flags,valid,score⟩ := E.diagonal x
    let chosen := extension.extend flags
    have chosenValid := extension.extend_satisfies valid
    refine ⟨chosen,chosenValid,?_⟩
    change a≤weightedScore (extension.extendInputWeights H (codedProbe E.wires (fun i => E.enc x i.1)))
      (point chosen)
    rw [extension.extendInputWeights_score H _ chosen chosenValid, extension.restrict_extend, score]
  have below (flags : ↥D → Bool) (valid : Satisfies flags (perfectCNF D)) :
      weightedScore low (point flags)≤b := by
    have score := E.score_halfProbe (extension.restrict flags) (extension.restrict_satisfies valid)
    change weightedScore (extension.extendInputWeights H (codedProbe E.wires halfProbeWord)) (point flags)≤b
    rw [extension.extendInputWeights_score H _ flags valid, score]
  refine ⟨D,grow,cap,even,connected,girth,degree,extension.satisfiable E.possible,high,onLayer _,?_⟩
  intro F ε radius approx S preserves
  have read := card_one_sided_read_certificate_ge approx (onLayer _) (onLayer _) above below S preserves
  dsimp [a,b] at read
  have closeReal : (D.card:ℝ)≤127*(E.bonus:ℝ) := by exact_mod_cast close
  have bonusPos : (0:ℝ)<(E.bonus:ℝ) := by exact_mod_cast (show 0<E.bonus from by have := E.bonus_ge; omega)
  have largeRead : (D.card:ℝ)<512*(S.card:ℝ) := by linarith only [read,radius,closeReal,bonusPos]
  exact_mod_cast largeRead

/-- On these boards, any set of weights that determines the estimator's
value at the designated balanced input contains more than T/512 rows. -/
theorem exists_balanced_read_certificate_lower_bound (n : ℕ) (positive : 0<n) :
    ∃ D : Finset Triple, n≤D.card ∧ D.card≤affineBoardSizeBound.eval n ∧ Even D.card ∧
      BoardConnected D ∧ NoShort (D.card.log2/2) D ∧ (∀ i j, (degreeFiber D i j).card≤3) ∧
      Satisfiable (perfectCNF D) ∧ ∃ high : ↥D → ℝ, BalancedInput D high ∧
        ∀ (F : (↥D → ℝ) → ℝ) (ε : ℝ), 1024*ε≤D.card → ApproximatesBalanced D F ε →
          ∀ S : Finset ↥D, (∀ w, BalancedInput D w → (∀ t∈S, w t=high t) → F w=F high) →
            D.card < 512*S.card := by
  obtain ⟨D,grow,cap,even,connected,girth,degree,possible,high,legal,bound⟩ :=
    exists_balanced_one_sided_read_certificate_lower_bound n positive
  refine ⟨D,grow,cap,even,connected,girth,degree,possible,high,legal,?_⟩
  intro F ε radius approx S determines
  exact bound F ε radius approx S (fun w balanced agrees => (determines w balanced agrees).symm.le)

/-- A circuit that approximates on the whole balanced layer needs a linear
number of distinct raw input coordinates, with arbitrary intermediate gates. -/
theorem exists_balanced_circuit_read_lower_bound (n : ℕ) (positive : 0<n) :
    ∃ D : Finset Triple, n≤D.card ∧ D.card≤affineBoardSizeBound.eval n ∧ Even D.card ∧
      BoardConnected D ∧ NoShort (D.card.log2/2) D ∧ (∀ i j, (degreeFiber D i j).card≤3) ∧
      Satisfiable (perfectCNF D) ∧
      ∀ {s : ℕ} (C : Circuit ↥D s) (ε : ℝ), 1024*ε≤D.card →
        ApproximatesBalanced D (fun w => eval C w C.output) ε →
          D.card < 512*C.inputCoordinates.card ∧ D.card < 512*s := by
  classical
  obtain ⟨D,grow,cap,even,connected,girth,degree,possible,high,_,bound⟩ :=
    exists_balanced_read_certificate_lower_bound n positive
  refine ⟨D,grow,cap,even,connected,girth,degree,possible,?_⟩
  intro s C ε radius approx
  have read : D.card < 512*C.inputCoordinates.card := bound _ ε radius approx C.inputCoordinates
    (fun w _ same => eval_eq_of_inputs_eq C w high same C.output)
  exact ⟨read,read.trans_le (Nat.mul_le_mul_left 512 (inputCoordinates_card_le C))⟩

end PEqualNP.ResolutionCover.BalancedSlice
