import MinPlusDegreeProbe
import MinPlusMonotoneThreshold

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open ConnectedGap (BoardConnected)
open MinPlus (AffineForm Branch MonotoneDecides zeroCosts)
open PerfectCover (Triple perfectCNF)
open MatchingStarCNF (MatchingDecision matchingWires
  matching_affine_switch_half_board matching_cover_allowed_iff monotone_matching_of_binary_min_plus_zero_test)
open scoped BigOperators

/-- Degree filtering recovers feasibility on every binary mask from the
balanced zero test and one cover-size witness per cover mask. -/
theorem scaled_degree_threshold_iff_cover {B : Finset Triple} {q s : ℕ}
    (C : MinPlus.Circuit ↥B s) (big : 3 ≤ q) (half : B.card = 2*q)
    (shores : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (zeroTest : ∀ allow, BalancedBinaryCost B (zeroCosts allow) →
      (C.eval (zeroCosts allow) C.output = 0 ↔ CoverInAllowed B allow))
    (witness : HasCoverDegreeWitness C q) (allow : ↥B → Bool) :
    C.evalScaled (q+1) (fun t => if allow t then (1:ℝ) else ((q+2:ℕ):ℝ)) C.output ≤ (q:ℝ)
      ↔ CoverInAllowed B allow := by
  classical
  let w (t : ↥B) : ℝ := if allow t then 1 else ((q+2:ℕ):ℝ)
  change C.evalScaled (q+1) w C.output ≤ (q:ℝ) ↔ _
  have castProbe (f : AffineForm ↥B) : (f.degreeProbe q allow : ℝ) = f.evalScaled (q+1) w :=
    f.cast_degreeProbe q allow
  constructor
  · intro low
    obtain ⟨b,attain⟩ := C.exists_attaining_scaled_branch (q+1) w
    let f := C.branchForm b C.output
    have score : (f.degreeProbe q allow : ℝ) ≤ (q:ℝ) := by
      rw [castProbe, show f.evalScaled (q+1) w = C.evalScaled (q+1) w C.output from attain C.output]
      exact low
    obtain ⟨bias,cap,permitted⟩ := (f.degreeProbe_le_iff q allow).mp (by exact_mod_cast score)
    exact ⟨fun t => decide (t ∈ f.support),
      satisfies_of_balanced_zero_branch_support C big half shores degree zeroTest b bias
        (f.card_support_le_total.trans cap),
      fun t yes => permitted t (of_decide_eq_true yes)⟩
  · rintro ⟨flags,fit,accepts⟩
    obtain ⟨b,wasZero,cap⟩ := witness flags fit
    let f := C.branchForm b C.output
    obtain ⟨bias,inside⟩ := (f.eval_zeroCosts_eq_zero_iff flags).mp wasZero
    have value := (f.degreeProbe_le_iff q allow).mpr ⟨bias,cap,fun t hit => accepts t (inside t hit)⟩
    have probe : (f.degreeProbe q allow : ℝ) ≤ (q:ℝ) := by exact_mod_cast value
    rw [castProbe] at probe
    exact (C.evalScaled_le_branchForm b (q+1) w C.output).trans probe

/-- A connected degree-three matching board gives an exponential lower bound
for the zero test on exactly balanced inputs when one cover-size branch
is available per cover mask. Multilinear branches suffice for that premise. -/
theorem exists_balanced_matching_board_degree_lower (m L : ℕ) (evenVertices : Even (m+1))
    (hard : ∀ a, MonotoneDecides a (MatchingDecision m) → L ≤ a) :
    ∃ (B : Finset Triple) (q : ℕ),
      B.card ≤ (22184*262144)*(m+1)^4 ∧ BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : MinPlus.Circuit ↥B s),
        (∀ allow, BalancedBinaryCost B (zeroCosts allow) →
          (C.eval (zeroCosts allow) C.output = 0 ↔ CoverInAllowed B allow)) →
        ((∀ b : Branch C, (C.branchForm b C.output).bias = 0 →
          (C.branchForm b C.output).support.card ≤ q) → L ≤ s) ∧
        (HasCoverDegreeWitness C q → L ≤ 2*s*(q+1)^2) ∧
        ((∀ b : Branch C, ∀ t, (C.branchForm b C.output).coeff t ≤ 1) → L ≤ 2*s*(q+1)^2) ∧
        (2*s*(q+1)^2 < L → ∃ flags, Satisfies flags (perfectCNF B) ∧
          (∃ b : Branch C, (C.branchForm b C.output).eval (zeroCosts flags) = 0) ∧
          ∀ b : Branch C, (C.branchForm b C.output).eval (zeroCosts flags) = 0 →
            ∃ t, flags t = true ∧ 1 < (C.branchForm b C.output).coeff t) := by
  obtain ⟨B,q,A,tap,rows,connected,girth,big,half,shores,degree,possible,injective,_,projects,_⟩ :=
    matching_affine_switch_half_board m evenVertices
  let edges := (⟨tap,injective⟩ : MatchingStarCNF.Edge (m+1) ↪ ↥B)
  refine ⟨B,q,rows,connected,girth,big,half,shores,degree,possible,?_⟩
  intro s C zeroTest
  have lower (witness : HasCoverDegreeWitness C q) : L ≤ 2*s*(q+1)^2 := by
    apply hard
    obtain ⟨D,valid,monotone,correct⟩ := MinPlus.monotone_decides_scaled_threshold C (matchingWires edges) q
      (fun _ => 1) (fun _ => q+2) (q+1) (fun _ => by omega)
    refine ⟨D,valid,monotone,?_⟩
    intro X
    exact (correct X).trans ((scaled_degree_threshold_iff_cover C big half shores degree zeroTest witness
      (fun t => (matchingWires edges t).elim id X)).trans (matching_cover_allowed_iff edges projects X))
  refine ⟨?_,lower,fun multilinear => lower (cover_degree_witness_of_multilinear C half (shores 0) zeroTest multilinear),?_⟩
  · intro cap
    exact hard _ (monotone_matching_of_binary_min_plus_zero_test edges projects C
      (binary_zero_of_balanced_support_cap C big half shores degree zeroTest cap))
  · intro small
    exact exists_cover_forcing_branch_repetition C half (shores 0) zeroTest
      (fun witness => (not_le_of_gt small) (lower witness))

end PEqualNP.ResolutionCover.RationalSimulation
