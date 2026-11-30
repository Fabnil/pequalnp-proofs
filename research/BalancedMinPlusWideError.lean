import BalancedMinPlusApproximation
import StrongBalancedCliqueGap

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.CircuitLowerBounds (PPoly L006)
open PEqualNP.Library (P NP L032)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.PaddedClique (ksat3_in_PPoly_of_clique_slices)
open PEqualNP.PaddedClique.RawCliqueGraph (rawEdgeSlice edgeMaskAtWidth_correct)
open PEqualNP.PaddedClique.RawEdgeCompiler (polynomial_rawEdgeSlice)
open BalancedSlice (BalancedInput)
open BinaryWeights (cliqueDecision oneTwoProbe)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open Polynomial

/-- The interval of allowed additive errors can have width up to T/250. -/
def BalancedMinPlusErrorWidthOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2 / 2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s) (below above : ℝ), s ≤ p.eval B.card ∧
      0 ≤ below ∧ 0 ≤ above ∧ 250 * (below + above) ≤ B.card ∧
      ApproximatesBalancedCost B (fun x => C.eval x C.output) below above

private theorem sharedMinus_integral_on_balanced {B : Finset Triple} {s : ℕ}
    (A : ScaledMaxPlus.Circuit ↥B s) (shape : ScaledMaxPlus.SharedMinusUnit A)
    {w : ↥B → ℝ} (legal : BalancedInput B w) :
    ∃ z : ℤ, ScaledMaxPlus.eval A w A.output = (z : ℝ) := by
  refine ScaledMaxPlus.eval_integral_of_natural_scales A shape.naturalScales ?_ A.output w ?_
  · intro g c gate
    have allowed := shape.basis g
    rw [gate] at allowed
    change c = 0 ∨ c = 1 ∨ c = -1 at allowed
    rcases allowed with rfl | rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  · intro v
    rcases legal.1 v with one | two
    · exact ⟨1, by simpa using one⟩
    · exact ⟨2, by simpa using two⟩

theorem clique_fixed_size_of_balanced_min_plus_error_width {p : Polynomial ℕ}
    (opt : BalancedMinPlusErrorWidthOptimizers p) :
    ∃ b : Polynomial ℕ, ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k) := by
  let Q : Polynomial ℕ := 12 * p + 12 * X + 28
  refine ⟨strongEncodingGates + optimizerGatePolynomial Q strongBalancedRows, ?_⟩
  intro n k
  obtain ⟨E⟩ := exists_strong_balanced_clique_gap n k
  let T := E.board.card
  obtain ⟨s, C, below, above, cap, belowNonneg, aboveNonneg, width, approx⟩ :=
    opt E.board E.connected E.girth E.even E.degree E.possible
  obtain ⟨t, A, extra, shape, reads⟩ :=
    exists_shared_minus_of_approxBalancedCost E.even C belowNonneg approx
  obtain ⟨D, _, description, agreement⟩ := ScaledMaxPlus.exists_unit_affine_of_shared_minus A shape
  have capDescription : DescriptionBound D (Q.eval T) := by
    apply ExplicitReal.descriptionBound_le description
    have shore : (E.board.image (fun t => t 0)).card ≤ T := Finset.card_image_le
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    change s ≤ p.eval T at cap
    omega
  let cut : ℝ := (E.baseline : ℝ) + E.bonus - above
  let threshold : ℤ := ⌈cut⌉
  let bits := 4*T+1
  have bPos : (0 : ℝ) < E.bonus := by exact_mod_cast E.bonus_pos
  have bCap : (E.bonus : ℝ) ≤ (T : ℝ) := by exact_mod_cast E.bonus_le
  have tCap : (T : ℝ) ≤ 121 * (E.bonus : ℝ) := by exact_mod_cast E.rows_le_bonus
  have baseCap : (E.baseline : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast E.baseline_le
  have cutNonneg : 0 ≤ cut := by
    dsimp [cut]
    linarith only [Nat.cast_nonneg (α := ℝ) E.baseline, belowNonneg, width, tCap, bPos]
  have ceilNonneg : 0 ≤ threshold := by exact_mod_cast cutNonneg.trans (Int.le_ceil cut)
  have ceilCap : threshold ≤ (3 : ℤ) * (T : ℤ) := by
    apply Int.ceil_le.mpr
    push_cast
    dsimp [cut]
    linarith only [baseCap, bCap, aboveNonneg]
  have normal : threshold.natAbs ≤ 3*T := by
    have coercion : (threshold.natAbs : ℤ) = threshold := Int.natAbs_of_nonneg ceilNonneg
    exact_mod_cast (coercion.trans_le ceilCap)
  have numerator : threshold.natAbs ≤ 2^bits := normal.trans (by
    have positive : 0 < T := E.bonus_pos.trans_le E.bonus_le
    calc
      3*T ≤ 4 * (2^T) := Nat.mul_le_mul (by decide) (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2^(2+T) := by rw [pow_add]; norm_num
      _ ≤ 2^bits := Nat.pow_le_pow_right (by decide) (by dsimp [bits]; omega))
  obtain ⟨decision, compiled, decides⟩ := cb_oneTwo_fraction E.wires D (Q.eval T) bits
    capDescription threshold 1 (by decide) numerator (Nat.one_le_two_pow)
  have compiledBound : Cb E.Ports ((optimizerGatePolynomial Q strongBalancedRows).eval n) decision := by
    apply cb_mono_optimizerGatePolynomial E.rows capDescription (le_refl bits)
    simpa only [Fintype.card_coe] using compiled
  simp only [Polynomial.eval_add]
  refine Cb.congr (Cb.comp E.preprocessing compiledBound) ?_
  intro x
  rw [Bool.eq_iff_iff, decides]
  simp only [Nat.cast_one, div_one, agreement]
  let w := oneTwoProbe E.wires (E.prepare x)
  obtain ⟨lower, flags, valid, upper⟩ := reads w (E.balanced x)
  constructor
  · intro accepts
    cases rejected : cliqueDecision k x with
    | false =>
      have low := E.no x rejected flags valid
      have floor := Int.le_ceil cut
      change (threshold : ℝ) ≤ ScaledMaxPlus.eval A w A.output at accepts
      change weightedScore w (point flags) ≤ _ at low
      dsimp [cut] at floor
      exfalso
      linarith only [accepts, low, upper, floor, tCap, width, bPos]
    | true => rfl
  · intro accepted
    obtain ⟨b, cover, high⟩ := E.yes x accepted
    have bound := lower b cover
    have good : cut ≤ ScaledMaxPlus.eval A w A.output := by
      dsimp [cut]
      change _ ≤ weightedScore w (point b) at high
      linarith only [high, bound]
    obtain ⟨z, integral⟩ := sharedMinus_integral_on_balanced A shape (E.balanced x)
    change ScaledMaxPlus.eval A w A.output = (z : ℝ) at integral
    rw [integral] at good
    change (threshold : ℝ) ≤ ScaledMaxPlus.eval A w A.output
    rw [integral]
    exact_mod_cast (Int.ceil_le.mpr good)

theorem np_subset_pPoly_iff_balanced_min_plus_error_width_250 :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, BalancedMinPlusErrorWidthOptimizers p := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, cap, exactness⟩ := exacts B connected girth even degree possible
    exact ⟨s, C, 0, 0, cap, le_rfl, le_rfl, by norm_num, exactness.approximates le_rfl le_rfl⟩
  · rintro ⟨p, app⟩
    obtain ⟨b, sliced⟩ := clique_fixed_size_of_balanced_min_plus_error_width app
    apply PEqualNP.ResolutionCover.ClassBridge.np_subset_pPoly_of_npHard L032.2
    exact ksat3_in_PPoly_of_clique_slices sliced rawEdgeSlice polynomial_rawEdgeSlice
      (fun n x => edgeMaskAtWidth_correct (List.ofFn x) n List.length_ofFn)

theorem np_subset_pPoly_iff_balanced_min_plus_error_500 :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ,
      BalancedMinPlusApproximateOptimizers (fun T => (T : ℝ) / 500) (fun T => (T : ℝ) / 500) p := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, cap, exactness⟩ := exacts B connected girth even degree possible
    exact ⟨s, C, cap, exactness.approximates (by positivity) (by positivity)⟩
  · rintro ⟨p, app⟩
    apply np_subset_pPoly_iff_balanced_min_plus_error_width_250.mpr
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, cap, approx⟩ := app B connected girth even degree possible
    exact ⟨s, C, _, _, cap, by positivity, by positivity, by linarith, approx⟩

def BalancedRelativeMinPlusOptimizers (factor : ℝ) (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2 / 2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : MinPlus.Circuit ↥B s), s ≤ p.eval B.card ∧
      RelativeBalancedCost B (fun x => C.eval x C.output) factor

theorem np_subset_pPoly_iff_balanced_min_plus_relative_125 :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, BalancedRelativeMinPlusOptimizers (1 + 1/125) p := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := np_subset_pPoly_iff_balanced_min_plus_optimizers.mp small
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, cap, exactness⟩ := exacts B connected girth even degree possible
    exact ⟨s, C, cap, exactness.relative (by norm_num)⟩
  · rintro ⟨p, app⟩
    apply np_subset_pPoly_iff_balanced_min_plus_error_width_250.mpr
    refine ⟨p, ?_⟩
    intro B connected girth even degree possible
    obtain ⟨s, C, cap, relative⟩ := app B connected girth even degree possible
    have approx := relative.approximates (by norm_num)
    refine ⟨s, C, 0, (1 + 1/125 - 1) * (B.card / 2 : ℕ), cap, le_rfl,
      mul_nonneg (by norm_num) (by positivity), ?_, approx⟩
    have half : (2 : ℝ) * (B.card / 2 : ℕ) ≤ (B.card : ℝ) := by exact_mod_cast (by omega : 2 * (B.card / 2) ≤ B.card)
    linarith only [half]

theorem p_ne_np_of_no_balanced_min_plus_error_width_250
    (absence : ∀ p : Polynomial ℕ, ¬ BalancedMinPlusErrorWidthOptimizers p) : P ≠ NP := by
  intro equal
  have small : NP ⊆ PPoly := equal ▸ L006
  obtain ⟨p, opt⟩ := np_subset_pPoly_iff_balanced_min_plus_error_width_250.mp small
  exact absence p opt

end PEqualNP.ResolutionCover.RationalSimulation
