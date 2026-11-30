import BalancedMinPlusDegreeSoundness
import NearBalancedMinPlusLowerBound

open scoped BigOperators

namespace PEqualNP.ResolutionCover.Polytope

/-- A Boolean point in a hull of Boolean points belongs to the generating set. -/
theorem mem_of_point_mem_convexHull {I : Type} {S : Set (I → Bool)} (b : I → Bool)
    (member : point b ∈ convexHull ℝ (point '' S)) : b ∈ S := by
  classical
  obtain ⟨J, _, a, vertices, nonneg, total, within, center⟩ :=
    mem_convexHull_iff_exists_fintype.mp member
  obtain ⟨j, _, positive⟩ := (Finset.sum_pos_iff_of_nonneg (fun k _ => nonneg k)).mp
    (show 0 < ∑ k, a k by rw [total]; exact zero_lt_one)
  obtain ⟨z, hz, atJ⟩ := within j
  have agree : z = b := by
    funext i
    have binary (k : J) : 0 ≤ vertices k i ∧ vertices k i ≤ 1 := by
      obtain ⟨c, _, eq⟩ := within k
      rw [← eq]
      cases bit : c i <;> simp [point, bit]
    have sum : (∑ k, a k * vertices k i) = point b i := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun center i
    cases bit : b i with
    | false =>
      have zero : (∑ k, a k * vertices k i) = 0 := by simpa [point, bit] using sum
      have term := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (nonneg k) (binary k).1)).mp zero j (Finset.mem_univ j)
      have value : vertices j i = 0 := (mul_eq_zero.mp term).resolve_left positive.ne'
      rw [← atJ] at value
      cases zb : z i <;> simp [point, zb] at value ⊢
    | true =>
      have zero : (∑ k, a k * (1-vertices k i)) = 0 := by
        simp [mul_sub, Finset.sum_sub_distrib, total, sum, point, bit]
      have term := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (nonneg k) (sub_nonneg.mpr (binary k).2))).mp zero j (Finset.mem_univ j)
      have value : vertices j i = 1 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp term).resolve_left positive.ne')).symm
      rw [← atJ] at value
      cases zb : z i <;> simp [point, zb] at value ⊢
  exact agree ▸ hz

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.ProofComplexity (Satisfies)
open BinaryWeights (enabled)
open PerfectCover (Triple perfectCNF)
open Polytope (point matchingPolytope readCoordinates selectedCoordinates weightedScore
  exists_point_supported_of_convexHull mem_of_point_mem_convexHull)
open MinPlus (zeroCosts)
open RationalSimulation (weightedScore_zeroCosts_eq_card_sdiff)

variable {m R : ℕ} {B : Finset Triple}

/-- All replicas of a tapped edge share the corresponding input bit. -/
noncomputable def replicatedMatchingWires (tap : Edge (m+1) × Fin R ↪ ↥B) (t : ↥B) :
    Bool ⊕ Fin (Fintype.card (Edge (m+1))) := by
  classical
  exact if h : ∃ p, tap p = t then .inr (Fintype.equivFin (Edge (m+1)) (Classical.choose h).1)
    else .inl true

@[simp] theorem replicatedMatchingWires_at_tap (tap : Edge (m+1) × Fin R ↪ ↥B)
    (p : Edge (m+1) × Fin R) :
    replicatedMatchingWires tap (tap p) = .inr (Fintype.equivFin (Edge (m+1)) p.1) := by
  classical
  have hit : ∃ u, tap u = tap p := ⟨p, rfl⟩
  unfold replicatedMatchingWires
  rw [dite_eq_left hit, tap.injective (Classical.choose_spec hit)]

theorem replicated_matching_flag_of_cover (tap : Edge (m+1) × Fin R → ↥B)
    (projects : readCoordinates tap '' matchingPolytope B = ReplicatedPerfectMatchingPolytope m R)
    (flags : ↥B → Bool) (fit : Satisfies flags (perfectCNF B)) :
    ∃ x, PerfectFlag x ∧ ∀ p, flags (tap p) = x p.1 := by
  let S : Set ((Edge (m+1) × Fin R) → Bool) :=
    {b | ∃ x, PerfectFlag x ∧ b = fun p => x p.1}
  have generators :
      (point '' S) =
        Set.range (fun x : {x : Edge (m+1) → Bool // PerfectFlag x} =>
          fun p : Edge (m+1) × Fin R => point x.val p.1) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, perfect, rfl⟩, rfl⟩
      exact ⟨⟨x, perfect⟩, rfl⟩
    · rintro ⟨⟨x, perfect⟩, rfl⟩
      exact ⟨_, ⟨x, perfect, rfl⟩, rfl⟩
  have z : point flags ∈ matchingPolytope B := subset_convexHull ℝ _ ⟨flags, fit, rfl⟩
  have y : point (flags ∘ tap) ∈ ReplicatedPerfectMatchingPolytope m R := by
    rw [← projects, ← Polytope.point_read]
    exact ⟨point flags, z, rfl⟩
  have member : point (flags ∘ tap) ∈ convexHull ℝ (point '' S) := by
    rw [generators]
    exact y
  obtain ⟨x, perfect, equal⟩ := mem_of_point_mem_convexHull (flags ∘ tap) member
  exact ⟨x, perfect, fun p => congrFun equal p⟩

theorem replicated_matching_score_eq (tap : Edge (m+1) × Fin R ↪ ↥B)
    (X : Fin (Fintype.card (Edge (m+1))) → Bool) (flags : ↥B → Bool)
    (x : Edge (m+1) → Bool) (reads : ∀ p, flags (tap p) = x p.1) :
    weightedScore (zeroCosts (enabled (replicatedMatchingWires tap) X)) (point flags) =
      ((R*(matchingMissingEdges x X).card : ℕ) : ℝ) := by
  classical
  let charged := (matchingMissingEdges x X).product (Finset.univ : Finset (Fin R))
  have inSelected (bits : ↥B → Bool) (t : ↥B) :
      t ∈ selectedCoordinates bits ↔ bits t = true := by
    simp [selectedCoordinates]
  have coordinates :
      selectedCoordinates flags \ selectedCoordinates (enabled (replicatedMatchingWires tap) X) =
        charged.map tap := by
    ext t
    by_cases hit : ∃ p, tap p = t
    · obtain ⟨p, rfl⟩ := hit
      simp only [Finset.mem_sdiff, inSelected, Finset.mem_map']
      cases bit : X (Fintype.equivFin (Edge (m+1)) p.1) <;>
        simp [charged, matchingMissingEdges, enabled, reads p, bit]
    · have none : t ∉ charged.map tap := fun member => by
        obtain ⟨p, _, same⟩ := Finset.mem_map.mp member
        exact hit ⟨p, same⟩
      have wire : replicatedMatchingWires tap t = .inl true := by
        unfold replicatedMatchingWires
        rw [dite_eq_right hit]
      simp only [Finset.mem_sdiff, inSelected]
      simp [none, enabled, wire]
  rw [weightedScore_zeroCosts_eq_card_sdiff, coordinates, Finset.card_map]
  simp [charged, Nat.mul_comm]

theorem replicated_matching_cover_probe (tap : Edge (m+1) × Fin R ↪ ↥B)
    (projects : readCoordinates tap '' matchingPolytope B = ReplicatedPerfectMatchingPolytope m R) :
    (∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF B) ∧
      ∀ t, flags t = true → enabled (replicatedMatchingWires tap) X t = true) ∧
    ∀ d X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF B) →
      ((R*d : ℕ) : ℝ) ≤ weightedScore (zeroCosts (enabled (replicatedMatchingWires tap) X)) (point flags) := by
  classical
  constructor
  · rintro X ⟨x, perfect, permits⟩
    have member : (fun p : Edge (m+1) × Fin R => point x p.1) ∈
        ReplicatedPerfectMatchingPolytope m R :=
      subset_convexHull ℝ _ ⟨⟨x, perfect⟩, rfl⟩
    rw [← projects] at member
    obtain ⟨z, allowed, read⟩ := member
    change z ∈ convexHull ℝ (point '' {b | Satisfies b (perfectCNF B)}) at allowed
    apply exists_point_supported_of_convexHull (enabled (replicatedMatchingWires tap) X) allowed
    intro t off
    by_cases hit : ∃ p, tap p = t
    · obtain ⟨p, rfl⟩ := hit
      have denied : X (Fintype.equivFin (Edge (m+1)) p.1) = false := by
        simpa [enabled] using off
      have unmarked : x p.1 = false := Bool.eq_false_of_not_eq_true (fun yes =>
        Bool.noConfusion ((permits p.1 yes).symm.trans denied))
      have track : z (tap p) = point x p.1 := congrFun read p
      simp [track, point, unmarked]
    · have wire : replicatedMatchingWires tap t = .inl true := by
        unfold replicatedMatchingWires
        rw [dite_eq_right hit]
      simp [enabled, wire] at off
  · intro d X missing flags fit
    obtain ⟨x, perfect, reads⟩ := replicated_matching_flag_of_cover tap projects flags fit
    rw [replicated_matching_score_eq tap X flags x reads]
    exact_mod_cast Nat.mul_le_mul_left R (missing x perfect)

end PEqualNP.ResolutionCover.MatchingStarCNF

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open ConnectedGap (BoardConnected)
open BinaryWeights (enabled)
open PerfectCover (Triple perfectCNF)
open Polytope (point selectedCoordinates weightedScore matchingPolytope)
open MinPlus (AffineForm Branch zeroCosts)
open MatchingStarCNF (Edge MatchingDecision MatchingMissingEdgesAtLeast PerfectFlag PerfectMatchingPolytope
  matching_affine_switch_half_board_with_log_replicas replicatedMatchingWires replicated_matching_cover_probe)

/-- The computed value bounds the cost of some perfect cover on each balanced mask. -/
def BalancedCostSound (B : Finset Triple) (F : (↥B → ℝ) → ℝ) : Prop :=
  ∀ allow, BalancedBinaryCost B (zeroCosts allow) →
    ∃ flags, Satisfies flags (perfectCNF B) ∧ weightedScore (zeroCosts allow) (point flags) ≤ F (zeroCosts allow)

theorem BalancedCostSound.of_exact {B : Finset Triple} {F : (↥B → ℝ) → ℝ}
    (exactness : ExactBalancedCost B F) : BalancedCostSound B F := by
  intro allow balanced
  obtain ⟨_, flags, fit, equal⟩ := exactness (zeroCosts allow) balanced
  exact ⟨flags, fit, equal.ge⟩

/-- Degree filtering above the cover rank works when every negative input
charges more rows of any true cover than the allowed surplus. -/
theorem balanced_min_plus_degree_surplus_lower_of_probe {B : Finset Triple} {m d L s q E : ℕ}
    (C : MinPlus.Circuit ↥B s) (big : 3 ≤ q) (half : B.card = 2*q)
    (shores : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (small : E ≤ q)
    (lower : BalancedCostSound B (fun x => C.eval x C.output))
    (wires : ↥B → Bool ⊕ Fin (Fintype.card (Edge (m+1))))
    (yes : ∀ X, MatchingDecision m X → ∃ flags, Satisfies flags (perfectCNF B) ∧
      ∀ t, flags t = true → enabled wires X t = true)
    (no : ∀ X, MatchingMissingEdgesAtLeast m d X → ∀ flags, Satisfies flags (perfectCNF B) →
      (E : ℝ) < weightedScore (zeroCosts (enabled wires X)) (point flags))
    (hard : ∀ a, MatchingGapMonotone m d a → L ≤ a)
    (witness : HasCoverDegreeWitness C (q+E)) : L ≤ 2*s*(q+E+1)^2 := by
  classical
  let k := q+E
  let w (X : Fin (Fintype.card (Edge (m+1))) → Bool) (t : ↥B) : ℝ :=
    if enabled wires X t then ((1:ℕ):ℝ) else ((k+2:ℕ):ℝ)
  have castProbe (f : AffineForm ↥B) (X) : (f.degreeProbe k (enabled wires X) : ℝ) =
      f.evalScaled (k+1) (w X) := by
    simpa only [AffineForm.evalScaled, w, Nat.cast_one] using f.cast_degreeProbe k (enabled wires X)
  obtain ⟨D, valid, mono, correct⟩ := MinPlus.monotone_decides_scaled_threshold C wires k
    (fun _ => 1) (fun _ => k+2) (k+1) (fun _ => by omega)
  refine hard _ ⟨D, valid, mono, ?_, ?_⟩
  · intro X positive
    obtain ⟨flags, fit, permits⟩ := yes X positive
    obtain ⟨b, zero, cap⟩ := witness flags fit
    let f := C.branchForm b C.output
    have cap' : (∑ t, f.coeff t) ≤ k := cap
    obtain ⟨bias, inner⟩ := (f.eval_zeroCosts_eq_zero_iff flags).mp zero
    have fixed := (f.degreeProbe_le_iff k (enabled wires X)).mpr
      ⟨bias, cap', fun t ht => permits t (inner t ht)⟩
    have probe : (f.degreeProbe k (enabled wires X) : ℝ) ≤ (k : ℝ) := by exact_mod_cast fixed
    rw [castProbe] at probe
    apply (correct X).mpr
    exact (C.evalScaled_le_branchForm b (k+1) (w X) C.output).trans probe
  · intro X negative
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    have value : C.evalScaled (k+1) (w X) C.output ≤ (k:ℝ) := (correct X).mp accepted
    obtain ⟨b, chosen⟩ := C.exists_attaining_scaled_branch (k+1) (w X)
    let f := C.branchForm b C.output
    have score : (f.degreeProbe k (enabled wires X) : ℝ) ≤ (k:ℝ) := by
      rw [castProbe, show f.evalScaled (k+1) (w X) = C.evalScaled (k+1) (w X) C.output from chosen C.output]
      exact value
    obtain ⟨bias, cap, permitted⟩ := (f.degreeProbe_le_iff k (enabled wires X)).mp (by exact_mod_cast score)
    obtain ⟨flags, fit, near⟩ :=
      exists_cover_near_balanced_degree_branch C big half shores degree small lower b bias cap
    have within : f.support ⊆ selectedCoordinates (enabled wires X) :=
      fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t, permitted t ht⟩
    have bound := (Finset.card_le_card
      (Finset.sdiff_subset_sdiff_right (selectedCoordinates flags) within)).trans near
    have cheap : weightedScore (zeroCosts (enabled wires X)) (point flags) ≤ (E:ℝ) := by
      rw [weightedScore_zeroCosts_eq_card_sdiff]
      exact_mod_cast bound
    exact (not_le_of_gt (no X negative flags fit)) cheap

private theorem forcing_degree_surplus_mask {B : Finset Triple} {s k : ℕ} (C : MinPlus.Circuit ↥B s)
    (zeroComplete : ∀ flags, Satisfies flags (perfectCNF B) → C.eval (zeroCosts flags) C.output = 0)
    (failure : ¬ HasCoverDegreeWitness C k) :
    ∃ flags, Satisfies flags (perfectCNF B) ∧
      (∃ b : Branch C, (C.branchForm b C.output).eval (zeroCosts flags) = 0) ∧
      ∀ b : Branch C, (C.branchForm b C.output).eval (zeroCosts flags) = 0 →
        k < ∑ t, (C.branchForm b C.output).coeff t := by
  unfold HasCoverDegreeWitness at failure
  push Not at failure
  obtain ⟨flags, fit, large⟩ := failure
  obtain ⟨b, chosen⟩ := C.exists_attaining_branch (zeroCosts flags)
  exact ⟨flags, fit, ⟨b, (chosen C.output).trans (zeroComplete flags fit)⟩, large⟩

/-- A single connected board supports all surplus/gap pairs below the
replicated matching deficit. The Boolean lower bound enters as a hypothesis. -/
theorem exists_balanced_matching_board_degree_surplus_lower (m : ℕ) (even : Even (m+1)) :
    ∃ (R : ℕ) (B : Finset Triple) (q : ℕ)
      (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ)),
      2^(9+(m+1).log2) ≤ R ∧ 256*(m+1) ≤ R ∧
      (m+1)^2*R ≤ B.card ∧ B.card ≤ 2773*(m+1)^2*R ∧
      B.card ≤ (22184*262144)*(m+1)^4 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      A '' PerfectMatchingPolytope m = matchingPolytope B ∧
      (∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b) ∧
      ∀ d L, (∀ a, MatchingGapMonotone m d a → L ≤ a) →
        ∀ E, E ≤ q → E < R*d → ∀ s (C : MinPlus.Circuit ↥B s),
          BalancedCostSound B (fun x => C.eval x C.output) →
          (HasCoverDegreeWitness C (q+E) → L ≤ 2*s*(q+E+1)^2) ∧
          ((∀ flags, Satisfies flags (perfectCNF B) → C.eval (zeroCosts flags) C.output = 0) →
            2*s*(q+E+1)^2 < L →
            ∃ flags, Satisfies flags (perfectCNF B) ∧
              (∃ b : Branch C, (C.branchForm b C.output).eval (zeroCosts flags) = 0) ∧
              ∀ b : Branch C, (C.branchForm b C.output).eval (zeroCosts flags) = 0 →
                q+E < ∑ t, (C.branchForm b C.output).coeff t) := by
  let n := m+1
  let r := 9+n.log2
  have nPos : 0 < n := by simp [n]
  have rPos : 0 < r := by dsimp [r]; omega
  have eqPower : 2^(2*r) = 262144*(2^n.log2)^2 := by
    have exp : 2*r = 18+n.log2*2 := by dsimp [r]; omega
    rw [exp, pow_add, pow_mul]
    norm_num
  have low : n ≤ 2^(n.log2+1) := Nat.lt_log2_self.le
  have nSmall : n ≤ 2 * 2^n.log2 := by simpa only [pow_succ, Nat.mul_comm] using low
  have sizeGirth : 22184*n^2 ≤ 2^(2*r) := calc
    _ ≤ 22184*(2*2^n.log2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nSmall _)
    _ = (22184*4)*(2^n.log2)^2 := by ring
    _ ≤ 262144*(2^n.log2)^2 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := eqPower.symm
  have powerUpper : 2^(2*r) ≤ 262144*n^2 := by
    rw [eqPower]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.log2_self_le nPos.ne') _)
  obtain ⟨R,B,q,A,tap,Rlow,Rupper,rowsLower,rowsUpper,_,_,connected,girth,big,half,shores,
    degree,possible,injective,affineImage,projects,_,vertexLifts⟩ :=
    matching_affine_switch_half_board_with_log_replicas m r even rPos sizeGirth
  have replicas : 256*n ≤ R := calc
    _ ≤ 256*(2*2^n.log2) := Nat.mul_le_mul_left _ nSmall
    _ = 2^r := by dsimp [r]; rw [pow_add]; ring
    _ ≤ _ := Rlow
  have size : B.card ≤ (22184*262144)*n^4 := calc
    _ ≤ 2773*n^2*R := rowsUpper
    _ ≤ 2773*n^2*(8*2^(2*r)) := Nat.mul_le_mul_left _ Rupper
    _ ≤ 2773*n^2*(8*(262144*n^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ powerUpper)
    _ = _ := by ring
  let embedding : Edge n × Fin R ↪ ↥B := ⟨tap, injective⟩
  obtain ⟨yes, no⟩ := replicated_matching_cover_probe embedding projects
  refine ⟨R,B,q,A,Rlow,replicas,rowsLower,rowsUpper,size,connected,girth,big,half,shores,degree,
    possible,affineImage,vertexLifts,?_⟩
  intro d L hard E small surplus s C lower
  have reject X (negative : MatchingMissingEdgesAtLeast m d X) flags (fit : Satisfies flags (perfectCNF B)) :
      (E:ℝ) < weightedScore (zeroCosts (enabled (replicatedMatchingWires embedding) X)) (point flags) :=
    (show (E:ℝ) < ((R*d:ℕ):ℝ) by exact_mod_cast surplus).trans_le (no d X negative flags fit)
  have bound (witness : HasCoverDegreeWitness C (q+E)) : L ≤ 2*s*(q+E+1)^2 :=
    balanced_min_plus_degree_surplus_lower_of_probe C big half shores degree small lower
      (replicatedMatchingWires embedding) yes reject hard witness
  exact ⟨bound, fun zeroComplete tooSmall => forcing_degree_surplus_mask C zeroComplete
    (fun witness => (not_le_of_gt tooSmall) (bound witness))⟩

/-- The admissible degree surplus has cubic power at least a fixed multiple
of the squared board size for the deficit floor(n/4). -/
theorem replicated_matching_surplus_budget {n R T q : ℕ} (large : 8 ≤ n)
    (replicas : 256*n ≤ R) (low : n^2*R ≤ T) (high : T ≤ 2773*n^2*R)
    (half : T = 2*q) :
    let E := R*(n/4)-1
    E ≤ q ∧ E < R*(n/4) ∧ T^2 ≤ (16*2773^2)*E^3 := by
  let d := n/4
  let E := R*d-1
  change E ≤ q ∧ E < R*d ∧ T^2 ≤ (16*2773^2)*E^3
  have Rpos : 0 < R := by omega
  have dTwo : 2 ≤ d := by dsimp [d]; omega
  have RdTwo : 2 ≤ R*d := calc
    _ ≤ d := dTwo
    _ ≤ R*d := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right d Rpos
  have nPos : 0 < n := by omega
  have dFits : 2*d ≤ n^2 := calc
    _ ≤ n := by dsimp [d]; omega
    _ ≤ n^2 := by rw [pow_two]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left n nPos
  have twice : 2*(R*d) ≤ T := calc
    _ = R*(2*d) := by ring
    _ ≤ R*n^2 := Nat.mul_le_mul_left R dFits
    _ ≤ T := by rwa [Nat.mul_comm]
  have budget : E ≤ q := by dsimp [E]; omega
  have margin : E < R*d := by dsimp [E]; omega
  have nCube : n^3 ≤ (8*d)^3 := Nat.pow_le_pow_left (by dsimp [d]; omega) _
  have nFourth : n^4 ≤ 2*R*d^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (256:ℕ) by decide)
    calc
      _ = (256*n)*n^3 := by ring
      _ ≤ R*(8*d)^3 := Nat.mul_le_mul replicas nCube
      _ = _ := by ring
  have largeE : R*d ≤ 2*E := by dsimp [E]; omega
  refine ⟨budget, margin, ?_⟩
  calc
    _ ≤ (2773*n^2*R)^2 := Nat.pow_le_pow_left high _
    _ = (2773^2*R^2)*n^4 := by ring
    _ ≤ (2773^2*R^2)*(2*R*d^3) := Nat.mul_le_mul_left _ nFourth
    _ = (2*2773^2)*(R*d)^3 := by ring
    _ ≤ (2*2773^2)*(2*E)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left largeE _)
    _ = _ := by ring

end PEqualNP.ResolutionCover.RationalSimulation
