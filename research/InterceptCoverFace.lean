import RankCircuitLowerBound
import MatchingSupportSlack

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF)
open BalancedSlice
open Polytope (LinearFormulation matchingPolytope weightedScore point selectedCoordinates
  satPoints readCoordinates)
open scoped BigOperators

variable {V : Type} [Fintype V] {s : ℕ}

/-- Each objective has a maximizing flow with natural slopes and an intercept
at least `-γ`. The other feasible flows may have any intercept. -/
def IntegralAttainersAbove (C : Circuit V s) (γ : ℝ) : Prop :=
  ∀ w, ∃ (z : Flow s) (p : V → ℕ), Feasible C C.output z ∧
    affineEval w (flowPoint C z) = eval C w C.output ∧
    (∀ v, flowPoint C z (some v) = (p v : ℝ)) ∧ -γ ≤ flowPoint C z none

/-- Keep the slope coordinates of the full flow section of mass q. -/
noncomputable def projectedMassSlopes (C : Circuit V s) (q : ℕ) : Set (V → ℝ) :=
  readCoordinates (some : V → Option V) ''
    (flowPolytope C C.output ∩ {x | (∑ i, x (some i)) = (q:ℝ)})

theorem projectedMassSlopes_formulation (C : Circuit V s) (q : ℕ) :
    Nonempty (LinearFormulation (projectedMassSlopes C q) (2*C.maximumGates.card)) := by
  obtain ⟨E⟩ := affine_flow_formulation C C.output
  let mass : (Option V → ℝ) →ₗ[ℝ] ℝ := ∑ i : V, LinearMap.proj (some i)
  have eq : {x | mass.toAffineMap x = (q:ℝ)} =
      {x : Option V → ℝ | (∑ i, x (some i)) = (q:ℝ)} := by
    ext x
    change mass x = _ ↔ _
    simp [mass,LinearMap.sum_apply]
  have slice := E.cut mass.toAffineMap (q:ℝ)
  rw [eq] at slice
  exact ⟨slice.project (readCoordinates (some : V → Option V)).toAffineMap rfl⟩

private theorem affineEval_nat (C : Circuit V s) (z : Flow s) (p : V → ℕ)
    (coeff : ∀ v, flowPoint C z (some v) = (p v:ℝ)) (w : V → ℝ) :
    affineEval w (flowPoint C z) = flowPoint C z none + weightedScore w (fun i => (p i:ℝ)) := by
  simp only [affineEval,coeff]

private theorem affine_lower (C : Circuit V s) (z : Flow s) (p : V → ℕ)
    (valid : Feasible C C.output z) (coeff : ∀ v, flowPoint C z (some v) = (p v:ℝ)) (w : V → ℝ) :
    flowPoint C z none + weightedScore w (fun i => (p i:ℝ)) ≤ eval C w C.output := by
  rw [← affineEval_nat C z p coeff w]
  exact flow_sound C C.output z valid w

private theorem rank_cap {B : Finset Triple} {q : ℕ} {F : (↥B → ℝ) → ℝ} {ε : ℝ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (approx : ApproximatesRankOptimizer B q F ε) (w : ↥B → ℝ) (legal : RankInput B q w) :
    F w ≤ 2*(q:ℝ)+ε := by
  obtain ⟨flags,fit,value⟩ := (approx w legal).2
  exact value.trans (add_le_add (rank_cover_score_le_top banks legal flags fit) le_rfl)

private theorem natural_affine_bounds {B : Finset Triple} {q : ℕ} (C : Circuit ↥B s)
    {ε γ : ℝ} (margin : ε+γ<1)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (room : q ≤ B.card) (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (z : Flow s) (p : ↥B → ℕ) (valid : Feasible C C.output z)
    (coeff : ∀ v, flowPoint C z (some v) = (p v:ℝ)) (bias : -γ ≤ flowPoint C z none) :
    (∑ v, p v) ≤ q ∧ flowPoint C z none ≤ 2*(q:ℝ)+ε := by
  classical
  refine ⟨rank_affine_mass_le (rank_cap banks approx) room p bias margin
    (fun w _ => affine_lower C z p valid coeff w),?_⟩
  have width : q ≤ (Finset.univ : Finset ↥B).card := by simpa using room
  obtain ⟨S,_,card⟩ := Finset.exists_subset_card_eq width
  have legal := rankInput_rankProbe S card
  have pos : 0 ≤ weightedScore (rankProbe S) (fun i => (p i:ℝ)) := by
    apply Finset.sum_nonneg
    intro i _
    have weight : 0 ≤ rankProbe S i := by
      rcases legal.1 i with one|two <;> simp [*]
    exact mul_nonneg weight (Nat.cast_nonneg _)
  have bound := (affine_lower C z p valid coeff (rankProbe S)).trans (rank_cap banks approx _ legal)
  linarith only [pos,bound]

/-- Every feasible flow has slope mass at most `q`, so the mass-`q` section
is an exposed face whenever a cover exists. -/
theorem flow_mass_le_of_integral_attainers {B : Finset Triple} {q : ℕ} (C : Circuit ↥B s)
    {ε γ : ℝ} (margin : ε+γ<1) (attainers : IntegralAttainersAbove C γ)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (room : q ≤ B.card)
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (candidate : Flow s) (feasible : Feasible C C.output candidate) :
    (∑ i, flowPoint C candidate (some i)) ≤ (q:ℝ) := by
  by_contra exceeds
  let mass : ℝ := ∑ i, flowPoint C candidate (some i)
  let delta : ℝ := mass-(q:ℝ)
  have positive : 0 < delta := sub_pos.mpr (lt_of_not_ge exceeds)
  let limit : ℝ := 2*(q:ℝ)+ε
  let shift : ℝ := (|limit-flowPoint C candidate none|+1)/delta
  have shift_nonneg : 0 ≤ shift := by dsimp [shift]; positivity
  obtain ⟨z,p,valid,value,coeff,bias⟩ := attainers (fun _ => shift)
  obtain ⟨mass_le,bias_le⟩ := natural_affine_bounds C margin banks room approx z p valid coeff bias
  have cap : (∑ i, (p i:ℝ)) ≤ (q:ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast mass_le
  have weighted := mul_le_mul_of_nonneg_left cap shift_nonneg
  have compare := (flow_sound C C.output candidate feasible (fun _ => shift)).trans_eq value.symm
  simp only [affineEval,coeff,weightedScore,← Finset.mul_sum] at compare
  change flowPoint C candidate none + shift*mass ≤ flowPoint C z none + shift*(∑ i, (p i:ℝ)) at compare
  change flowPoint C z none ≤ limit at bias_le
  have gap : shift*delta = |limit-flowPoint C candidate none|+1 := div_mul_cancel₀ _ positive.ne'
  have gap' : shift*mass-shift*(q:ℝ) = |limit-flowPoint C candidate none|+1 := by
    rw [← mul_sub]
    exact gap
  linarith only [weighted,compare,bias_le,gap',le_abs_self (limit-flowPoint C candidate none)]

private theorem cover_flow_above {B : Finset Triple} {q : ℕ} (C : Circuit ↥B s)
    {ε γ : ℝ} (margin : ε+γ<1) (accurate : 2*ε<1)
    (attainers : IntegralAttainersAbove C γ)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) :
    ∃ z : Flow s, Feasible C C.output z ∧ -γ ≤ flowPoint C z none ∧
      (fun v => flowPoint C z (some v)) = point b := by
  let w := rankProbe (selectedCoordinates b)
  obtain ⟨legal,score⟩ := rank_cover_probe_value banks b fit
  have lower := (approx w legal).1 b fit
  have peak : 2*(q:ℝ)-ε ≤ eval C w C.output := by
    change weightedScore w (point b) = 2*(q:ℝ) at score
    change weightedScore w (point b) ≤ eval C w C.output+ε at lower
    linarith only [score,lower]
  obtain ⟨z,p,valid,value,coeff,bias⟩ := attainers w
  have hits := (affineEval_nat C z p coeff w).symm.trans value
  have mask := rank_affine_eq_cover_of_attains (fun u allowed => (approx u allowed).2)
    banks degree room p bias margin (fun u _ => affine_lower C z p valid coeff u) b fit accurate peak hits
  exact ⟨z,valid,bias,(funext coeff).trans mask⟩

private theorem score_shift (w x : V → ℝ) (d : ℝ) :
    weightedScore (fun v => w v+d) x = weightedScore w x + d*(∑ v, x v) := by
  simp [weightedScore,add_mul,Finset.sum_add_distrib,Finset.mul_sum]

private theorem score_bounds (w x : V → ℝ) (A q : ℝ) (positive : 0 ≤ A)
    (size : ∀ i, |w i| ≤ A) (nonneg : ∀ i, 0 ≤ x i) (total : (∑ i, x i) ≤ q) :
    -q*A ≤ weightedScore w x ∧ weightedScore w x ≤ q*A := by
  have upper : weightedScore w x ≤ A*(∑ i, x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((abs_le.mp (size i)).2) (nonneg i)
  have lower : -A*(∑ i, x i) ≤ weightedScore w x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((abs_le.mp (size i)).1) (nonneg i)
  have bound : A*(∑ i, x i) ≤ A*q := mul_le_mul_of_nonneg_left total positive
  constructor <;> nlinarith only [lower,upper,bound]

private theorem mask_mass {B : Finset Triple} {q : ℕ}
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) : (∑ v, point b v) = (q:ℝ) := by
  have total := Polytope.matching_total B (point b) (subset_convexHull ℝ _ ⟨b,fit,rfl⟩)
  rw [banks 0] at total
  simpa only [weightedScore,one_mul] using total

/-- It suffices to bound the intercept of a single natural-slope optimal
flow in every direction. All flows remain in the mass-section formulation. -/
theorem projectedMassSlopes_eq_matchingPolytope {B : Finset Triple} {q : ℕ} (C : Circuit ↥B s)
    {ε γ : ℝ} (errorNonneg : 0≤ε) (interceptNonneg : 0≤γ) (margin : ε+γ<1) (accurate : 2*ε<1)
    (attainers : IntegralAttainersAbove C γ)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (possible : Satisfiable (perfectCNF B))
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε) :
    projectedMassSlopes C q = matchingPolytope B := by
  classical
  have getMask (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) :=
    cover_flow_above C margin accurate attainers banks degree room approx b fit
  obtain ⟨E⟩ := projectedMassSlopes_formulation C q
  apply le_antisymm
  · rintro x ⟨p,⟨⟨candidate,feasible,rfl⟩,candidateMass⟩,rfl⟩
    apply Polytope.mem_matchingPolytope_of_scores_slack B _ (ε-flowPoint C candidate none)
    intro w
    obtain ⟨seed,seedFit⟩ := possible
    obtain ⟨seedZ,seedValid,seedBias,seedSlope⟩ := getMask seed seedFit
    have seedMass := mask_mass banks seed seedFit
    let A : ℝ := ∑ i : ↥B, |w i|
    have A_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
    have abs_le_A (i : ↥B) : |w i| ≤ A :=
      Finset.single_le_sum (f:=fun j => |w j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    let shift : ℝ := 2*(q:ℝ)*A+(2*(q:ℝ)+ε)+γ+1
    have shift_nonneg : 0 ≤ shift := by dsimp [shift]; positivity
    let u (i : ↥B) := w i+shift
    obtain ⟨z,pNat,valid,attains,coeff,bias⟩ := attainers u
    have below (probe : ↥B → ℝ) (_ : RankInput B q probe) :
        flowPoint C z none + weightedScore probe (fun i => (pNat i:ℝ)) ≤ eval C probe C.output :=
      affine_lower C z pNat valid coeff probe
    obtain ⟨mass_le,intercept_cap⟩ := natural_affine_bounds C margin banks (by omega) approx
      z pNat valid coeff bias
    have massCast : (∑ i, (pNat i:ℝ)) = ((∑ i, pNat i : ℕ):ℝ) := by rw [Nat.cast_sum]
    have cap : (∑ i, (pNat i:ℝ)) ≤ (q:ℝ) := by rw [massCast]; exact_mod_cast mass_le
    have mass : (∑ i, pNat i) = q := by
      by_contra different
      have small : (∑ i, pNat i)+1 ≤ q := by omega
      have smallR : (∑ i, (pNat i:ℝ))+1 ≤ (q:ℝ) := by rw [massCast]; exact_mod_cast small
      have loss := mul_le_mul_of_nonneg_left smallR shift_nonneg
      have upper := (score_bounds w (fun i => (pNat i:ℝ)) A (q:ℝ) A_nonneg abs_le_A
        (fun i => Nat.cast_nonneg _) cap).2
      have seedNonneg (i : ↥B) : 0 ≤ point seed i := by cases h : seed i <;> simp [point,h]
      have lower := (score_bounds w (point seed) A (q:ℝ) A_nonneg abs_le_A seedNonneg seedMass.le).1
      have comparison := (flow_sound C C.output seedZ seedValid u).trans_eq attains.symm
      simp only [affineEval,seedSlope,coeff,u,score_shift,seedMass] at comparison
      have shift_eq : shift=2*(q:ℝ)*A+(2*(q:ℝ)+ε)+γ+1 := rfl
      nlinarith only [loss,upper,lower,comparison,intercept_cap,seedBias,shift_eq]
    obtain ⟨topBias,b,fit,mask⟩ := rank_affine_cover_of_mass_eq
      (fun probe legal => (approx probe legal).2) banks degree room pNat bias margin below mass
    have compare := (flow_sound C C.output candidate feasible u).trans_eq attains.symm
    change (∑ i, flowPoint C candidate (some i)) = (q:ℝ) at candidateMass
    simp only [affineEval,coeff,u,score_shift,candidateMass,mask,mask_mass banks b fit] at compare
    refine ⟨b,fit,?_⟩
    change weightedScore w (fun i => flowPoint C candidate (some i)) ≤
      weightedScore w (point b)+(ε-flowPoint C candidate none)
    linarith only [compare,topBias]
  · change convexHull ℝ (satPoints (perfectCNF B)) ⊆ projectedMassSlopes C q
    apply convexHull_min _ E.convex
    rintro _ ⟨flags,fit,rfl⟩
    obtain ⟨z,valid,_,mask⟩ := getMask flags fit
    refine ⟨flowPoint C z,⟨⟨z,valid,rfl⟩,?_⟩,mask⟩
    change (∑ i, flowPoint C z (some i)) = (q:ℝ)
    exact congrArg (fun x : ↥B → ℝ => ∑ i, x i) mask ▸ mask_mass banks flags fit

theorem rank_optimizer_formulation_of_integral_attainers {B : Finset Triple} {q : ℕ}
    (C : Circuit ↥B s) {ε γ : ℝ} (errorNonneg : 0≤ε) (interceptNonneg : 0≤γ)
    (margin : ε+γ<1) (accurate : 2*ε<1) (attainers : IntegralAttainersAbove C γ)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (possible : Satisfiable (perfectCNF B))
    (approx : ApproximatesRankOptimizer B q (fun w => eval C w C.output) ε) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*C.maximumGates.card)) :=
  projectedMassSlopes_eq_matchingPolytope C errorNonneg interceptNonneg margin accurate
    attainers banks degree room possible approx ▸ projectedMassSlopes_formulation C q

end PEqualNP.ResolutionCover.ScaledMaxPlus
