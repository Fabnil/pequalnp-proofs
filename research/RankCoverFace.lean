import ScaledMaxPlusTernaryMatching
import BinaryCoverSlopes
import MatchingSupportSeparation

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (RankInput ExactRankOptimizer rankProbe rank_slope_mass_le
  rank_slope_of_mass_eq rank_slope_eq_cover_of_attains)
open Polytope (LinearFormulation matchingPolytope weightedScore point selectedCoordinates satPoints)
open scoped BigOperators

variable {V : Type} [Fintype V] {s : ℕ}

/-- The total-degree section of the slopes is specified by a single equation. -/
noncomputable def massSlopes (C : Circuit V s) (q : ℕ) : Set (V → ℝ) :=
  zeroInterceptSlopes C C.output ∩ {x | (∑ v, x v) = (q:ℝ)}

theorem massSlopes_formulation (C : Circuit V s) (q : ℕ) :
    Nonempty (LinearFormulation (massSlopes C q) (2*C.maximumGates.card)) := by
  obtain ⟨E⟩ := zeroIntercept_formulation C C.output
  let mass : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v : V, LinearMap.proj v
  have eq : {x | mass.toAffineMap x = (q:ℝ)} = {x : V → ℝ | (∑ v, x v) = (q:ℝ)} := by
    ext x
    change mass x = _ ↔ _
    simp [mass, LinearMap.sum_apply]
  have cut := E.cut mass.toAffineMap (q:ℝ)
  rw [eq] at cut
  exact ⟨cut⟩

private theorem score_le_circuit (C : Circuit V s) (x w : V → ℝ)
    (member : x ∈ zeroInterceptSlopes C C.output) : weightedScore w x ≤ eval C w C.output := by
  obtain ⟨p, ⟨⟨z,valid,rfl⟩,bias⟩,rfl⟩ := member
  change flowPoint C z none = 0 at bias
  change weightedScore w (fun i => flowPoint C z (some i)) ≤ eval C w C.output
  simpa only [affineEval, bias, zero_add] using flow_sound C C.output z valid w

private theorem exists_natural_slope (C : Circuit V s) (natural : NatMaxPlus C) (w : V → ℝ) :
    ∃ p : V → ℕ, (fun i => (p i:ℝ)) ∈ zeroInterceptSlopes C C.output ∧
      weightedScore w (fun i => (p i:ℝ)) = eval C w C.output := by
  obtain ⟨z,p,valid,value,coeff⟩ := flow_attains_integral C natural C.output w
  have bias := flowPoint_none_of_natMaxPlus C natural z
  have values : (fun i => flowPoint C z (some i)) = fun i => (p i:ℝ) := funext coeff
  refine ⟨p, ⟨flowPoint C z,⟨⟨z,valid,rfl⟩,bias⟩,?_⟩, ?_⟩
  · exact values
  · simpa only [affineEval,bias,zero_add,values] using value

private theorem score_shift (w x : V → ℝ) (d : ℝ) :
    weightedScore (fun v => w v+d) x = weightedScore w x + d*(∑ v, x v) := by
  simp [weightedScore, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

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

/-- The mass equation defining the section is an upper supporting equation
for all slopes, even when their flows use fractional maximum branches. -/
theorem all_slopes_mass_le {B : Finset Triple} {q : ℕ} (C : Circuit ↥B s)
    (natural : NatMaxPlus C) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (room : q ≤ B.card) (exactness : ExactRankOptimizer B q (fun w => eval C w C.output))
    (x : ↥B → ℝ) (member : x ∈ zeroInterceptSlopes C C.output) : (∑ i, x i) ≤ (q:ℝ) := by
  obtain ⟨p,valid,attains⟩ := exists_natural_slope C natural (fun _ => 1)
  have cap := rank_slope_mass_le exactness banks room p (fun w _ => score_le_circuit C _ w valid)
  have le := (score_le_circuit C x (fun _ => 1) member).trans_eq attains.symm
  simp only [weightedScore, one_mul] at le
  exact le.trans (by exact_mod_cast cap)

private theorem cover_in_massSlopes {B : Finset Triple} {q : ℕ} (C : Circuit ↥B s)
    (natural : NatMaxPlus C) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (exactness : ExactRankOptimizer B q (fun w => eval C w C.output))
    (flags : ↥B → Bool) (fit : Satisfies flags (perfectCNF B)) : point flags ∈ massSlopes C q := by
  obtain ⟨p,member,attains⟩ := exists_natural_slope C natural (rankProbe (selectedCoordinates flags))
  have equal := rank_slope_eq_cover_of_attains exactness banks degree room p
    (fun w _ => score_le_circuit C _ w member) flags fit attains
  have total := Polytope.matching_total B (point flags)
    (subset_convexHull ℝ _ ⟨flags,fit,rfl⟩)
  rw [banks 0] at total
  refine ⟨equal ▸ member,?_⟩
  change (∑ v, point flags v) = (q:ℝ)
  simpa only [weightedScore,one_mul] using total

/-- There is an integral maximizer on the mass section. A sufficiently large
constant shift of the objective first maximizes total degree. The integral
mass gap makes that shift work even for arbitrary real directions. -/
private theorem massSlopes_attains_cover {B : Finset Triple} {q : ℕ} (C : Circuit ↥B s)
    (natural : NatMaxPlus C) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (possible : Satisfiable (perfectCNF B))
    (exactness : ExactRankOptimizer B q (fun w => eval C w C.output))
    (w x : ↥B → ℝ) (hx : x ∈ massSlopes C q) :
    ∃ flags, Satisfies flags (perfectCNF B) ∧ weightedScore w x ≤ weightedScore w (point flags) := by
  classical
  obtain ⟨seed,seedFit⟩ := possible
  obtain ⟨seedIn,seedSum⟩ := cover_in_massSlopes C natural banks degree room exactness seed seedFit
  let A : ℝ := ∑ i : ↥B, |w i|
  have A_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have abs_le_A (i : ↥B) : |w i| ≤ A :=
    Finset.single_le_sum (f:=fun j => |w j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  let shift : ℝ := 2*(q:ℝ)*A+1
  have nonneg_shift : 0 ≤ shift := by dsimp [shift]; positivity
  obtain ⟨p,member,attains⟩ := exists_natural_slope C natural (fun i => w i+shift)
  have below (u : ↥B → ℝ) (_ : RankInput B q u) :
      weightedScore u (fun i => (p i:ℝ)) ≤ (fun w => eval C w C.output) u :=
    score_le_circuit C _ u member
  have mass_le : (∑ i, p i) ≤ q :=
    rank_slope_mass_le exactness banks (by omega) p below
  have mass_cast : (∑ i, (p i:ℝ)) = ((∑ i, p i : ℕ):ℝ) := by push_cast; rfl
  have cap : (∑ i, (p i:ℝ)) ≤ (q:ℝ) := by rw [mass_cast]; exact_mod_cast mass_le
  have mass : (∑ i, p i) = q := by
    by_contra different
    have small : (∑ i, p i)+1 ≤ q := by omega
    have smallR : (∑ i, (p i:ℝ))+1 ≤ (q:ℝ) := by rw [mass_cast]; exact_mod_cast small
    have loss := mul_le_mul_of_nonneg_left smallR nonneg_shift
    have upper := (score_bounds w (fun i => (p i:ℝ)) A (q:ℝ) A_nonneg abs_le_A
      (fun i => Nat.cast_nonneg _) cap).2
    have seat_nonneg (i : ↥B) : 0 ≤ point seed i := by cases h : seed i <;> simp [point,h]
    have lower := (score_bounds w (point seed) A (q:ℝ) A_nonneg abs_le_A seat_nonneg seedSum.le).1
    have assess := (score_le_circuit C (point seed) (fun i => w i+shift) seedIn).trans_eq attains.symm
    rw [score_shift, score_shift, seedSum] at assess
    have shift_eq : shift = 2*(q:ℝ)*A+1 := rfl
    nlinarith only [loss,upper,lower,assess,shift_eq]
  obtain ⟨flags,good,slope⟩ := rank_slope_of_mass_eq exactness banks degree room p below mass
  have test := (score_le_circuit C x (fun i => w i+shift) hx.1).trans_eq attains.symm
  have sum_p : (∑ i, (p i:ℝ)) = (q:ℝ) := by rw [mass_cast,mass]
  rw [score_shift, score_shift, hx.2, sum_p, slope] at test
  exact ⟨flags,good,by linarith only [test]⟩

/-- Testing just the rank-q layer with exact integer max-plus computation
determines the perfect-cover polytope as a face of the circuit's flow image. -/
theorem massSlopes_eq_matchingPolytope {B : Finset Triple} {q : ℕ} (C : Circuit ↥B s)
    (natural : NatMaxPlus C) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (possible : Satisfiable (perfectCNF B))
    (exactness : ExactRankOptimizer B q (fun w => eval C w C.output)) :
    massSlopes C q = matchingPolytope B := by
  obtain ⟨E⟩ := massSlopes_formulation C q
  apply le_antisymm
  · intro x hx
    exact Polytope.mem_matchingPolytope_of_scores B x (fun w =>
      massSlopes_attains_cover C natural banks degree room possible exactness w x hx)
  · change convexHull ℝ (satPoints (perfectCNF B)) ⊆ massSlopes C q
    apply convexHull_min _ E.convex
    rintro _ ⟨flags,fit,rfl⟩
    exact cover_in_massSlopes C natural banks degree room exactness flags fit

theorem rank_optimizer_matching_formulation {B : Finset Triple} {q : ℕ} (C : Circuit ↥B s)
    (natural : NatMaxPlus C) (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (possible : Satisfiable (perfectCNF B))
    (exactness : ExactRankOptimizer B q (fun w => eval C w C.output)) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*C.maximumGates.card)) :=
  massSlopes_eq_matchingPolytope C natural banks degree room possible exactness ▸ massSlopes_formulation C q

end PEqualNP.ResolutionCover.ScaledMaxPlus
