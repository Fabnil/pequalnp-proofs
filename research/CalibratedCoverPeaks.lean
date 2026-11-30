import MinusProbeWitnesses
import RankAffineProximity

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (RankInput rankProbe rankInput_rankProbe weightedScore_rankProbe
  rank_cover_score_le_top rank_affine_cover_of_mass_eq
  rank_affine_eq_cover_of_attains)
open Polytope (LinearFormulation matchingPolytope satPoints point selectedCoordinates weightedScore)
open scoped BigOperators

/-- Evaluate a tagged affine form at a constant weight vector. -/
noncomputable def taggedUniformValue {V : Type} [Fintype V] (u : ℝ) :
    (V ⊕ Bool → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (.inr true) - LinearMap.proj minusCoordinate + u • taggedSlopeMass

theorem taggedUniformValue_apply {V : Type} [Fintype V] (u : ℝ) (x : V ⊕ Bool → ℝ) :
    taggedUniformValue u x = x (.inr true) - x minusCoordinate + u * taggedSlopeMass x := by
  simp only [taggedUniformValue, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]

private theorem taggedSlopeMass_exponent {V : Type} [Fintype V] (p : (V ⊕ Bool) →₀ ℕ) :
    taggedSlopeMass (NewtonFlow.Circuit.exponent p) = ((∑ t : V, p (.inl t) : ℕ) : ℝ) := by
  rw [taggedSlopeMass_apply, Nat.cast_sum]
  rfl

theorem taggedUniformValue_le {V : Type} [Fintype V] {s : ℕ} (C : Circuit V s)
    (shape : SharedMinusUnit C) (u : ℝ) {x : V ⊕ Bool → ℝ} (member : x ∈ minusTaggedPolytope C) :
    taggedUniformValue u x ≤ eval C (fun _ => u) C.output := by
  have bound := minusTaggedPolytope_affine_le C shape member (fun _ => u)
  rw [taggedUniformValue_apply, taggedSlopeMass_apply, Finset.mul_sum]
  exact bound

private theorem weight_le_twice_mass {B : Finset Triple} (S : Finset ↥B) (p : ↥B → ℕ) :
    weightedScore (rankProbe S) (fun t => (p t : ℝ)) ≤ 2 * ((∑ t, p t : ℕ) : ℝ) := by
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have cap : rankProbe S t ≤ 2 := by
    by_cases h : t ∈ S <;> norm_num [rankProbe, h]
  exact mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _)

private theorem rank_can_double_slope {B : Finset Triple} {q : ℕ} (p : ↥B → ℕ)
    (mass : (∑ t, p t) ≤ q) (room : q ≤ B.card) :
    ∃ S : Finset ↥B, S.card = q ∧
      weightedScore (rankProbe S) (fun t => (p t : ℝ)) = 2 * ((∑ t, p t : ℕ) : ℝ) := by
  classical
  let support := Finset.univ.filter (fun t => 0 < p t)
  have small : support.card ≤ ∑ t, p t := calc
    _ = ∑ _t ∈ support, (1 : ℕ) := by simp
    _ ≤ ∑ t ∈ support, p t := Finset.sum_le_sum (fun t ht => (Finset.mem_filter.mp ht).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have enough : q ≤ (Finset.univ : Finset ↥B).card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using room
  obtain ⟨S, fits, _, card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ support) (small.trans mass) enough
  have full : (∑ t : ↥B, (p t : ℝ)) = ∑ t ∈ S, (p t : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro t _ out
    have zero : p t = 0 :=
      Nat.eq_zero_of_not_pos (fun h => out (fits (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    simp [zero]
  refine ⟨S, card, ?_⟩
  rw [weightedScore_rankProbe, Nat.cast_sum, ← full]
  ring

private theorem certificate_cap {B : Finset Triple} {q : ℕ} {F : (↥B → ℝ) → ℝ}
    {ε : ℝ} (cert : RankCoverPeakCertificate B q F ε)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (w : ↥B → ℝ) (legal : RankInput B q w) : F w ≤ 2*(q:ℝ)+ε := by
  obtain ⟨b, fit, upper⟩ := cert.1 w legal
  linarith only [upper, rank_cover_score_le_top banks legal b fit]

private theorem gap_zero_on_positive_weight {I : Type} [Fintype I]
    {w f : I → ℝ} (nonnegative : ∀ i, 0 ≤ w i * f i)
    (zero : (∑ i, w i * f i) = 0) (i : I) (positive : 0 < w i) : f i = 0 := by
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonnegative i)).mp zero i
    (Finset.mem_univ i)
  exact (mul_eq_zero.mp term).resolve_left positive.ne'

/-- Keep the slopes in the intersection of the saturated uniform-score section
and the prescribed slope-mass section. -/
noncomputable def calibratedCoverSlopes {V : Type} [Fintype V] {s : ℕ}
    (C : Circuit V s) (q : ℕ) (u : ℝ) : Set (V → ℝ) :=
  taggedInputSlope '' ((minusTaggedPolytope C ∩ {x | taggedUniformValue u x = u*(q:ℝ)}) ∩
    {x | taggedSlopeMass x = (q:ℝ)})

theorem calibratedCoverSlopes_formulation {V : Type} [Fintype V] {s : ℕ}
    (C : Circuit V s) (q : ℕ) (u : ℝ) :
    Nonempty (LinearFormulation (calibratedCoverSlopes C q u) (2*C.maximumGates.card)) := by
  obtain ⟨form⟩ := minusTaggedPolytope_formulation C
  let sliced := (form.cut (taggedUniformValue u).toAffineMap (u*(q:ℝ))).cut
    taggedSlopeMass.toAffineMap (q:ℝ)
  exact ⟨sliced.project taggedInputSlope.toAffineMap rfl⟩

private theorem cover_mem_calibratedCoverSlopes {B : Finset Triple} {q s : ℕ} {u : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (above : 2 < u)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) 0)
    (calibrates : eval C (fun _ => u) C.output ≤ u*(q:ℝ))
    (b : ↥B → Bool) (fit : Satisfies b (perfectCNF B)) : point b ∈ calibratedCoverSlopes C q u := by
  let w := rankProbe (selectedCoordinates b)
  obtain ⟨z, valid, hits⟩ := flow_attains C C.output w
  obtain ⟨p, legal, _, hit⟩ := exists_monomial_of_attaining_flow C shape w z valid hits le_rfl
  let x := NewtonFlow.Circuit.exponent p
  have member : x ∈ minusTaggedPolytope C := taggedExponent_mem legal
  have high := (taggedUniformValue_le C shape u member).trans calibrates
  rw [taggedUniformValue_apply, taggedSlopeMass_exponent] at high
  have cap := weight_le_twice_mass (selectedCoordinates b) (fun t => p (.inl t))
  have peak : 2*(q:ℝ) ≤ eval C w C.output := by simpa [w] using cert.2 b fit
  have massLe : ((∑ t : ↥B, p (.inl t) : ℕ):ℝ) ≤ (q:ℝ) := by
    by_contra! large
    have positive := mul_pos (sub_pos.mpr above) (sub_pos.mpr large)
    change (p (.inr true):ℝ) - (p minusCoordinate:ℝ) + u * ((∑ t : ↥B, p (.inl t) : ℕ):ℝ) ≤ _ at high
    nlinarith only [positive, peak, hit, cap, high]
  have bias : -(0:ℝ) ≤ (p (.inr true):ℝ) - (p minusCoordinate:ℝ) := by
    linarith only [peak, hit, cap, massLe]
  have slope : taggedInputSlope x = point b :=
    rank_affine_eq_cover_of_attains cert.1 banks degree room (fun t => p (.inl t)) bias
      (by norm_num) (fun probe _ => tagged_monomial_affine_le C shape legal probe)
      b fit (by norm_num) (cert.2 b fit) hit
  have total := Polytope.matching_total B (point b) (subset_convexHull ℝ _ ⟨b,fit,rfl⟩)
  rw [banks 0] at total
  have mass : taggedSlopeMass x = (q:ℝ) := by
    rw [taggedSlopeMass_apply]
    change (∑ t, taggedInputSlope x t) = _
    rw [slope]
    simpa only [weightedScore, one_mul] using total
  have value : taggedUniformValue u x = u*(q:ℝ) := by
    have upper := (taggedUniformValue_le C shape u member).trans calibrates
    apply le_antisymm upper
    rw [taggedUniformValue_apply, mass]
    change _ ≤ (p (.inr true):ℝ) - (p minusCoordinate:ℝ) + u*(q:ℝ)
    linarith only [bias]
  exact ⟨x, ⟨⟨member, value⟩, mass⟩, slope⟩

theorem calibratedCoverSlopes_eq_matchingPolytope {B : Finset Triple} {q s : ℕ} {u : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (above : 2 < u)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) 0)
    (calibrates : eval C (fun _ => u) C.output ≤ u*(q:ℝ)) :
    calibratedCoverSlopes C q u = matchingPolytope B := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, ⟨⟨member, high⟩, mass⟩, rfl⟩
    obtain ⟨I, inst, w, p, nonneg, total, legal, center⟩ := minusTaggedPolytope_combination member
    let X (i : I) := NewtonFlow.Circuit.exponent (p i)
    let m (i : I) := ∑ t : ↥B, p i (.inl t)
    have xMass (i : I) : taggedSlopeMass (X i) = (m i : ℝ) := taggedSlopeMass_exponent (p i)
    have upper (i : I) : taggedUniformValue u (X i) ≤ u*(q:ℝ) :=
      (taggedUniformValue_le C shape u (taggedExponent_mem (legal i))).trans calibrates
    have avgValue : (∑ i, w i * taggedUniformValue u (X i)) = u*(q:ℝ) := by
      rw [← high, ← center, map_sum]
      simp only [map_smul, smul_eq_mul, X]
    have highEach (i : I) (positive : 0 < w i) : taggedUniformValue u (X i) = u*(q:ℝ) := by
      have zero : (∑ i, w i * (u*(q:ℝ) - taggedUniformValue u (X i))) = 0 := by
        rw [Finset.sum_congr rfl (fun _ _ => mul_sub _ _ _), Finset.sum_sub_distrib,
          ← Finset.sum_mul, total, one_mul, avgValue, sub_self]
      have eq := gap_zero_on_positive_weight
        (fun j => mul_nonneg (nonneg j) (sub_nonneg.mpr (upper j))) zero i positive
      exact (sub_eq_zero.mp eq).symm
    have large (i : I) (positive : 0 < w i) : q ≤ m i := by
      by_contra! small
      obtain ⟨S, size, score⟩ := rank_can_double_slope (fun t => p i (.inl t)) small.le (by omega)
      have fit := rankInput_rankProbe S size
      have bound := (tagged_monomial_affine_le C shape (legal i) (rankProbe S)).trans
        (certificate_cap cert banks _ fit)
      rw [score] at bound
      have atUniform := highEach i positive
      rw [taggedUniformValue_apply, xMass] at atUniform
      change (p i (.inr true):ℝ) - (p i minusCoordinate:ℝ) + u * (m i:ℝ) = _ at atUniform
      have smallR : (m i:ℝ) < (q:ℝ) := by exact_mod_cast small
      have positive := mul_pos (sub_pos.mpr above) (sub_pos.mpr smallR)
      nlinarith only [positive, atUniform, bound]
    have avgMass : (∑ i, w i * (m i : ℝ)) = (q:ℝ) := by
      rw [← mass, ← center, map_sum]
      simp only [map_smul, smul_eq_mul, ← xMass, X]
    have massEach (i : I) (positive : 0 < w i) : m i = q := by
      have zero : (∑ i, w i * ((m i : ℝ) - (q:ℝ))) = 0 := by
        rw [Finset.sum_congr rfl (fun _ _ => mul_sub _ _ _), Finset.sum_sub_distrib,
          ← Finset.sum_mul, total, one_mul, avgMass, sub_self]
      have nneg (j : I) : 0 ≤ w j * ((m j : ℝ) - (q:ℝ)) := by
        rcases (nonneg j).eq_or_lt with zero | pos
        · simp [← zero]
        · have enough : (q:ℝ) ≤ (m j:ℝ) := by exact_mod_cast large j pos
          exact mul_nonneg pos.le (sub_nonneg.mpr enough)
      have eq := sub_eq_zero.mp (gap_zero_on_positive_weight nneg zero i positive)
      exact_mod_cast eq
    have enough : q ≤ (Finset.univ : Finset ↥B).card := by
      rw [Finset.card_univ, Fintype.card_coe]
      omega
    obtain ⟨S,_,size⟩ := Finset.exists_subset_card_eq enough
    obtain ⟨seed,fit,_⟩ := cert.1 _ (rankInput_rankProbe S size)
    have cover (i : I) : ∃ b, Satisfies b (perfectCNF B) ∧
        (0 < w i → taggedInputSlope (X i) = point b) := by
      by_cases pos : 0 < w i
      · have count := massEach i pos
        have atUniform := highEach i pos
        rw [taggedUniformValue_apply, xMass, count] at atUniform
        change (p i (.inr true):ℝ) - (p i minusCoordinate:ℝ) + u*(q:ℝ) = _ at atUniform
        have bias : -(0:ℝ) ≤ (p i (.inr true):ℝ) - (p i minusCoordinate:ℝ) := by
          linarith only [atUniform]
        obtain ⟨_, b, valid, same⟩ := rank_affine_cover_of_mass_eq cert.1 banks degree room
          (fun t => p i (.inl t)) bias (by norm_num)
          (fun probe _ => tagged_monomial_affine_le C shape (legal i) probe) count
        exact ⟨b,valid,fun _ => same⟩
      · exact ⟨seed,fit,fun positive => (pos positive).elim⟩
    choose b valid same using cover
    change taggedInputSlope x ∈ convexHull ℝ (satPoints (perfectCNF B))
    refine mem_convexHull_of_exists_fintype w (fun i => point (b i)) nonneg total
      (fun i => ⟨b i,valid i,rfl⟩) ?_
    rw [← center, map_sum]
    simp only [map_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases pos : 0 < w i
    · rw [← same i pos]
    · have zero : w i = 0 := le_antisymm (le_of_not_gt pos) (nonneg i)
      simp [zero]
  · obtain ⟨form⟩ := calibratedCoverSlopes_formulation C q u
    change convexHull ℝ (satPoints (perfectCNF B)) ⊆ calibratedCoverSlopes C q u
    apply convexHull_min _ form.convex
    rintro _ ⟨b,fit,rfl⟩
    exact cover_mem_calibratedCoverSlopes C shape above banks degree room cert calibrates b fit

/-- An upper bound at one uniform weight above two supplements exact rank caps and
cover peaks to recover the perfect-cover polytope as a flow projection. -/
theorem calibrated_cover_peak_formulation_of_uniform {B : Finset Triple} {q s : ℕ} {u : ℝ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (above : 2 < u)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) 0)
    (calibrates : eval C (fun _ => u) C.output ≤ u*(q:ℝ)) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*C.maximumGates.card)) :=
  calibratedCoverSlopes_eq_matchingPolytope C shape above banks degree room cert calibrates ▸
    calibratedCoverSlopes_formulation C q u

theorem calibrated_cover_peak_formulation {B : Finset Triple} {q s : ℕ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C)
    (banks : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (room : q+3 ≤ B.card)
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) 0)
    (calibrates : eval C (fun _ => 3) C.output ≤ 3*(q:ℝ)) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*C.maximumGates.card)) :=
  calibrated_cover_peak_formulation_of_uniform (u := 3) C shape (by norm_num) banks degree room cert calibrates

end PEqualNP.ResolutionCover.ScaledMaxPlus
