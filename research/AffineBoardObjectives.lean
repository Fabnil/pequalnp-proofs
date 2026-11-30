import BalancedMidpointBound

namespace PEqualNP.ResolutionCover.Polytope

open scoped BigOperators

noncomputable def affinePullbackWeights {U V : Type} [Fintype V]
    (A : (U → ℝ) →ᵃ[ℝ] (V → ℝ)) (w : V → ℝ) : U → ℝ := by
  classical
  exact fun i => weightedScore w (A.linear (Pi.single i 1))

/-- Pull a weighted board objective through an affine map. The coefficients
are evaluations of its linear part on single-coordinate vectors. -/
theorem weightedScore_affine_pullback {U V : Type} [Fintype U] [Fintype V]
    (A : (U → ℝ) →ᵃ[ℝ] (V → ℝ)) (w : V → ℝ) (x : U → ℝ) :
    weightedScore w (A x) = weightedScore w (A 0) + weightedScore (affinePullbackWeights A w) x := by
  classical
  let f : (U → ℝ) →ₗ[ℝ] ℝ := (∑ v : V, w v • LinearMap.proj v).comp A.linear
  let κ (i : U) := f (Pi.single i (1:ℝ))
  have expansion (x : U → ℝ) : (∑ i, x i • Pi.single i (1:ℝ)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  have score (x : U → ℝ) : weightedScore κ x = f x := calc
    _ = ∑ i, x i • f (Pi.single i (1:ℝ)) := by simp [weightedScore, κ, smul_eq_mul, mul_comm]
    _ = f (∑ i, x i • Pi.single i (1:ℝ)) := by simp
    _ = _ := by rw [expansion]
  have image (x : U → ℝ) : A x = A.linear x + A 0 := by
    simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : U → ℝ) x
  have weights : affinePullbackWeights A w = κ := by
    funext i
    simp [affinePullbackWeights, κ, f, weightedScore]
  rw [image, weights, score, weightedScore]
  simp [f, weightedScore, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_comm]

theorem weightedScore_le_on_convexHull {V : Type} [Fintype V] {points : Set (V → ℝ)}
    (w : V → ℝ) {bound : ℝ} (upper : ∀ x ∈ points, weightedScore w x ≤ bound)
    {x : V → ℝ} (member : x ∈ convexHull ℝ points) : weightedScore w x ≤ bound := by
  let L : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v, w v • LinearMap.proj v
  have reads (y : V → ℝ) : L y = weightedScore w y := by
    simp [L, weightedScore, LinearMap.sum_apply]
  have convex : Convex ℝ (L ⁻¹' Set.Iic bound) := (convex_Iic bound).linear_preimage L
  have includes : points ⊆ L ⁻¹' Set.Iic bound := by
    intro y hy
    change L y ≤ bound
    exact (reads y).le.trans (upper y hy)
  have result := convexHull_min includes convex member
  exact (reads x).symm.le.trans result

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (rankProbe)
open Polytope (LinearFormulation matchingPolytope selectedCoordinates)

/-- Exact midpoint peaks at calibrated endpoints give an extended
formulation of any half-cover board, without choosing a particular family. -/
theorem midpoint_exact_matching_formulation {B : Finset Triple} {s q : ℕ}
    (C : Circuit ↥B s) (shape : SharedMinusUnit C) (half : B.card = 2*q) (qLarge : 3 ≤ q)
    (banks : ∀ i : Fin 3, (B.image (fun row => row i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (cert : RankCoverPeakCertificate B q (fun w => eval C w C.output) 0)
    (bottom : eval C (fun _ => 1) C.output ≤ (q:ℝ))
    (top : eval C (fun _ => 2) C.output ≤ 2*(q:ℝ))
    (peaks : ∀ b, Satisfies b (perfectCNF B) →
      3*(q:ℝ)/2 ≤ eval C (halfWeight (rankProbe (selectedCoordinates b))) C.output) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*C.maximumGates.card)) := by
  obtain ⟨t,D,_,basis,maxima,transfer,cap⟩ :=
    exists_certified_half_weight_transport C shape (le_refl 0) bottom top cert
      (fun b valid => by simpa only [sub_zero] using peaks b valid)
  rw [mul_zero] at transfer
  have form := calibrated_cover_peak_formulation_of_uniform D basis (by norm_num : (2:ℝ) < 3)
    banks degree (by omega) transfer (by simpa only [mul_comm] using cap)
  simpa only [maxima] using form

end PEqualNP.ResolutionCover.ScaledMaxPlus
