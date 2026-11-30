import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.Polytope

open PerfectCover (Triple perfectCNF)
open scoped BigOperators

/-- Witnessed output widths on coordinatewise unit differences are bounded
by the sum of the column ℓ₁ masses of a linear projection. -/
theorem l1_projection_total_width_le {I J : Type} [Fintype I] [Fintype J]
    (L : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (α : ℝ)
    (lip : ∀ x y, l1Distance (L x) (L y) ≤ α*l1Distance x y)
    (widths : J → ℝ)
    (witnesses : ∀ j, ∃ x y, (∀ i, |x i-y i| ≤ 1) ∧ widths j ≤ |(L x) j-(L y) j|) :
    (∑ j, widths j) ≤ α*(Fintype.card I:ℝ) := by
  classical
  let basis (i : I) : I → ℝ := Pi.single i 1
  let coefficient (i : I) (j : J) := (L (basis i)) j
  have expansion (z : I → ℝ) : (∑ i, z i • basis i) = z := by
    funext k
    simp [basis, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  have evaluates (z : I → ℝ) (j : J) : (L z) j = ∑ i, z i*coefficient i j := calc
    _ = (L (∑ i, z i • basis i)) j := by rw [expansion]
    _ = _ := by simp [coefficient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have basisNorm (i : I) : l1Distance (basis i) 0 = 1 := by
    simp only [l1Distance, Pi.zero_apply, sub_zero]
    rw [Finset.sum_eq_single i]
    · simp [basis]
    · intro k _ ne
      simp [basis, ne]
    · simp
  have columns (i : I) : (∑ j, |coefficient i j|) ≤ α := by
    have bound := lip (basis i) 0
    rw [basisNorm, mul_one] at bound
    simpa only [l1Distance, map_zero, Pi.zero_apply, sub_zero, coefficient] using bound
  have rows (j : J) : widths j ≤ ∑ i, |coefficient i j| := by
    obtain ⟨x,y,unit,span⟩ := witnesses j
    calc
      _ ≤ |(L (x-y)) j| := by simpa only [map_sub, Pi.sub_apply] using span
      _ = |∑ i, (x i-y i)*coefficient i j| := by simp only [evaluates, Pi.sub_apply]
      _ ≤ ∑ i, |(x i-y i)*coefficient i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (unit i)
  calc
    _ ≤ ∑ j, ∑ i, |coefficient i j| := Finset.sum_le_sum (fun j _ => rows j)
    _ = ∑ i, ∑ j, |coefficient i j| := Finset.sum_comm
    _ ≤ ∑ _i : I, α := Finset.sum_le_sum (fun i _ => columns i)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem card_le_of_l1_projection_unit_width {I J : Type} [Fintype I] [Fintype J]
    (L : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (α : ℝ)
    (lip : ∀ x y, l1Distance (L x) (L y) ≤ α*l1Distance x y)
    (witnesses : ∀ j, ∃ x y, (∀ i, |x i-y i| ≤ 1) ∧ 1 ≤ |(L x) j-(L y) j|) :
    (Fintype.card J:ℝ) ≤ α*(Fintype.card I:ℝ) := by
  simpa using l1_projection_total_width_le L α lip (fun _ => (1:ℝ)) witnesses

/-- In particular, the row count limits how much a projection onto a
polytope with binary endpoints in every coordinate can contract ℓ₁. -/
theorem matchingPolytope_projection_card_le {B : Finset Triple} {J : Type} [Fintype J]
    {target : Set (J → ℝ)} (L : (↥B → ℝ) →ₗ[ℝ] (J → ℝ)) (α : ℝ)
    (lip : ∀ x y, l1Distance (L x) (L y) ≤ α*l1Distance x y)
    (projects : L '' matchingPolytope B = target)
    (endpoints : ∀ j, (∃ x ∈ target, x j = 0) ∧ (∃ y ∈ target, y j = 1)) :
    (Fintype.card J:ℝ) ≤ α*(B.card:ℝ) := by
  have cube : matchingPolytope B ⊆ Set.Icc (0 : ↥B → ℝ) (fun _ => 1) := by
    change convexHull ℝ (satPoints (perfectCNF B)) ⊆ _
    refine convexHull_min ?_ (convex_Icc _ _)
    rintro _ ⟨b,_,rfl⟩
    constructor <;> intro i <;> cases h : b i <;> simp [point,h]
  have witnesses (j : J) :
      ∃ x y, (∀ i, |x i-y i| ≤ 1) ∧ 1 ≤ |(L x) j-(L y) j| := by
    obtain ⟨⟨a,ha,zero⟩,⟨b,hb,one⟩⟩ := endpoints j
    rw [← projects] at ha hb
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    refine ⟨x,y,?_,?_⟩
    · intro i
      have lx : 0 ≤ x i := (cube hx).1 i
      have ux : x i ≤ 1 := (cube hx).2 i
      have ly : 0 ≤ y i := (cube hy).1 i
      have uy : y i ≤ 1 := (cube hy).2 i
      exact abs_le.mpr ⟨by linarith only [lx,uy], by linarith only [ux,ly]⟩
    · norm_num [zero,one]
  simpa only [Fintype.card_coe] using card_le_of_l1_projection_unit_width L α lip witnesses

end PEqualNP.ResolutionCover.Polytope
