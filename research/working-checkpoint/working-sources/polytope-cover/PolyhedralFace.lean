import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.ResolutionCover.PolyhedralFace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {r m : ℕ}

def feasible (le : Fin r → E →ᵃ[ℝ] ℝ) (eq : Fin m → E →ᵃ[ℝ] ℝ) : Set E :=
  {z | (∀ i, le i z ≤ 0) ∧ ∀ j, eq j z = 0}

private theorem midpoint_value (a : E →ᵃ[ℝ] ℝ) (y z : E) :
    a (AffineMap.lineMap y z (1 / 2 : ℝ)) = (a y + a z) / 2 := by
  rw [a.apply_lineMap,AffineMap.lineMap_apply_ring]
  ring

/-- Averaging one witness at a time makes each indicated inequality strict on the same face. -/
private theorem strict_face_point (le : Fin r → E →ᵃ[ℝ] ℝ) (eq : Fin m → E →ᵃ[ℝ] ℝ)
    (f : E →ᵃ[ℝ] ℝ) (nonempty : ∃ y ∈ feasible le eq, f y = 0) (I : Finset (Fin r))
    (witnesses : ∀ i ∈ I, ∃ y ∈ feasible le eq, f y = 0 ∧ le i y < 0) :
    ∃ y ∈ feasible le eq, f y = 0 ∧ ∀ i ∈ I, le i y < 0 := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy,zero⟩ := nonempty
    exact ⟨y,hy,zero,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨y,hy,zeroY,strictY⟩ := ih (fun j hj => witnesses j (Finset.mem_insert_of_mem hj))
    obtain ⟨z,hz,zeroZ,strictZ⟩ := witnesses i (Finset.mem_insert_self i I)
    let w := AffineMap.lineMap y z (1 / 2 : ℝ)
    have midpoint (a : E →ᵃ[ℝ] ℝ) : a w = (a y + a z) / 2 := midpoint_value a y z
    have hw : w ∈ feasible le eq := by
      refine ⟨fun j => ?_,fun j => ?_⟩
      · rw [midpoint]
        linarith [hy.1 j,hz.1 j]
      · rw [midpoint,hy.2 j,hz.2 j,zero_add,zero_div]
    refine ⟨w,hw,by rw [midpoint,zeroY,zeroZ,zero_add,zero_div],fun j hj => ?_⟩
    rw [midpoint]
    rcases Finset.mem_insert.mp hj with same | present
    · subst j
      linarith [hy.1 i,strictZ]
    · linarith [strictY j present,hz.1 j]

private theorem positive_below_finite {I : Type*} [Fintype I] (bound : I → ℝ)
    (pos : ∀ i, 0 < bound i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ bound i := by
  classical
  let values : Finset ℝ := insert 1 (Finset.univ.image bound)
  have nonempty : values.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have allPos (a : ℝ) (ha : a ∈ values) : 0 < a := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact zero_lt_one
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact pos i
  refine ⟨values.min' nonempty,allPos _ (Finset.min'_mem _ _),fun i => ?_⟩
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem bound (Finset.mem_univ i)))

/-- A nonempty affine zero face separates a point off the face by one of its tight inequalities. -/
theorem exists_tight_constraint (le : Fin r → E →ᵃ[ℝ] ℝ) (eq : Fin m → E →ᵃ[ℝ] ℝ)
    (f : E →ᵃ[ℝ] ℝ) (nonnegative : ∀ z ∈ feasible le eq, 0 ≤ f z)
    (zero_nonempty : ∃ z ∈ feasible le eq, f z = 0) (x : E) (hx : x ∈ feasible le eq)
    (xPos : 0 < f x) : ∃ i, le i x < 0 ∧ ∀ y ∈ feasible le eq, f y = 0 → le i y = 0 := by
  classical
  by_contra noConstraint
  let I : Finset (Fin r) := Finset.univ.filter (fun i => ∃ z ∈ feasible le eq, f z = 0 ∧ le i z < 0)
  have witnesses (i : Fin r) (hi : i ∈ I) : ∃ z ∈ feasible le eq, f z = 0 ∧ le i z < 0 :=
    (Finset.mem_filter.mp hi).2
  obtain ⟨y,hy,zeroY,strictY⟩ := strict_face_point le eq f zero_nonempty I witnesses
  have tight (i : Fin r) (missing : i ∉ I) (z : E) (hz : z ∈ feasible le eq) (zeroZ : f z = 0) :
      le i z = 0 := by
    apply le_antisymm (hz.1 i)
    by_contra neg
    exact missing (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,zeroZ,lt_of_not_ge neg⟩)
  have tightX (i : Fin r) (missing : i ∉ I) : le i x = 0 := by
    apply le_antisymm (hx.1 i)
    by_contra neg
    exact noConstraint ⟨i,lt_of_not_ge neg,tight i missing⟩
  let bound (i : Fin r) : ℝ := if i ∈ I then (-le i y) / (|le i y - le i x| + 1) else 1
  have denom_pos (i : Fin r) : 0 < |le i y - le i x| + 1 := by linarith [abs_nonneg (le i y - le i x)]
  have bound_pos (i : Fin r) : 0 < bound i := by
    by_cases hi : i ∈ I
    · simpa only [bound,ite_eq_left hi] using div_pos (neg_pos.mpr (strictY i hi)) (denom_pos i)
    · simp [bound,hi]
  obtain ⟨ε,εPos,small⟩ := positive_below_finite bound bound_pos
  let w := AffineMap.lineMap y x (-ε)
  have eval (a : E →ᵃ[ℝ] ℝ) : a w = a y + ε * (a y - a x) := by
    change a (AffineMap.lineMap y x (-ε)) = _
    rw [a.apply_lineMap,AffineMap.lineMap_apply_ring']
    ring
  have hw : w ∈ feasible le eq := by
    refine ⟨fun i => ?_,fun j => ?_⟩
    · rw [eval]
      by_cases hi : i ∈ I
      · have small_i : ε ≤ (-le i y) / (|le i y - le i x| + 1) := by
          simpa only [bound,ite_eq_left hi] using small i
        have cap := (le_div_iff₀ (denom_pos i)).mp small_i
        have gap : le i y - le i x ≤ |le i y - le i x| + 1 := by
          linarith [le_abs_self (le i y - le i x)]
        have mul := mul_le_mul_of_nonneg_left gap εPos.le
        linarith only [cap,mul]
      · rw [tight i hi y hy zeroY,tightX i hi]
        simp
    · rw [eval,hy.2 j,hx.2 j]
      simp
  have negative : f w < 0 := by
    rw [eval,zeroY,zero_add,zero_sub]
    exact mul_neg_of_pos_of_neg εPos (neg_lt_zero.mpr xPos)
  exact (not_lt_of_ge (nonnegative w hw)) negative

end PEqualNP.ResolutionCover.PolyhedralFace
