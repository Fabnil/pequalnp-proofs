import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

namespace PEqualNP.Research.RankSupportShattering

open scoped BigOperators

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq J]
variable {r : ℕ}

/-- The sets of nonzero columns in a matrix given by a rank factorization. -/
noncomputable def supportFamily (rows : I → (Fin r → K) →ₗ[K] K)
    (cols : J → Fin r → K) : Finset (Finset J) := by
  classical
  exact Finset.univ.image fun i => Finset.univ.filter fun j => rows i (cols j) ≠ 0

theorem linearIndependent_of_shatters (rows : I → (Fin r → K) →ₗ[K] K)
    (cols : J → Fin r → K) (S : Finset J) (hS : (supportFamily rows cols).Shatters S) :
    LinearIndependent K (fun j : S => cols j) := by
  classical
  rw [linearIndependent_iff']
  intro T a hsum j hj
  obtain ⟨support, hsupport, htrace⟩ := hS.exists_inter_eq_singleton j.property
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hsupport
  have isolated (k : S) : rows i (cols k) ≠ 0 ↔ k = j := by
    have trace : (k : J) ∈ S ∩ (Finset.univ.filter fun l => rows i (cols l) ≠ 0)
        ↔ (k : J) ∈ ({(j : J)} : Finset J) := by rw [hi, htrace]
    rw [Subtype.ext_iff]
    simpa only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      k.property, Finset.mem_singleton] using trace
  have scalar_sum : ∑ k ∈ T, a k * rows i (cols k) = 0 := by
    simpa only [map_sum, map_smul, map_zero, smul_eq_mul] using congrArg (rows i) hsum
  rw [Finset.sum_eq_single_of_mem j hj] at scalar_sum
  · exact (mul_eq_zero.mp scalar_sum).resolve_right ((isolated j).2 rfl)
  · intro k _ hkj
    rw [not_ne_iff.mp ((isolated k).not.mpr hkj), mul_zero]

theorem vcDim_le_rank_width (rows : I → (Fin r → K) →ₗ[K] K)
    (cols : J → Fin r → K) : (supportFamily rows cols).vcDim ≤ r := by
  unfold Finset.vcDim
  apply Finset.sup_le
  intro S hS
  have independent := linearIndependent_of_shatters rows cols S (Finset.mem_shatterer.mp hS)
  have h := LinearIndependent.fintype_card_le_finrank independent
  simpa [Module.finrank_fintype_fun_eq_card] using h

end PEqualNP.Research.RankSupportShattering

#print axioms PEqualNP.Research.RankSupportShattering.linearIndependent_of_shatters
#print axioms PEqualNP.Research.RankSupportShattering.vcDim_le_rank_width
