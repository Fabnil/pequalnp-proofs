import Mathlib

namespace PEqualNP.Research.KernelProbeProfile

open scoped BigOperators

variable {X T I K : Type*} [DecidableEq X] [Fintype T] [AddGroup T]
  [Fintype I] [Field K]

def sampleSum (S : Finset X) (phase : X → T → K) (t : T) : K :=
  ∑ x ∈ S, phase x t

theorem singleton_phase_cover (S : Finset X) (anchor : X) (hAnchorMem : anchor ∈ S)
    (phase : X → T → K)
    (hAdd : ∀ x ∈ S, ∀ t u, phase x (t + u) = phase x t * phase x u)
    (hAnchor : ∀ t, phase anchor t ≠ 0) (frequency : I → T) (coeff : I → K)
    (value : K) (hValue : value ≠ 0)
    (hSingleton : ∀ x ∈ S, (∑ i, coeff i * phase x (frequency i)) =
      if x = anchor then value else 0) :
    open scoped Classical in
      Fintype.card T ≤ Fintype.card I *
        ((Finset.univ : Finset T).filter (fun t => sampleSum S phase t ≠ 0)).card := by
  classical
  let live := (Finset.univ : Finset T).filter (fun t => sampleSum S phase t ≠ 0)
  let nearby (i : I) := live.map (Equiv.addRight (frequency i)).symm.toEmbedding
  have hCover : (Finset.univ : Finset T) ⊆ (Finset.univ : Finset I).biUnion nearby := by
    intro t _
    have hTransform : (∑ i, coeff i * sampleSum S phase (t + frequency i)) =
        phase anchor t * value := by
      simp only [sampleSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ = ∑ x ∈ S, phase x t * ∑ i, coeff i * phase x (frequency i) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hAdd x hx]
          ring
        _ = _ := by
          rw [Finset.sum_congr rfl (fun x hx => congrArg (phase x t * ·) (hSingleton x hx))]
          simp [mul_ite, hAnchorMem]
    have hSome : ∃ i, sampleSum S phase (t + frequency i) ≠ 0 := by
      by_contra! h
      simp only [h, mul_zero, Finset.sum_const_zero] at hTransform
      exact (mul_ne_zero (hAnchor t) hValue) hTransform.symm
    obtain ⟨i, hi⟩ := hSome
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, Finset.mem_map.mpr ?_⟩
    refine ⟨t + frequency i, by simp [live, hi], ?_⟩
    change (Equiv.addRight (frequency i)).symm ((Equiv.addRight (frequency i)) t) = t
    exact Equiv.symm_apply_apply _ _
  change Fintype.card T ≤ Fintype.card I * live.card
  calc
    _ = (Finset.univ : Finset T).card := by simp
    _ ≤ ((Finset.univ : Finset I).biUnion nearby).card := Finset.card_le_card hCover
    _ ≤ ∑ i, (nearby i).card := Finset.card_biUnion_le
    _ = _ := by simp [nearby]

#print axioms singleton_phase_cover

end PEqualNP.Research.KernelProbeProfile
