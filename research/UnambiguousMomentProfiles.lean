import Mathlib

open Finset

namespace UnambiguousMomentProfiles

section Pulses

variable {I W K : Type*} [Fintype W] [CommRing K]
variable {L : I → Type*} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- The signed mass placed on two marked states of one block. -/
def pulse (i : I) (lo hi s : L i) : K :=
  (if s = lo then 1 else 0) - (if s = hi then 1 else 0)

theorem pulse_moment (i : I) (lo hi : L i) (probe : L i → K) :
    ∑ s, pulse i lo hi s * probe s = probe lo - probe hi := by
  simp [pulse, sub_mul, ite_mul, sum_sub_distrib]

variable [Fintype I] [DecidableEq I]

/-- A tensor of these two-point differences factors against every product probe. -/
theorem tensor_moment (lo hi : ∀ i, L i) (probe : ∀ i, L i → K) :
    ∑ x : ∀ i, L i, (∏ i, pulse i (lo i) (hi i) (x i)) * (∏ i, probe i (x i)) =
      ∏ i, (probe i (lo i) - probe i (hi i)) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i s ↦ pulse i (lo i) (hi i) s * probe i s)]
  simp_rw [pulse_moment]

/-- The moment generator uses local differences, without summing the lifted rows. -/
theorem lifted_moment (lo hi : W → ∀ i, L i)
    (accept : W → K) (probe : ∀ i, L i → K) :
    (∑ x : ∀ i, L i,
      (∑ w, accept w * ∏ i, pulse i (lo w i) (hi w i) (x i)) *
        ∏ i, probe i (x i)) =
      ∑ w, accept w * ∏ i, (probe i (lo w i) - probe i (hi w i)) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, tensor_moment]

/-- Omitting one block hides the underlying witness predicate. -/
theorem unqueried_block (lo hi : W → ∀ i, L i)
    (accept : W → K) (probe : ∀ i, L i → K)
    (j : I) (hj : ∀ s, probe j s = 1) :
    (∑ x : ∀ i, L i,
      (∑ w, accept w * ∏ i, pulse i (lo w i) (hi w i) (x i)) *
        ∏ i, probe i (x i)) = 0 := by
  rw [lifted_moment]
  apply sum_eq_zero
  intro w _
  have hprod : ∏ i, (probe i (lo w i) - probe i (hi w i)) = 0 :=
    prod_eq_zero (mem_univ j) (by rw [hj, hj, sub_self])
  rw [hprod, mul_zero]

end Pulses

section Zeta

variable {A K : Type*} [DecidableEq A] [AddCommGroup K]

def moment (T : Finset (Finset A)) (z : Finset A → K) (S : Finset A) : K :=
  ∑ U ∈ T.filter (fun U ↦ S ⊆ U), z U

/-- On known support whose rows have at most d ones, order-d moments determine
the entire arithmetic table, including non-Boolean tables. -/
theorem truncated_moments_injective (T : Finset (Finset A)) (d : ℕ)
    (hT : ∀ S ∈ T, S.card ≤ d) (u v : Finset A → K)
    (hm : ∀ S : Finset A, S.card ≤ d → moment T u S = moment T v S) :
    ∀ S ∈ T, u S = v S := by
  classical
  intro Z hZ
  by_contra hz
  let mismatch := T.filter fun S ↦ u S ≠ v S
  have hN : mismatch.Nonempty := ⟨Z, mem_filter.mpr ⟨hZ, hz⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image mismatch card hN
  have hsT := (mem_filter.mp hS).1
  have hsDiff := (mem_filter.mp hS).2
  have he := hm S (hT S hsT)
  unfold moment at he
  have hsum : ∑ U ∈ T.filter (fun U ↦ S ⊆ U), (u U - v U) = 0 := by
    rw [sum_sub_distrib, he, sub_self]
  rw [sum_eq_single_of_mem S (mem_filter.mpr ⟨hsT, Subset.rfl⟩)] at hsum
  · exact hsDiff (sub_eq_zero.mp hsum)
  · intro U hU hneq
    rw [sub_eq_zero]
    by_contra hu
    have hc := hmax U (mem_filter.mpr ⟨(mem_filter.mp hU).1, hu⟩)
    have eq := eq_of_subset_of_card_le (mem_filter.mp hU).2 hc
    exact hneq eq.symm

end Zeta

section Binary

variable {X W Row : Type*} [Fintype W]

/-- A signed sum of witness indicators added to a known parity baseline. -/
def relaxed (active negative : Row → Bool) (getInput : Row → X)
    (compatible : Row → W → Bool) (accept : X → W → Bool) (row : Row) : ℤ :=
  if active row then
    let n : ℤ := (univ.filter fun w ↦ accept (getInput row) w && compatible row w).card
    if negative row then 1 - n else n
  else 0

/-- The distinguished row for an input admits all its witnesses. If its
orientation is positive, two witnesses make the unique table non-Boolean. -/
theorem relaxed_binary_iff (active negative : Row → Bool) (getInput : Row → X)
    (compatible : Row → W → Bool) (accept : X → W → Bool)
    (hprobe : ∀ x, ∃ row, active row = true ∧ negative row = false ∧
      getInput row = x ∧ ∀ w, compatible row w = true) :
    (∀ row, relaxed active negative getInput compatible accept row = 0 ∨
      relaxed active negative getInput compatible accept row = 1) ↔
      ∀ x, (univ.filter fun w ↦ accept x w).card ≤ 1 := by
  constructor
  · intro h x
    obtain ⟨row, ha, hn, hx, hmatch⟩ := hprobe x
    have hr := h row
    have he : relaxed active negative getInput compatible accept row =
        ((univ.filter fun w ↦ accept x w).card : ℤ) := by
      simp [relaxed, ha, hn, hx, hmatch]
    rw [he] at hr
    omega
  · intro h row
    have hcard :
        (univ.filter fun w ↦ accept (getInput row) w && compatible row w).card ≤ 1 :=
      (card_le_card (fun w hw ↦ mem_filter.mpr ⟨mem_univ _, by
        have hboth := (mem_filter.mp hw).2
        rw [Bool.and_eq_true] at hboth
        exact hboth.1⟩)).trans (h (getInput row))
    cases ha : active row <;> cases hn : negative row <;>
      simp only [relaxed, ha, hn, Bool.false_eq_true, eq_self, ite_false, ite_true, true_or] <;> omega

end Binary

end UnambiguousMomentProfiles
