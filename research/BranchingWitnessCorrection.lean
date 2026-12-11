import Mathlib

namespace PEqualNP.Research.BranchingWitnessCorrection

open scoped BigOperators

variable {R : Type*} [CommRing R]

def localCap (a b : ℕ) (x y : R) : R :=
  0 ^ a * y ^ b + x * (1 ^ a * 0 ^ b - 0 ^ a * 0 ^ b)

theorem localCap_eq (a b : ℕ) (x y : R) :
    localCap a b x y = if a = 0 then y ^ b else if b = 0 then x else 0 := by
  cases a <;> cases b <;> simp [localCap]

theorem localCap_eq_of_regular (a b : ℕ) (x y : R)
    (ha : a ≤ 1) (hconsistent : a = 0 ∨ b = 0) :
    localCap a b x y = x ^ a * y ^ b := by
  rcases hconsistent with h | h
  · simp [h, localCap_eq]
  · by_cases hz : a = 0
    · simp [hz, localCap_eq]
    · have ha' : a = 1 := by omega
      simp [ha', h, localCap_eq]

theorem localCap_bool (a b : ℕ) (bit : Bool) :
    localCap a b (R := R) (if bit then 1 else 0) (if bit then 0 else 1) =
      if (a = 0 ∨ bit = true) ∧ (b = 0 ∨ bit = false) then 1 else 0 := by
  cases bit <;> cases a <;> cases b <;> simp [localCap]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem prod_add_of_sparse_difference (p e : ι → R) (affected : Finset ι) (t : ℕ)
    (hcard : affected.card ≤ t) (hzero : ∀ i ∉ affected, e i = 0) :
    (∑ S ∈ (Finset.univ : Finset ι).powerset.filter (fun S => S.card ≤ t),
      (∏ i ∈ S, e i) * ∏ i ∈ Finset.univ \ S, p i) = ∏ i, (e i + p i) := by
  rw [Finset.prod_add]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro S hS hnot
  have hlarge : t < S.card := Nat.lt_of_not_ge fun h =>
    hnot (Finset.mem_filter.mpr ⟨hS, h⟩)
  have hmiss : ∃ i ∈ S, i ∉ affected := by
    by_contra! hsub
    exact (not_lt_of_ge ((Finset.card_le_card hsub).trans hcard)) hlarge
  obtain ⟨i, hiS, hi⟩ := hmiss
  rw [Finset.prod_eq_zero hiS (hzero i hi), zero_mul]

def offending (a b : ι → ℕ) : Finset ι :=
  Finset.univ.filter (fun i => 1 < a i ∨ (0 < a i ∧ 0 < b i))

theorem bounded_path_correction (a b : ι → ℕ) (x y : ι → R) (t : ℕ)
    (hcard : (offending a b).card ≤ t) :
    (∑ S ∈ (Finset.univ : Finset ι).powerset.filter (fun S => S.card ≤ t),
      (∏ i ∈ S, (localCap (a i) (b i) (x i) (y i) - x i ^ a i * y i ^ b i)) *
        ∏ i ∈ Finset.univ \ S, x i ^ a i * y i ^ b i) =
      ∏ i, localCap (a i) (b i) (x i) (y i) := by
  let p : ι → R := fun i => x i ^ a i * y i ^ b i
  let e : ι → R := fun i => localCap (a i) (b i) (x i) (y i) - p i
  have hzero (i : ι) (hi : i ∉ offending a b) : e i = 0 := by
    have hreg : ¬ (1 < a i ∨ 0 < a i ∧ 0 < b i) := by simpa [offending] using hi
    have hle : a i ≤ 1 := by omega
    have hc : a i = 0 ∨ b i = 0 := by omega
    simp [e, p, localCap_eq_of_regular _ _ _ _ hle hc]
  simpa only [p, e, sub_add_cancel] using
    prod_add_of_sparse_difference p e (offending a b) t hcard hzero

omit [DecidableEq ι] in
theorem capped_path_eq_zero_of_conflict (a b : ι → ℕ) (x y : ι → R)
    (i : ι) (ha : 0 < a i) (hb : 0 < b i) :
    (∏ j, localCap (a j) (b j) (x j) (y j)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [localCap_eq, Nat.ne_of_gt ha, Nat.ne_of_gt hb]

omit [DecidableEq ι] in
theorem capped_path_bool (a b : ι → ℕ) (bits : ι → Bool) :
    (∏ i, localCap (a i) (b i) (R := R) (if bits i then 1 else 0) (if bits i then 0 else 1)) =
      if ∀ i, (a i = 0 ∨ bits i = true) ∧ (b i = 0 ∨ bits i = false)
      then 1 else 0 := by
  simp only [localCap_bool]
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

#print axioms localCap_eq
#print axioms bounded_path_correction
#print axioms capped_path_eq_zero_of_conflict
#print axioms capped_path_bool

end PEqualNP.Research.BranchingWitnessCorrection
