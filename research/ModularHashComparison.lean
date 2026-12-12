import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.ModularHashComparison

def sign (bit : ZMod 2) : ℤ :=
  if bit = 0 then 1 else -1

private theorem sign_add_one (bit : ZMod 2) : sign (bit + 1) = -sign bit := by
  fin_cases bit <;> decide

variable {n h : ℕ}

/-- The parity character sums to zero on a binary kernel with an odd vector.
Otherwise its sum is the size of that kernel. -/
theorem kernel_character_sum
    (test : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2))
    (parity : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) [Fintype test.ker] :
    (∑ x : test.ker, sign (parity x)) =
      if ∀ x : test.ker, parity x = 0
      then (2 : ℤ) ^ Module.finrank (ZMod 2) test.ker
      else 0 := by
  classical
  split_ifs with heven
  · have hcard : Fintype.card test.ker = 2 ^ Module.finrank (ZMod 2) test.ker := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := test.ker), ZMod.card]
    simp only [sign, heven, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  · push Not at heven
    obtain ⟨a, ha⟩ := heven
    have ha1 : parity a = 1 := by
      generalize hv : parity a = t at ha ⊢
      fin_cases t
      · exact False.elim (ha rfl)
      · rfl
    have hneg : (∑ x : test.ker, sign (parity x)) =
        ∑ x : test.ker, -(sign (parity x)) := by
      refine Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => ?_)
      change sign (parity x) = -sign (parity ((x : Fin n → ZMod 2) + a))
      rw [map_add, ha1, sign_add_one, neg_neg]
    rw [Finset.sum_neg_distrib] at hneg
    omega

/-- At least h + k blocks supply k powers of two in the signed kernel mass. -/
theorem kernel_character_dvd
    (test : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2))
    (parity : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) [Fintype test.ker]
    (k : ℕ) (hle : h + k ≤ n) :
    (2 : ℤ) ^ k ∣ ∑ x : test.ker, (if parity x = 0 then (1 : ℤ) else -1) := by
  classical
  change (2 : ℤ) ^ k ∣ ∑ x : test.ker, sign (parity x)
  have hdim (j : ℕ) : Module.finrank (ZMod 2) (Fin j → ZMod 2) = j := by simp
  have hnull := LinearMap.finrank_range_add_finrank_ker test
  have hrank := Submodule.finrank_le test.range
  rw [hdim] at hnull hrank
  have hk : k ≤ Module.finrank (ZMod 2) test.ker := by omega
  rw [kernel_character_sum]
  split_ifs
  · exact pow_dvd_pow 2 hk
  · exact dvd_zero _

/-- Alternating finite difference on the selected coordinates. -/
def difference {ι : Type*} (value : Finset ι → ℤ) (s : Finset ι) : ℤ :=
  ∑ t ∈ s.powerset, (-1 : ℤ) ^ (s.card - t.card) * value t

private theorem difference_insert {ι : Type*} [DecidableEq ι]
    (value : Finset ι → ℤ) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    difference value (insert i s) =
      difference (fun t => value (insert i t)) s - difference value s := by
  unfold difference
  rw [Finset.sum_powerset_insert hi]
  have hcard : (insert i s).card = s.card + 1 := Finset.card_insert_of_notMem hi
  have hsub : ∀ t ∈ s.powerset, i ∉ t := by
    intro t ht hit
    exact hi (Finset.mem_powerset.mp ht hit)
  have hn : (∑ t ∈ s.powerset, (-1 : ℤ) ^ ((insert i s).card - t.card) * value t) =
      -(∑ t ∈ s.powerset, (-1 : ℤ) ^ (s.card - t.card) * value t) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have hc := Finset.card_le_card (Finset.mem_powerset.mp ht)
    rw [hcard, show s.card + 1 - t.card = s.card - t.card + 1 by omega, pow_succ]
    ring
  have hp : (∑ t ∈ s.powerset,
        (-1 : ℤ) ^ ((insert i s).card - (insert i t).card) * value (insert i t)) =
      ∑ t ∈ s.powerset, (-1 : ℤ) ^ (s.card - t.card) * value (insert i t) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [hcard, Finset.card_insert_of_notMem (hsub t ht), Nat.add_sub_add_right]
  rw [hn, hp]
  ring

/-- Summing all alternating differences recovers the value at the full set. -/
theorem sum_differences {ι : Type*} (value : Finset ι → ℤ) (s : Finset ι) :
    (∑ t ∈ s.powerset, difference value t) = value s := by
  classical
  induction s using Finset.induction_on generalizing value with
  | empty => simp [difference]
  | @insert i s hi ih =>
    rw [Finset.sum_powerset_insert hi, ih]
    have hsum : (∑ t ∈ s.powerset, difference value (insert i t)) =
        ∑ t ∈ s.powerset, (difference (fun z => value (insert i z)) t - difference value t) := by
      apply Finset.sum_congr rfl
      intro t ht
      apply difference_insert
      exact fun hit => hi (Finset.mem_powerset.mp ht hit)
    rw [hsum, Finset.sum_sub_distrib, ih, ih]
    ring

/-- Keep only the differences whose order is below the divisibility cutoff. -/
theorem truncated_modular_difference {ι : Type*} (value : Finset ι → ℤ)
    (s : Finset ι) (bound modulus : ℕ)
    (hdvd : ∀ t ∈ s.powerset, bound < t.card → (modulus : ℤ) ∣ difference value t) :
    (value s : ZMod modulus) =
      ∑ t ∈ s.powerset.filter (fun t => t.card ≤ bound), (difference value t : ZMod modulus) := by
  rw [← sum_differences value s, Int.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  split_ifs with h
  · rfl
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd t ht (Nat.lt_of_not_ge h))

/-- A square score implements an exact comparison over the integers. -/
theorem square_guard (a b : ℤ) : 0 < 1 - (a - b) ^ 2 ↔ a = b := by
  constructor
  · intro hab
    by_contra hne
    have hsq : 1 ≤ (a - b) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hprod := mul_nonneg
          (show 0 ≤ b - a - 1 by omega) (show 0 ≤ b - a + 1 by omega)
        nlinarith
      · have hprod := mul_nonneg
          (show 0 ≤ a - b - 1 by omega) (show 0 ≤ a - b + 1 by omega)
        nlinarith
    omega
  · rintro rfl
    norm_num

/-- Consecutive integer multiples share the nonlinear portion of the score. -/
theorem adjacent_scores (score modulus v : ℤ) :
    (1 - (score - modulus * (v + 1)) ^ 2) -
        (1 - (score - modulus * v) ^ 2) =
      2 * modulus * score - (2 * v + 1) * modulus ^ 2 := by
  ring

/-- Matching a public multiple of a modulus larger than the row count
requires that all row images be nonzero. -/
theorem modular_guard_sound {ι : Type*} (rows : Finset ι)
    (zeroImage : ι → Bool) (score modulus multiply : ℕ)
    (hsize : rows.card < modulus)
    (hres : score % modulus =
      (∑ i ∈ rows, if zeroImage i then 1 else 0) % modulus)
    (hpos : 0 < 1 - ((score : ℤ) - (modulus : ℤ) * (multiply : ℤ)) ^ 2) :
    ∀ i ∈ rows, zeroImage i = false := by
  have hmatch := (square_guard _ _).mp hpos
  have hmatch' : score = modulus * multiply := by exact_mod_cast hmatch
  have hzero : (∑ i ∈ rows, if zeroImage i then 1 else 0) = 0 := by
    have hcount : (∑ i ∈ rows, if zeroImage i then 1 else 0) ≤ rows.card := by
      calc
        _ ≤ ∑ _ ∈ rows, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro i _
          cases zeroImage i <;> simp
        _ = rows.card := by simp
    rw [hmatch', Nat.mul_mod_right, Nat.mod_eq_of_lt (hcount.trans_lt hsize)] at hres
    exact hres.symm
  intro i hi
  cases hz : zeroImage i with
  | false => rfl
  | true =>
    have hsingle : (if zeroImage i then 1 else 0) ≤
        ∑ j ∈ rows, if zeroImage j then 1 else 0 :=
      Finset.single_le_sum (f := fun j => if zeroImage j then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hi
    simp [hz, hzero] at hsingle

end PEqualNP.Research.ModularHashComparison

#print axioms PEqualNP.Research.ModularHashComparison.kernel_character_sum
#print axioms PEqualNP.Research.ModularHashComparison.kernel_character_dvd
#print axioms PEqualNP.Research.ModularHashComparison.sum_differences
#print axioms PEqualNP.Research.ModularHashComparison.truncated_modular_difference
#print axioms PEqualNP.Research.ModularHashComparison.square_guard
#print axioms PEqualNP.Research.ModularHashComparison.adjacent_scores
#print axioms PEqualNP.Research.ModularHashComparison.modular_guard_sound
