import Mathlib

namespace ModularSphereWeights

theorem fullDigit_choose_factorization {p u j : ℕ} (hp : p.Prime) (hj : j < p ^ u) :
    ((p ^ u - 1).choose j).factorization p = 0 := by
  have hpow : 0 < p ^ u := pow_pos hp.pos _
  have habove : j + 1 ≤ p ^ u := by omega
  have hchoose := Nat.add_one_mul_choose_eq (p ^ u - 1) j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p ^ u)] at hchoose
  have hfac := congrArg (fun n : ℕ => n.factorization p) hchoose
  rw [Nat.factorization_mul (show p ^ u ≠ 0 by positivity) (Nat.choose_ne_zero (by omega)),
    Nat.factorization_mul (Nat.choose_ne_zero habove) (Nat.succ_ne_zero j), Finsupp.add_apply,
    Finsupp.add_apply, Nat.factorization_pow_self hp] at hfac
  have heq := Nat.factorization_choose_prime_pow_add_factorization hp habove (by omega : j + 1 ≠ 0)
  simp only [Nat.succ_eq_add_one] at hfac
  omega

theorem shiftedChoose_pow_dvd {p u r k j e : ℕ} (hp : p.Prime)
    (hk : k < p ^ u) (hj : j ≤ k) (hpos : 0 < j) (hkDvd : p ^ r ∣ k)
    (hbudget : e + j.factorization p ≤ r) :
    p ^ e ∣ (p ^ u - 1 - j).choose (k - j) := by
  let n := p ^ u - 1
  have hkn : k ≤ n := by dsimp [n]; omega
  have hjn : j ≤ n := hj.trans hkn
  have hk0 : k ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hsub : k - j ≤ n - j := Nat.sub_le_sub_right hkn j
  have hchoose := Nat.choose_mul (n := n) (k := k) (s := j) hj
  have hfac := congrArg (fun n : ℕ => n.factorization p) hchoose
  rw [Nat.factorization_mul (Nat.choose_ne_zero hkn) (Nat.choose_ne_zero hj),
    Nat.factorization_mul (Nat.choose_ne_zero hjn) (Nat.choose_ne_zero hsub), Finsupp.add_apply,
    Finsupp.add_apply, fullDigit_choose_factorization hp hk,
    fullDigit_choose_factorization hp (hj.trans_lt hk), zero_add, zero_add] at hfac
  have hkr := (hp.pow_dvd_iff_le_factorization hk0).mp hkDvd
  have hchooseVal := Nat.factorization_le_factorization_choose_add (p := p) hj hj0
  exact (hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hsub)).mpr (by omega)

open Finset

def evaluate {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (W : Finset α) (c : Finset α → R) (x : Finset α) : R :=
  ∑ j ∈ W.powerset, if j ⊆ x then c j else 0

theorem sphere_picks_constant {α : Type*} [DecidableEq α] {p u r e d k : ℕ}
    (hp : p.Prime) (W : Finset α) (hW : W.card = p ^ u - 1) (hk : k < p ^ u)
    (hdiv : p ^ r ∣ k) (hbudget : e + Nat.log p d ≤ r)
    (c : Finset α → ZMod (p ^ e)) (hdegree : ∀ j ∈ W.powerset, d < j.card → c j = 0) :
    ∑ x ∈ W.powersetCard k, evaluate W c x = (W.card.choose k : ZMod (p ^ e)) * c ∅ := by
  simp only [evaluate]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ W.powersetCard k, c ∅ := by
      rw [sum_eq_single ∅]
      · simp
      · intro j hj hne
        by_cases hd : j.card ≤ d
        · by_cases hle : j.card ≤ k
          · rw [← sum_filter, sum_const,
              card_filter_powersetCard_subset _ _ _ (mem_powerset.mp hj) hle, nsmul_eq_mul]
            have hpos : 0 < j.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
            have hv : j.card.factorization p ≤ Nat.log p d := by
              apply Nat.le_log_of_pow_le hp.one_lt
              apply le_trans _ hd
              exact Nat.le_of_dvd hpos ((hp.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl)
            have hkill := shiftedChoose_pow_dvd hp hk hle hpos hdiv (by omega : e + j.card.factorization p ≤ r)
            rw [hW, (ZMod.natCast_eq_zero_iff _ _).mpr hkill, zero_mul]
          · refine sum_eq_zero fun x hx => ite_eq_right fun hsub => hle ?_
            exact (card_le_card hsub).trans_eq (mem_powersetCard.mp hx).2
        · simp [hdegree j hj (by omega)]
      · simp
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

theorem constant_vanishes_if_sphere_zero {α : Type*} [DecidableEq α] {p u r e d k : ℕ}
    (hp : p.Prime) (he : 0 < e) (W : Finset α) (hW : W.card = p ^ u - 1) (hk : k < p ^ u)
    (hdiv : p ^ r ∣ k) (hbudget : e + Nat.log p d ≤ r)
    (c : Finset α → ZMod (p ^ e)) (hdegree : ∀ j ∈ W.powerset, d < j.card → c j = 0)
    (hvanish : ∀ x ∈ W.powersetCard k, evaluate W c x = 0) : c ∅ = 0 := by
  have hsum := sphere_picks_constant hp W hW hk hdiv hbudget c hdegree
  rw [sum_eq_zero hvanish] at hsum
  have hunit : IsUnit (W.card.choose k : ZMod (p ^ e)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr
    intro hbad
    have hchoose : W.card.choose k ≠ 0 := Nat.choose_ne_zero (by rw [hW]; omega)
    have hfac := (hp.pow_dvd_iff_le_factorization hchoose).mp (by simpa using hbad : p ^ 1 ∣ W.card.choose k)
    rw [hW, fullDigit_choose_factorization hp hk] at hfac
    omega
  exact hunit.smul_eq_zero.mp (by simpa only [smul_eq_mul] using hsum.symm)

theorem exists_sphere_nonzero_of_constant_nonzero {α : Type*} [DecidableEq α] {p u r e d k : ℕ}
    (hp : p.Prime) (he : 0 < e) (W : Finset α) (hW : W.card = p ^ u - 1) (hk : k < p ^ u)
    (hdiv : p ^ r ∣ k) (hbudget : e + Nat.log p d ≤ r)
    (c : Finset α → ZMod (p ^ e)) (hdegree : ∀ j ∈ W.powerset, d < j.card → c j = 0)
    (hconstant : c ∅ ≠ 0) : ∃ x ∈ W.powersetCard k, evaluate W c x ≠ 0 := by
  contrapose! hconstant
  exact constant_vanishes_if_sphere_zero hp he W hW hk hdiv hbudget c hdegree hconstant

end ModularSphereWeights

#print axioms ModularSphereWeights.fullDigit_choose_factorization
#print axioms ModularSphereWeights.shiftedChoose_pow_dvd
#print axioms ModularSphereWeights.sphere_picks_constant
#print axioms ModularSphereWeights.constant_vanishes_if_sphere_zero
#print axioms ModularSphereWeights.exists_sphere_nonzero_of_constant_nonzero
