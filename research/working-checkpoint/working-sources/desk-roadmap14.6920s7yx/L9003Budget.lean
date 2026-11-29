import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_9003

-- The definitions and budget bounds preceding the addendum are replayed from the
-- local copy of the accepted #50344 construction in L4975Witness.lean.
namespace Refute2003.Budget

set_option maxHeartbeats 600000 in
private theorem square_le_expAux (j : ℕ) : (4+j)^2 ≤ 2^(4+j) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    calc
      (4+(j+1))^2 ≤ 2*(4+j)^2 := by nlinarith [Nat.zero_le j, Nat.zero_le (j ^ 2)]
      _ ≤ 2*2^(4+j) := Nat.mul_le_mul_left _ ih
      _ = 2^(4+(j+1)) := by
        rw [show 4+(j+1) = (4+j)+1 by omega, pow_succ]
        exact Nat.mul_comm _ _

set_option maxHeartbeats 600000 in
private theorem square_le_exp (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  have h := square_le_expAux (m-4)
  simpa [Nat.add_sub_of_le hm] using h

set_option maxHeartbeats 600000 in
theorem exists_exp_dominates (C d K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ C*(k+1)^d < 2^k := by
  let m := C+d+K+10
  let k := 2^m
  have hm4 : 4 ≤ m := by dsimp [m]; omega
  have hk : m^2 ≤ k := square_le_exp m hm4
  have hKm : K ≤ m := by dsimp [m]; omega
  have hCm : C ≤ m := by dsimp [m]; omega
  have hdm : d+2 ≤ m := by dsimp [m]; omega
  have hmself : m ≤ k := Nat.lt_two_pow_self.le
  have hlin : C+(m+1)*d < k := by
    have haux := Nat.mul_le_mul_right (m+1) hdm
    nlinarith
  have hC : C ≤ 2^C := Nat.lt_two_pow_self.le
  have hk1 : k+1 ≤ 2^(m+1) := by
    dsimp [k]
    rw [Nat.two_pow_succ m]
    have : 1 ≤ 2^m := Nat.one_le_two_pow
    omega
  refine ⟨k, hKm.trans hmself, ?_⟩
  calc
    C*(k+1)^d ≤ 2^C*(2^(m+1))^d := by gcongr
    _ = 2 ^ (C+(m+1)*d) := by rw [← pow_mul, ← pow_add]
    _ < 2^k := Nat.pow_lt_pow_right (by decide) hlin

set_option maxHeartbeats 600000 in
def q (k : ℕ) : ℕ := 2^(20*k)
set_option maxHeartbeats 600000 in
def cap (k : ℕ) : ℕ := 2^k
set_option maxHeartbeats 600000 in
def bins (k : ℕ) : ℕ := 2^(19*k+6)
set_option maxHeartbeats 600000 in
def charts (k : ℕ) : ℕ := 100*(k+1)
set_option maxHeartbeats 600000 in
def rounds (k : ℕ) : ℕ := 20*k+1
set_option maxHeartbeats 600000 in
def nPlane (k : ℕ) : ℕ := (q k)^2+q k+1

set_option maxHeartbeats 600000 in
def phaseUnits (k : ℕ) : ℕ :=
  bins k * ((q k)^2 + q k * (cap k)^8) + (q k)^2*cap k + (q k)^2

set_option maxHeartbeats 600000 in
def totalUnits (k C d : ℕ) : ℕ :=
  C*(k+1)^d*(charts k*rounds k*phaseUnits k + (q k)^2)

set_option maxHeartbeats 600000 in
theorem q_lt_round_power (k : ℕ) : q k < 2^(rounds k) := by
  exact Nat.pow_lt_pow_right (by decide) (by simp [rounds])

set_option maxHeartbeats 600000 in
theorem q_large (k : ℕ) (hk : 1 ≤ k) : 100 < q k := by
  have hpow : 2^20 ≤ 2^(20*k) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (by decide : 100 < 2^20).trans_le hpow

set_option maxHeartbeats 600000 in
theorem chart_count_bound (k : ℕ) : phaseUnits k ≤ 256*2^(59*k) := by
  have h0 : (q k)^2 = 2^(40*k) := by
    unfold q
    rw [← pow_mul]
    congr 1
    omega
  have h1 : q k * (cap k)^8 = 2^(28*k) := by
    unfold cap q
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have h2 : (q k)^2*cap k = 2^(41*k) := by
    rw [h0]
    unfold cap
    rw [← pow_add]
    congr 1
    omega
  have hG : bins k = 64*2^(19*k) := by
    unfold bins
    rw [pow_add]
    norm_num [Nat.mul_comm]
  rw [phaseUnits, h2, h0, h1, hG]
  have hA : 2^(19*k) * 2^(40*k) = 2^(59*k) := by
    rw [← pow_add]
    congr 1
    omega
  have hB : 2^(19*k) * 2^(28*k) = 2^(47*k) := by
    rw [← pow_add]
    congr 1
    omega
  have hle47 : 2^(47*k) ≤ 2^(59*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle41 : 2^(41*k) ≤ 2^(59*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle40 : 2^(40*k) ≤ 2^(59*k) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = 64*(2^(59*k) + 2^(47*k)) + 2^(41*k) + 2^(40*k) := by
      rw [Nat.mul_assoc, Nat.mul_add, hA, hB]
    _ ≤ 64*(2^(59*k) + 2^(59*k)) + 2^(59*k) + 2^(59*k) := by gcongr
    _ ≤ _ := by omega

set_option maxHeartbeats 600000 in
theorem total_bound (k C d : ℕ) :
    totalUnits k C d ≤ (2^20*C)*(k+1)^(d+2)*2^(59*k) := by
  have hr : rounds k ≤ 21*(k+1) := by unfold rounds; omega
  have hq2 : (q k)^2 ≤ 2^(59*k) := by
    unfold q
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold totalUnits
  calc
    _ ≤ C*(k+1)^d*(100*(k+1)*(21*(k+1))*(256*2^(59*k))+2^(59*k)) := by
      unfold charts
      gcongr
      exact chart_count_bound k
    _ ≤ C*(k+1)^d*(100*(k+1)*(21*(k+1))*(256*2^(59*k))
                    + (k+1)^2*2^(59*k)) := by
      gcongr
      simpa using (Nat.mul_le_mul_right (2^(59*k)) (Nat.one_le_pow 2 (k+1) (by omega)))
    _ = (537601*C)*(k+1)^(d+2)*2^(59*k) := by
      rw [pow_add]
      ring
    _ ≤ _ := by gcongr <;> norm_num

set_option maxHeartbeats 600000 in
theorem exists_small_total (C d K : ℕ) :
    ∃ k, max K 8 ≤ k ∧ 100*totalUnits k C d < q k * nPlane k := by
  obtain ⟨k,hk,hsmall⟩ := exists_exp_dominates (100*2^20*C) (d+2) (max K 8)
  refine ⟨k,hk,?_⟩
  calc
    100*totalUnits k C d ≤ 100*((2^20*C)*(k+1)^(d+2)*2^(59*k)) :=
      Nat.mul_le_mul_left _ (total_bound k C d)
    _ = ((100*2^20*C)*(k+1)^(d+2))*2^(59*k) := by ring
    _ < 2^k*2^(59*k) := Nat.mul_lt_mul_of_pos_right hsmall (by positivity)
    _ = q k * (q k)^2 := by
      unfold q
      rw [← pow_add, ← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ q k*nPlane k := by
      unfold nPlane
      exact Nat.mul_le_mul_left _ (by omega)

end Refute2003.Budget

namespace Refute2003

def specialCost (q : Nat) : Nat := q*(q+3) + q*(q+2) + (q+2) + 2

end Refute2003

namespace Refute2003.OuterConcrete

open Refute2003.Budget in
def groupCoef (k : Nat) : Nat := 10^24*(k+1)^8

open Refute2003.Budget in
def affineCharge (k : Nat) : Nat :=
  rounds k *
    (charts k * (bins k * (groupCoef k * ((q k)^2 + q k * (cap k)^8)) +
                      (q k)^2 * (groupCoef k * cap k)) +
          (q k)^2*(charts k+1)) + (q k)^2

open Refute2003.Budget in
theorem final_charge_le (k : Nat) :
    affineCharge k + specialCost (q k) + 2 ≤ totalUnits k (2*10^24) 8 := by
  let Q := q k
  let T := cap k
  let R := charts k
  let J := rounds k
  let G := bins k
  let C := groupCoef k
  let phase := phaseUnits k
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by decide)
  have hQ2 : Q ≤ Q^2 := by
    rw [pow_two]
    simpa using (Nat.mul_le_mul_right Q hQ)
  have hQ2pos : 1 ≤ Q^2 := hQ.trans hQ2
  have hR : 1 ≤ R := by dsimp [R,charts]; omega
  have hC : 16 ≤ C := by
    change 16 ≤ (10^24)*(k+1)^8
    have hP : 1 ≤ (k+1)^8 := Nat.one_le_pow _ _ (by omega)
    exact (by decide : 16 ≤ 10^24).trans (by
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (10^24) hP))
  have hC1 : 1 ≤ C := by omega
  have hTerms : Q^2*(R+1) ≤ C*R*Q^2 := by
    calc
      _ ≤ Q^2*(R+R) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*R*Q^2 := by ring
      _ ≤ C*R*Q^2 := by gcongr <;> omega
  have hRound : R*(G*(C*(Q^2+Q*T^8))+Q^2*(C*T))+Q^2*(R+1) ≤ C*R*phase := by
    calc
      _ ≤ R*(G*(C*(Q^2+Q*T^8))+Q^2*(C*T)) + C*R*Q^2 :=
        Nat.add_le_add_left hTerms _
      _ = _ := by dsimp [phase,phaseUnits,Q,T,G]; ring
  have hBase : Q^2 + specialCost Q + 2 ≤ C*Q^2 := by
    calc
      _ = 3*Q^2+6*Q+6 := by unfold specialCost; ring
      _ ≤ 3*Q^2+6*Q^2+6*Q^2 := by
        apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hQ2) _)
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left 6 hQ2pos
      _ ≤ C*Q^2 := by
        rw [show 3*Q^2+6*Q^2+6*Q^2=15*Q^2 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
  change J*(R*(G*(C*(Q^2+Q*T^8))+Q^2*(C*T))+Q^2*(R+1))+Q^2+specialCost Q+2
     ≤ totalUnits k (2*10^24) 8
  calc
    _ ≤ J*(C*R*phase)+ C*Q^2 := by
      rw [show J*(R*(G*(C*(Q^2+Q*T^8))+Q^2*(C*T))+Q^2*(R+1))+Q^2+specialCost Q+2 =
        J*(R*(G*(C*(Q^2+Q*T^8))+Q^2*(C*T))+Q^2*(R+1))+(Q^2+specialCost Q+2) by ring]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hRound) hBase
    _ = C*(R*J*phase+Q^2) := by ring
    _ ≤ _ := by
      change C*(R*J*phase+Q^2) ≤ (2*10^24)*(k+1)^8*(R*J*phase+Q^2)
      have hCl : (2*10^24)*(k+1)^8 = 2*C := by dsimp [C,groupCoef]; ring
      rw [hCl]
      exact Nat.mul_le_mul_right _ (by omega)


open Refute2003.Budget in
theorem exists_small_charge400 :
    ∃ k, 8 ≤ k ∧ 400 * (affineCharge k + specialCost (q k) + 2) < q k * nPlane k := by
  obtain ⟨k, hk, hs⟩ := exists_small_total (8 * 10^24) 8 8
  refine ⟨k, by simpa using hk, ?_⟩
  calc
    400 * (affineCharge k + specialCost (q k) + 2) ≤
      400 * totalUnits k (2 * 10^24) 8 := Nat.mul_le_mul_left _ (final_charge_le k)
    _ = 100 * totalUnits k (8 * 10^24) 8 := by
      unfold totalUnits
      ring
    _ < _ := hs

theorem q_ge_1000 (k : ℕ) (hk : 8 ≤ k) : 1000 ≤ Refute2003.Budget.q k := by
  change 1000 ≤ 2 ^ (20 * k)
  exact (by decide : 1000 ≤ 2 ^ 10).trans
    (Nat.pow_le_pow_right (by decide) (show 10 ≤ 20 * k by omega))

theorem or_padding_budget {q n : ℕ} (hq : 1000 ≤ q) (hn : n = q ^ 2 + q + 1) :
    400 * (2 * q ^ 2 + 1 + (q + 1) / 2) ≤ n * q := by
  have hfour : 4 * q ≤ q ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right q (show 4 ≤ q by omega)
  have hdiv : 1 + (q + 1) / 2 ≤ 2 * q := by omega
  calc
    _ ≤ 1000 * q ^ 2 := by omega
    _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq
    _ = q ^ 2 * q := Nat.mul_comm _ _
    _ ≤ n * q := Nat.mul_le_mul_right _ (by omega)

end Refute2003.OuterConcrete
end PEqualNP.Outside.L_meta_9003
