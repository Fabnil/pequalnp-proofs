import Mathlib

/-!
# Skipping aligned blocks in a bounded stack

The input to the formal result is divisibility of every full aligned block's
height change. The companion note derives it for bounded-degree clock
polynomials from divisibility of Reed–Muller weights.
-/

namespace AlignedStackReplay

theorem height_eq_of_dvd_sub {a b height modulus : Nat} (ha : a ≤ height)
    (hb : b ≤ height) (hmod : height < modulus)
    (hdiv : (modulus : ℤ) ∣ (b : ℤ) - (a : ℤ)) : a = b := by
  obtain ⟨q, hq⟩ := hdiv
  have hm : 0 ≤ (modulus : ℤ) := by positivity
  rcases lt_trichotomy q 0 with hqneg | hqzero | hqpos
  · have hlimit : (modulus : ℤ) * q ≤ -(modulus : ℤ) := by
      simpa using mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) hm
    omega
  · simp [hqzero] at hq
    omega
  · have hlimit : (modulus : ℤ) ≤ (modulus : ℤ) * q := by
      simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by omega) hm
    omega

theorem aligned_empty {α : Type*} {run : Nat → List α} {height modulus span stop : Nat}
    (hinit : run 0 = []) (hbound : ∀ i ≤ stop, (run i).length ≤ height)
    (hmod : height < modulus)
    (hdiv : ∀ k, (k + 1) * span ≤ stop →
      (modulus : ℤ) ∣ ((run ((k + 1) * span)).length : ℤ) -
        ((run (k * span)).length : ℤ)) :
    ∀ k, k * span ≤ stop → run (k * span) = [] := by
  intro k
  induction k with
  | zero => simpa using hinit
  | succ k ih =>
      intro hk
      have hk' : k * span ≤ stop :=
        (Nat.mul_le_mul_right span (Nat.le_succ k)).trans hk
      have heq := height_eq_of_dvd_sub (hbound _ hk') (hbound _ hk) hmod (hdiv k hk)
      rw [ih hk'] at heq
      exact List.eq_nil_of_length_eq_zero heq.symm

def replay {α : Type*} (step : Nat → List α → List α) (begin : Nat)
    (initial : List α) : Nat → List α
  | 0 => initial
  | length + 1 => step (begin + length) (replay step begin initial length)

theorem run_eq_replay {α : Type*} (step : Nat → List α → List α) (run : Nat → List α)
    (hstep : ∀ i, run (i + 1) = step i (run i)) (begin length : Nat) :
    run (begin + length) = replay step begin (run begin) length := by
  induction length with
  | zero => rfl
  | succ length ih => rw [Nat.add_succ, hstep, replay, ih]

theorem skip_full_aligned_blocks {α : Type*} (step : Nat → List α → List α)
    (run : Nat → List α) {height modulus span stop : Nat}
    (hstep : ∀ i, run (i + 1) = step i (run i))
    (hinit : run 0 = []) (hbound : ∀ i ≤ stop, (run i).length ≤ height)
    (hmod : height < modulus)
    (hdiv : ∀ k, (k + 1) * span ≤ stop →
      (modulus : ℤ) ∣ ((run ((k + 1) * span)).length : ℤ) -
        ((run (k * span)).length : ℤ)) :
    run stop = replay step (stop / span * span) [] (stop % span) := by
  have hbegin := Nat.div_mul_le_self stop span
  have hlast := aligned_empty hinit hbound hmod hdiv (stop / span) hbegin
  have hsplit : stop / span * span + stop % span = stop := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div stop span
  calc
    run stop = run (stop / span * span + stop % span) := congrArg run hsplit.symm
    _ = replay step (stop / span * span) (run (stop / span * span)) (stop % span) :=
      run_eq_replay step run hstep _ _
    _ = replay step (stop / span * span) [] (stop % span) := by rw [hlast]

#print axioms height_eq_of_dvd_sub
#print axioms aligned_empty
#print axioms skip_full_aligned_blocks

end AlignedStackReplay
