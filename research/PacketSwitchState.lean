import Mathlib

namespace PEqualNP.Research.PacketSwitchState

def run {α : Type*} (step : ℕ → α → α) (start : α) : ℕ → α
  | 0 => start
  | n + 1 => step n (run step start n)

def completedMerge (ordinary : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | 1 => false
  | n + 2 => completedMerge ordinary (n + 1) ||
      (ordinary n && !(ordinary (n + 1)))

variable {α : Type*}

structure Bands (step : ℕ → α → α) (ordinary : ℕ → Bool) where
  low : α → Prop
  high : α → Prop
  reflectedHigh : α → Prop
  ordinaryImage : α → Prop
  lowOut : ℕ → α
  ordinaryHighOut : ℕ → α
  reflectedHighOut : ℕ → α
  eachLow : ∀ n x, low x → step n x = lowOut n
  lowInvariant : ∀ n, low (lowOut n)
  ordinaryHigh : ∀ n x, ordinary n = true → high x → step n x = ordinaryHighOut n
  ordinaryHighInvariant : ∀ n, high (ordinaryHighOut n)
  reflectedHighStep :
    ∀ n x, ordinary n = false → reflectedHigh x → step n x = reflectedHighOut n
  reflectedHighInvariant : ∀ n, reflectedHigh (reflectedHighOut n)
  reflectedHighSubset : ∀ x, reflectedHigh x → high x
  ordinaryMapsIntoImage : ∀ n x, ordinary n = true → ordinaryImage (step n x)
  reflectedAfterOrdinary : ∀ n x, ordinary n = false → ordinaryImage x → step n x = lowOut n

theorem run_low {step : ℕ → α → α} {ordinary : ℕ → Bool} (bands : Bands step ordinary)
    (x : α) (hx : bands.low x) (n : ℕ) :
    run step x (n + 1) = bands.lowOut n := by
  induction n with
  | zero => exact bands.eachLow 0 x hx
  | succ n ih =>
      change step (n + 1) (run step x (n + 1)) = bands.lowOut (n + 1)
      rw [ih]
      exact bands.eachLow (n + 1) _ (bands.lowInvariant n)

theorem run_high {step : ℕ → α → α} {ordinary : ℕ → Bool} (bands : Bands step ordinary)
    (x : α) (hx : bands.reflectedHigh x) (n : ℕ) :
    run step x (n + 1) =
      if completedMerge ordinary (n + 1) then bands.lowOut n
      else if ordinary n then bands.ordinaryHighOut n else bands.reflectedHighOut n := by
  induction n with
  | zero =>
      cases hMode : ordinary 0 with
      | false =>
          simpa [run, completedMerge, hMode] using bands.reflectedHighStep 0 x hMode hx
      | true =>
          simpa [run, completedMerge, hMode] using
            bands.ordinaryHigh 0 x hMode (bands.reflectedHighSubset x hx)
  | succ n ih =>
      cases hMerge : completedMerge ordinary (n + 1) with
      | true =>
          rw [hMerge, ite_eq_left rfl] at ih
          change step (n + 1) (run step x (n + 1)) = _
          rw [ih]
          simpa [completedMerge, hMerge] using bands.eachLow (n + 1) _ (bands.lowInvariant n)
      | false =>
          rw [hMerge, ite_eq_right (by decide : (false : Bool) ≠ true)] at ih
          cases hMode : ordinary n <;> cases hNext : ordinary (n + 1)
          · rw [hMode, ite_eq_right (by decide : (false : Bool) ≠ true)] at ih
            change step (n + 1) (run step x (n + 1)) = _
            rw [ih]
            simpa [completedMerge, hMerge, hMode, hNext] using
              bands.reflectedHighStep (n + 1) _ hNext (bands.reflectedHighInvariant n)
          · rw [hMode, ite_eq_right (by decide : (false : Bool) ≠ true)] at ih
            change step (n + 1) (run step x (n + 1)) = _
            rw [ih]
            simpa [completedMerge, hMerge, hMode, hNext] using bands.ordinaryHigh (n + 1) _
              hNext (bands.reflectedHighSubset _ (bands.reflectedHighInvariant n))
          · change step (n + 1) (run step x (n + 1)) = _
            simpa [completedMerge, hMerge, hMode, hNext] using
              bands.reflectedAfterOrdinary (n + 1) (run step x (n + 1)) hNext
                (bands.ordinaryMapsIntoImage n (run step x n) hMode)
          · rw [hMode, ite_eq_left rfl] at ih
            change step (n + 1) (run step x (n + 1)) = _
            rw [ih]
            simpa [completedMerge, hMerge, hMode, hNext] using
              bands.ordinaryHigh (n + 1) _ hNext (bands.ordinaryHighInvariant n)

theorem run_coalesces {step : ℕ → α → α} {ordinary : ℕ → Bool} (bands : Bands step ordinary)
    (x y : α) (hx : bands.low x) (hy : bands.reflectedHigh y) (n : ℕ)
    (h : completedMerge ordinary (n + 1) = true) :
    run step x (n + 1) = run step y (n + 1) := by
  rw [run_low bands x hx n, run_high bands y hy n, h, ite_eq_left rfl]

end PEqualNP.Research.PacketSwitchState

#print axioms PEqualNP.Research.PacketSwitchState.run_low
#print axioms PEqualNP.Research.PacketSwitchState.run_high
#print axioms PEqualNP.Research.PacketSwitchState.run_coalesces
