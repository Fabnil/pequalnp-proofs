import Mathlib

namespace PEqualNP.Research.ObliviousPairCut

def clipped (lo hi x : ℤ) : ℤ := min hi (max lo x)

def signedStep (N d x : ℤ) : ℤ := clipped 0 N (x + d)

/-- A track in the common normalized interval undergoes the signed step
without either saturation. -/
theorem live_track_step (N y old next : ℤ) (live : 0 ≤ y ∧ y ≤ N - 2)
    (height : 0 ≤ next ∧ next ≤ 2) :
    signedStep N (next - old) (y + old) = y + next := by
  unfold signedStep clipped
  omega

theorem up_pair_reset (N x : ℤ) (width : 2 ≤ N) (inside : 0 ≤ x ∧ x ≤ N) :
    signedStep N 1 (signedStep N 1 x) - 2 = clipped 0 (N - 2) x := by
  unfold signedStep clipped
  omega

theorem down_pair_reset (N x : ℤ) (width : 2 ≤ N) (inside : 0 ≤ x ∧ x ≤ N) :
    signedStep N (-1) (signedStep N (-1) x) = clipped 0 (N - 2) (x - 2) := by
  unfold signedStep clipped
  omega

/-- Before a reset, label by the state attained at that reset. From the
reset onward, keep just the selected live tracks. -/
def resetCut {S W : Type*} (reset : ℕ) (toReset : ℕ → S → S)
    (track : ℕ → W → S) (good : W → Prop) (t : ℕ) (s : S) : Prop :=
  if t < reset then ∃ w, good w ∧ toReset t s = track reset w
  else ∃ w, good w ∧ s = track t w

theorem reset_cut_step {S W : Type*} (reset : ℕ) (step : ℕ → S → S)
    (toReset : ℕ → S → S) (track : ℕ → W → S) (good : W → Prop)
    (prefixStep : ∀ t < reset, ∀ s, toReset (t + 1) (step t s) = toReset t s)
    (resetId : ∀ s, toReset reset s = s)
    (trackStep : ∀ t, reset ≤ t → ∀ w, step t (track t w) = track (t + 1) w)
    (t : ℕ) (s : S) (selected : resetCut reset toReset track good t s) :
    resetCut reset toReset track good (t + 1) (step t s) := by
  by_cases before : t < reset
  · obtain ⟨w, chosen, agrees⟩ := by simpa [resetCut, before] using selected
    by_cases nextBefore : t + 1 < reset
    · simp only [resetCut, ite_eq_left nextBefore]
      exact ⟨w, chosen, (prefixStep t before s).trans agrees⟩
    · have boundary : t + 1 = reset := by omega
      have transition := prefixStep t before s
      rw [boundary, resetId] at transition
      simpa [resetCut, nextBefore, boundary] using
        (show ∃ w, good w ∧ step t s = track reset w from
          ⟨w, chosen, transition.trans agrees⟩)
  · have nextAfter : ¬ t + 1 < reset := by omega
    obtain ⟨w, chosen, agrees⟩ := by simpa [resetCut, before] using selected
    have transition : step t s = track (t + 1) w :=
      agrees ▸ trackStep t (by omega) w
    simpa [resetCut, nextAfter] using
      (show ∃ w, good w ∧ step t s = track (t + 1) w from ⟨w, chosen, transition⟩)

def down (s : Fin 4) : Fin 4 := ⟨s.val - 1, (Nat.sub_le _ _).trans_lt s.isLt⟩

/-- `Fin` addition wraps, so the saturated up letter uses the natural
representative rather than the modular addition in `Fin 4`. -/
def saturatingUp (s : Fin 4) : Fin 4 := ⟨min 3 (s.val + 1), (min_le_left _ _).trans_lt (by decide)⟩

def tile (enabled : Bool) (s : Fin 4) : Fin 4 :=
  if enabled then down (down (saturatingUp (saturatingUp s)))
  else down (saturatingUp (down (saturatingUp s)))

private theorem tile_low (enabled : Bool) : tile enabled 1 = 1 := by
  cases enabled <;> decide

private theorem tile_top (enabled : Bool) : tile enabled 2 = if enabled then 1 else 2 := by
  cases enabled <;> decide

def scan (flags : List Bool) (s : Fin 4) : Fin 4 :=
  flags.foldl (fun x enabled => tile enabled x) s

private theorem scan_low (flags : List Bool) : scan flags 1 = 1 := by
  induction flags with
  | nil => rfl
  | cons enabled flags ih => simpa [scan, tile_low] using ih

theorem scan_top (flags : List Bool) :
    scan flags 2 = if true ∈ flags then 1 else 2 := by
  induction flags with
  | nil => simp [scan]
  | cons enabled flags ih =>
    cases enabled
    · simpa [scan, tile_top] using ih
    · simpa [scan, tile_top] using scan_low flags

theorem canonical_suffix_bit (flags : List Bool) :
    saturatingUp (scan flags 2) ≠ 3 ↔ true ∈ flags := by
  by_cases hit : true ∈ flags
  · simp only [scan_top, hit, ite_eq_left, iff_true]
    decide
  · simp only [scan_top, hit, iff_false, not_not]
    decide

/-- The candidate normalized height from the terminal parity and local sign. -/
def candidateHeight (terminalOdd oddFromEnd up : Bool) : ℤ :=
  if terminalOdd != oddFromEnd then 1 else if up then 0 else 2

theorem terminal_clearances_ordered (oddFromEnd up : Bool) :
    1 - candidateHeight true oddFromEnd up ≤ 2 - candidateHeight false oddFromEnd up := by
  cases oddFromEnd <;> cases up <;> decide

end PEqualNP.Research.ObliviousPairCut

#print axioms PEqualNP.Research.ObliviousPairCut.live_track_step
#print axioms PEqualNP.Research.ObliviousPairCut.up_pair_reset
#print axioms PEqualNP.Research.ObliviousPairCut.down_pair_reset
#print axioms PEqualNP.Research.ObliviousPairCut.reset_cut_step
#print axioms PEqualNP.Research.ObliviousPairCut.scan_top
#print axioms PEqualNP.Research.ObliviousPairCut.canonical_suffix_bit
#print axioms PEqualNP.Research.ObliviousPairCut.terminal_clearances_ordered
