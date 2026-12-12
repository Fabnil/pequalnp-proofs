import Mathlib

namespace RankTwoThresholdCuts

structure Letter where
  threshold : ℕ
  low : ℕ
  high : ℕ
  threshold_pos : 0 < threshold
  outputs_lt : low < high

def Letter.apply (f : Letter) (x : ℕ) : ℕ :=
  if x < f.threshold then f.low else f.high

def Compatible (f g : Letter) : Prop :=
  f.low < g.threshold ∧ g.threshold ≤ f.high

theorem compatible_iff_outputs_distinct (f g : Letter) :
    Compatible f g ↔ g.apply f.low ≠ g.apply f.high := by
  constructor
  · rintro ⟨hl, hh⟩
    simpa [Letter.apply, hl, not_lt.mpr hh] using g.outputs_lt.ne
  · intro he
    have hl : f.low < g.threshold := by
      by_contra hn
      have hh : ¬ f.high < g.threshold :=
        not_lt.mpr ((not_lt.mp hn).trans f.outputs_lt.le)
      exact he (by simp [Letter.apply, hn, hh])
    have hh : g.threshold ≤ f.high := by
      by_contra hn
      have hi : f.high < g.threshold := by omega
      exact he (by simp [Letter.apply, hl, hi])
    exact ⟨hl, hh⟩

def run : List Letter → ℕ → ℕ
  | [], x => x
  | f :: fs, x => run fs (f.apply x)

def lastLetter : Letter → List Letter → Letter
  | f, [] => f
  | _, g :: fs => lastLetter g fs

/-- Every compatible product has the first threshold and the last output
pair. The intermediate letters do not affect either track identity. -/
theorem rank_two_normal_form (f : Letter) (fs : List Letter)
    (h : (f :: fs).IsChain Compatible) (x : ℕ) :
    run (f :: fs) x =
      if x < f.threshold then (lastLetter f fs).low else (lastLetter f fs).high := by
  induction fs generalizing f x with
  | nil => rfl
  | cons g fs ih =>
    obtain ⟨hfg, htail⟩ := List.isChain_cons_cons.mp h
    change run (g :: fs) (f.apply x) =
      if x < f.threshold then (lastLetter g fs).low else (lastLetter g fs).high
    rw [ih g htail]
    rcases hfg with ⟨hlo, hhi⟩
    by_cases hx : x < f.threshold
    · simp [Letter.apply, hx, hlo]
    · simp [Letter.apply, hx, not_lt.mpr hhi]

def IsCut (letters : ℕ → Letter) (length start forbidden : ℕ)
    (C : ℕ → ℕ → Prop) : Prop :=
  C 0 start ∧ ¬ C length forbidden ∧
    ∀ t < length, ∀ x, C t x → C (t + 1) ((letters t).apply x)

/-- The lower track may use any threshold between the preceding low
output and the next kernel boundary. -/
theorem lower_threshold_cut {letters : ℕ → Letter} {n s forbidden : ℕ}
    (m : ℕ → ℕ)
    (hstart : s ≤ m 0) (hend : m n < forbidden)
    (hclass : ∀ t < n, m t < (letters t).threshold)
    (hnext : ∀ t < n, (letters t).low ≤ m (t + 1)) :
    IsCut letters n s forbidden (fun t x => x ≤ m t) := by
  refine ⟨hstart, not_le.mpr hend, ?_⟩
  intro t ht x hx
  simpa [Letter.apply, hx.trans_lt (hclass t ht)] using hnext t ht

/-- The upper track may use any threshold between the next kernel
boundary and the preceding high output. -/
theorem upper_threshold_cut {letters : ℕ → Letter} {n s forbidden : ℕ}
    (m : ℕ → ℕ)
    (hstart : m 0 ≤ s) (hend : forbidden < m n)
    (hclass : ∀ t < n, (letters t).threshold ≤ m t)
    (hnext : ∀ t < n, m (t + 1) ≤ (letters t).high) :
    IsCut letters n s forbidden (fun t x => m t ≤ x) := by
  refine ⟨hstart, not_le.mpr hend, ?_⟩
  intro t ht x hx
  simpa [Letter.apply, not_lt.mpr ((hclass t ht).trans hx)] using hnext t ht

inductive Five where
  | a | b | c | d | e

def fiveLetter : Five → Letter
  | .a => ⟨4, 0, 1, by decide, by decide⟩
  | .b => ⟨4, 1, 2, by decide, by decide⟩
  | .c => ⟨1, 2, 3, by decide, by decide⟩
  | .d => ⟨2, 2, 3, by decide, by decide⟩
  | .e => ⟨3, 3, 4, by decide, by decide⟩

def fivePhase : Five → Fin 3
  | .a | .b => 0
  | .c | .d => 1
  | .e => 2

theorem five_phase_advances (f g : Five) :
    Compatible (fiveLetter f) (fiveLetter g) →
      fivePhase g = fivePhase f + 1 := by
  unfold Compatible
  cases f <;> cases g <;> decide

theorem five_low_value_determines_phase (f g : Five) :
    (fiveLetter f).low = (fiveLetter g).low → fivePhase f = fivePhase g := by
  cases f <;> cases g <;> decide

theorem five_high_value_determines_phase (f g : Five) :
    (fiveLetter f).high = (fiveLetter g).high → fivePhase f = fivePhase g := by
  cases f <;> cases g <;> decide

end RankTwoThresholdCuts
