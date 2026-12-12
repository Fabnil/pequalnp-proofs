import Mathlib

namespace PEqualNP.Research.CountForcedProbe

/-- The raw state with even compact work and scratch zero. -/
def code (base index : ℕ) : ℕ := 2 * (base + 2 * index)

/-- The raw endpoint after the complementary pass. Its last scratch bit is one. -/
def endpoint (base total count index : ℕ) : ℕ :=
  2 * (base + 2 * index + (2 * (total - count) - 1)) + 1

theorem complementary_endpoint {base total count start : ℕ} (hc : count < total) :
    endpoint base total count (start + count) = endpoint base total 0 start := by
  unfold endpoint
  omega

theorem threshold_has_start {count cutoff total : ℕ} (hc : count ≤ total) (hk : cutoff ≤ total) :
    (∃ start ≤ total - cutoff, start + count = total) ↔ cutoff ≤ count := by
  constructor
  · rintro ⟨start, hs, ht⟩
    omega
  · intro h
    exact ⟨total - count, by omega, by omega⟩

theorem threshold_probe_endpoint {base total count cutoff : ℕ} (hc : count < total)
    (hk : cutoff ≤ total) :
    endpoint base total 0 (total - cutoff) < endpoint base total count total ↔ count < cutoff := by
  unfold endpoint
  omega

theorem threshold_probe_in_range {m total count cutoff : ℕ} (hm : 4 * total ≤ m) (hc : count < total)
    (hk : cutoff ≤ total) :
    2 * (total - cutoff + count) < m ∧
    2 * (total - cutoff + count) + (2 * (total - count) - 1) < m ∧
    2 * total + (2 * (total - count) - 1) < m := by
  omega

theorem initial_segment_safe {T : ℕ → ℕ} (ordered : Monotone T) {start top finish : ℕ}
    (hs : start ≤ top) (hf : T top ≤ finish) : T start ≤ finish :=
  (ordered hs).trans hf

/-- The two obligations used here follow from any coherent cut. -/
theorem threshold_forced_label {base total count cutoff : ℕ} (hc : count < total)
    (hk : cutoff ≤ total) (label : ℕ → Prop)
    (reached : ∀ start ≤ total - cutoff, label (code base (start + count)))
    (safe : label (code base total) →
      endpoint base total count total ≤ endpoint base total 0 (total - cutoff)) :
    label (code base total) ↔ cutoff ≤ count := by
  constructor
  · intro h
    have blocked := threshold_probe_endpoint (base := base) hc hk
    apply Nat.le_of_not_gt
    exact fun hl => (Nat.not_lt_of_ge (safe h)) (blocked.mpr hl)
  · intro h
    obtain ⟨start, hs, ht⟩ := (threshold_has_start (Nat.le_of_lt hc) hk).mpr h
    simpa only [ht] using reached start hs

theorem equality_probe_endpoint {base total count cutoff : ℕ} (hc : count < total) :
    endpoint base total count cutoff = endpoint base total 0 0 ↔ cutoff = count := by
  unfold endpoint
  omega

theorem equality_probe_in_range {m total count cutoff : ℕ} (hm : 4 * total ≤ m) (hc : count < total)
    (hk : cutoff ≤ total) :
    2 * count < m ∧
    2 * count + (2 * (total - count) - 1) < m ∧
    2 * cutoff + (2 * (total - count) - 1) < m := by
  omega

theorem equality_forced_label {base total count cutoff : ℕ} (hc : count < total) (label : ℕ → Prop)
    (reached : label (code base count))
    (safe : label (code base cutoff) → endpoint base total count cutoff = endpoint base total 0 0) :
    label (code base cutoff) ↔ cutoff = count := by
  constructor
  · intro h
    exact (equality_probe_endpoint hc).mp (safe h)
  · rintro rfl
    exact reached

end PEqualNP.Research.CountForcedProbe

#print axioms PEqualNP.Research.CountForcedProbe.complementary_endpoint
#print axioms PEqualNP.Research.CountForcedProbe.threshold_has_start
#print axioms PEqualNP.Research.CountForcedProbe.threshold_probe_in_range
#print axioms PEqualNP.Research.CountForcedProbe.threshold_forced_label
#print axioms PEqualNP.Research.CountForcedProbe.equality_probe_in_range
#print axioms PEqualNP.Research.CountForcedProbe.equality_forced_label
