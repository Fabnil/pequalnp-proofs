import Mathlib

namespace PEqualNP.Research.ClippedTranslationProbe

private def clip (lower upper x : ℤ) : ℤ :=
  min upper (max lower x)

theorem translated_step (lower upper value before step : ℤ) :
    clip lower upper (value + step) - (before + step) =
      clip (lower - (before + step)) (upper - (before + step)) (value - before) := by
  unfold clip
  omega

theorem distinct_composite_requires_overlap (a b c d x y : ℤ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hdistinct : clip c d (clip a b x) ≠ clip c d (clip a b y)) :
    max a c < min b d := by
  unfold clip at hdistinct
  omega

theorem composite_clip (a b c d x : ℤ) (overlap : max a c ≤ min b d) :
    clip c d (clip a b x) = clip (max a c) (min b d) x := by
  unfold clip
  omega

theorem upper_forbidden_iff (lower upper value level : ℤ) (h : lower < level) :
    level ≤ min upper (max lower value) ↔ level ≤ upper ∧ level ≤ value := by
  omega

/-- At a probe forced to be either reached by a start or sent to the
forbidden interval, the prefix cover has a cap comparison and a residual. -/
theorem prefix_forbidden_certificate
    (preLower preUpper fullLower suffixUpper start probe level : ℤ)
    (lower : preLower ≤ fullLower) (floor : fullLower < level)
    (safe : min (min preUpper suffixUpper) (max fullLower start) < level)
    (forced : (∃ s ≤ start, min preUpper (max preLower s) = probe) ∨
      level ≤ probe ∧ level ≤ suffixUpper) :
    (level ≤ probe ∧ level ≤ suffixUpper) ↔
      preUpper < probe ∨ (level ≤ probe ∧ start < probe) := by
  constructor
  · rintro ⟨hprobe, hsuffix⟩
    omega
  · intro cert
    rcases forced with reached | bad
    · obtain ⟨s, hs, hreach⟩ := reached
      omega
    · exact bad

end PEqualNP.Research.ClippedTranslationProbe

#print axioms PEqualNP.Research.ClippedTranslationProbe.translated_step
#print axioms PEqualNP.Research.ClippedTranslationProbe.distinct_composite_requires_overlap
#print axioms PEqualNP.Research.ClippedTranslationProbe.composite_clip
#print axioms PEqualNP.Research.ClippedTranslationProbe.upper_forbidden_iff
#print axioms PEqualNP.Research.ClippedTranslationProbe.prefix_forbidden_certificate
