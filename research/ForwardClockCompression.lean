import GuardedPeriodicCut

namespace PEqualNP.ResolutionCover.SliceComparator.ForwardClockCompression

open GuardedPeriodicCut

/-- A single positive comparison distinguishes the unsaturated suffix. -/
def late (horizon cap layer : ℕ) : Bool := decide (horizon < layer + cap)

theorem late_mono (horizon cap : ℕ) : Monotone (late horizon cap) := by
  intro i j order
  apply Bool.le_iff_imp.mpr
  intro marked
  apply decide_eq_true
  have earlier : horizon < i + cap := of_decide_eq_true marked
  omega

theorem late_eq_threshold (horizon cap layer : ℕ) :
    late horizon cap layer = decide (horizon + 1 - cap ≤ layer) := by
  apply Bool.eq_iff_iff.mpr
  simp only [late, decide_eq_true_eq]
  omega

/-- When the horizon is distant we use the cap, and otherwise recover the
remaining time from the low bits by modular subtraction. -/
def remaining (horizon cap modulus : ℕ) (near : Bool) (low : ℕ) : ℕ :=
  if near then (horizon + modulus - low) % modulus else cap

theorem remaining_of_late {horizon cap modulus i : ℕ} (valid : i ≤ horizon)
    (positive : 0 < modulus) (fits : cap ≤ modulus) :
    remaining horizon cap modulus (late horizon cap i) (i % modulus) =
      min cap (horizon - i) := by
  have width := Nat.mod_lt i positive
  have div := Nat.mod_add_div i modulus
  by_cases near : horizon < i + cap
  · have short : horizon - i < cap := by omega
    rw [min_eq_right short.le]
    simp only [remaining, late, decide_eq_true near, ite_true]
    have sum : horizon + modulus - i % modulus =
        modulus * (i / modulus + 1) + (horizon - i) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [sum, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (short.trans_le fits)]
  · have capped : cap ≤ horizon - i := by omega
    simp [remaining, late, near, min_eq_left capped]

theorem backwardCut_eq_capped_label {m L : ℕ} (deps : Dependencies m) (root : Fin m)
    (A : LayeredWord m → Bool) {B p : ℕ}
    (positive : 0 < p)
    (period : ∀ t, B ≤ t → supportAfter deps (t + p) root = supportAfter deps t root)
    (i : Fin (L + 1)) (x : LayeredWord m) :
    backwardCut (GuardedOrbitCut.graph (update deps) (fun w => !(w root)) A
      (fun _ => true) L) i x = reverseLabel deps root (min (B + p) (L - i.val)) x := by
  rw [backwardCut_eq_bounded_rows deps root A positive period]
  apply Bool.eq_iff_iff.mpr
  simp only [reverseLabel, decide_eq_true_eq]
  constructor
  · rintro ⟨t, first, second, value⟩
    exact ⟨t, lt_min (first.trans_le (min_le_right _ _)) second, value⟩
  · rintro ⟨t, before, value⟩
    have first := (lt_min_iff.mp before).1
    have second := (lt_min_iff.mp before).2
    exact ⟨t, lt_min (second.trans_le (Nat.sub_le _ _)) first, second, value⟩

/-- The backward cut on the usual forward layer address factors through
one comparison flag and the address modulo a fixed power of two. -/
theorem backwardCut_eq_compressed_clock {m L : ℕ} (deps : Dependencies m) (root : Fin m)
    (A : LayeredWord m → Bool) {B p modulus : ℕ}
    (positive : 0 < p) (nonzero : 0 < modulus) (fits : B + p ≤ modulus)
    (period : ∀ t, B ≤ t → supportAfter deps (t + p) root = supportAfter deps t root)
    (i : Fin (L + 1)) (x : LayeredWord m) :
    backwardCut (GuardedOrbitCut.graph (update deps) (fun w => !(w root)) A
      (fun _ => true) L) i x =
    reverseLabel deps root (remaining L (B + p) modulus (late L (B + p) i.val)
      (i.val % modulus)) x := by
  rw [remaining_of_late (Nat.le_of_lt_succ i.isLt) nonzero fits]
  exact backwardCut_eq_capped_label deps root A positive period i x

end PEqualNP.ResolutionCover.SliceComparator.ForwardClockCompression
