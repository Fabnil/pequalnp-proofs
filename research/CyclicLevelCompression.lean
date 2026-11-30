import ParityReachInterval
import Mathlib.Algebra.Group.Fin.Basic

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

/-- The retained block starts at `start` in the cyclic order of the levels. -/
def keepsCyclicLevel (levels len start w : ℕ) : Prop :=
  (start ≤ w ∧ w < start+len) ∨ w < start+len-levels

instance (levels len start w : ℕ) : Decidable (keepsCyclicLevel levels len start w) := by
  unfold keepsCyclicLevel
  infer_instance

def overwriteCyclicLevel (levels len start : ℕ) (fill value : Bool) (w : ℕ) : Bool :=
  if keepsCyclicLevel levels len start w then value else fill

/-- Compress every overwritten interval of the linear order to one level. -/
def compressedCyclicLevel (levels len start w : ℕ) : ℕ :=
  if start+len ≤ levels then
    if w < start then 0 else if w < start+len then w-start+1 else len+1
  else
    let first := start+len-levels
    if w < first then w else if w < start then first else first+1+(w-start)

def cyclicLevelHeight (levels len start : ℕ) (fill : Bool) (w : ℕ) : ℕ :=
  compressedCyclicLevel levels len start w +
    if start+len ≤ levels then fill.toNat else 1

theorem cyclicLevelHeight_mono (levels len start : ℕ) (fill : Bool) :
    Monotone (cyclicLevelHeight levels len start fill) := by
  intro a b order
  simp only [cyclicLevelHeight, compressedCyclicLevel]
  split_ifs <;> omega

theorem cyclicLevelHeight_fiber_of_kept {levels len start u v : ℕ} {fill : Bool}
    (inV : v < levels)
    (kept : keepsCyclicLevel levels len start u)
    (same : cyclicLevelHeight levels len start fill u = cyclicLevelHeight levels len start fill v) :
    u = v := by
  unfold keepsCyclicLevel at kept
  simp only [cyclicLevelHeight, compressedCyclicLevel] at same
  split_ifs at same <;> omega

def cyclicLevelScore (levels len start : ℕ) (fill value : Bool) (w : ℕ) : ℕ :=
  let h := cyclicLevelHeight levels len start fill w
  if h % 2 = (overwriteCyclicLevel levels len start fill value w).toNat then h else h-1

private theorem cyclicLevelHeight_zero {levels len start w : ℕ} {fill value : Bool}
    (height : cyclicLevelHeight levels len start fill w = 0) :
    overwriteCyclicLevel levels len start fill value w = false := by
  by_cases fitting : start+len ≤ levels
  · cases fill
    · have before : w < start := by
        simp only [cyclicLevelHeight, compressedCyclicLevel, ite_eq_left fitting, Bool.toNat_false] at height
        split_ifs at height
        omega
      have erased : ¬ keepsCyclicLevel levels len start w := by
        unfold keepsCyclicLevel
        omega
      simp [overwriteCyclicLevel, erased]
    · simp [cyclicLevelHeight, fitting] at height
  · simp [cyclicLevelHeight, fitting] at height

theorem cyclicLevelScore_parity (levels len start : ℕ) (fill value : Bool) (w : ℕ) :
    cyclicLevelScore levels len start fill value w % 2 =
      (overwriteCyclicLevel levels len start fill value w).toNat := by
  let h := cyclicLevelHeight levels len start fill w
  let b := overwriteCyclicLevel levels len start fill value w
  have zero : h = 0 → b = false := fun equal => cyclicLevelHeight_zero equal
  change (if h % 2 = b.toNat then h else h-1) % 2 = b.toNat
  by_cases matched : h % 2 = b.toNat
  · simp [matched]
  · have positive : 0 < h := by
      by_contra! none
      have empty : h = 0 := by omega
      exact matched (by simp [empty, zero empty])
    rw [ite_eq_right matched]
    cases bit : b <;> simp only [bit, Bool.toNat_false, Bool.toNat_true] at matched ⊢ <;> omega

private theorem cyclicLevelScore_bounds (levels len start : ℕ) (fill value : Bool) (w : ℕ) :
    cyclicLevelHeight levels len start fill w - 1 ≤ cyclicLevelScore levels len start fill value w ∧
      cyclicLevelScore levels len start fill value w ≤ cyclicLevelHeight levels len start fill w := by
  simp only [cyclicLevelScore]
  split_ifs <;> omega

theorem cyclicLevelScore_le_of_le {levels len start u v : ℕ} {fill x y : Bool}
    (inU : u < levels) (inV : v < levels) (order : u ≤ v)
    (sameValue : u = v → x = y) :
    cyclicLevelScore levels len start fill x u ≤ cyclicLevelScore levels len start fill y v := by
  have orderH := cyclicLevelHeight_mono levels len start fill order
  by_cases sameH : cyclicLevelHeight levels len start fill u = cyclicLevelHeight levels len start fill v
  · have sameOutput : overwriteCyclicLevel levels len start fill x u =
        overwriteCyclicLevel levels len start fill y v := by
      by_cases keptU : keepsCyclicLevel levels len start u
      · have equal := cyclicLevelHeight_fiber_of_kept inV keptU sameH
        rw [equal, sameValue equal]
      · by_cases keptV : keepsCyclicLevel levels len start v
        · have equal := cyclicLevelHeight_fiber_of_kept inU keptV sameH.symm
          rw [equal, sameValue equal.symm]
        · simp [overwriteCyclicLevel, keptU, keptV]
    simp only [cyclicLevelScore, sameH, sameOutput, le_refl]
  · have boundX := (cyclicLevelScore_bounds levels len start fill x u).2
    have boundY := (cyclicLevelScore_bounds levels len start fill y v).1
    omega

theorem cyclicLevelScore_lt {levels K start w : ℕ} (fill value : Bool)
    (startLt : start < levels) (weightLt : w < levels) :
    cyclicLevelScore levels (2*K) start fill value w < 2*(K+1) := by
  have bound := (cyclicLevelScore_bounds levels (2*K) start fill value w).2
  by_cases fitting : start+2*K ≤ levels
  · by_cases after : start+2*K ≤ w
    · have height : cyclicLevelHeight levels (2*K) start fill w = 2*K+1+fill.toNat := by
        simp [cyclicLevelHeight, compressedCyclicLevel, fitting, not_lt_of_ge after,
          show ¬ w < start by omega]
      have erased : overwriteCyclicLevel levels (2*K) start fill value w = fill := by
        have outside : ¬ keepsCyclicLevel levels (2*K) start w := by
          unfold keepsCyclicLevel
          omega
        simp [overwriteCyclicLevel, outside]
      cases fill
      · simp [height] at bound
        omega
      · simp only [cyclicLevelScore, height, erased, Bool.toNat_true]
        split <;> omega
    · simp only [cyclicLevelHeight, compressedCyclicLevel, ite_eq_left fitting] at bound
      have below := Nat.lt_of_not_ge after
      split_ifs at bound <;> cases fill <;> simp at bound <;> omega
  · simp only [cyclicLevelHeight, compressedCyclicLevel, ite_eq_right fitting] at bound
    split_ifs at bound <;> omega

private theorem keepsCyclicLevel_iff_sub {N len : ℕ} (start w : Fin (N+1)) :
    keepsCyclicLevel (N+1) len start.val w.val ↔ (w-start).val < len := by
  have starts := start.isLt
  have within := w.isLt
  rw [Fin.sub_def]
  unfold keepsCyclicLevel
  change (start.val ≤ w.val ∧ w.val < start.val+len) ∨
      w.val < start.val+len-(N+1) ↔ ((N+1)-start.val+w.val)%(N+1) < len
  by_cases before : w.val < start.val
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show (N+1)-start.val+w.val = (w.val-start.val)+(N+1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem cyclicRetained_card {N len : ℕ} (lengthLe : len ≤ N+1) (w : Fin (N+1)) :
    (Finset.univ.filter (fun start : Fin (N+1) =>
      keepsCyclicLevel (N+1) len start.val w.val)).card = len := by
  let e : Fin (N+1) ≃ Fin (N+1) := ⟨fun start => w-start, fun start => w-start,
    fun start => sub_sub_cancel w start, fun start => sub_sub_cancel w start⟩
  let starts := Finset.univ.filter (fun start : Fin (N+1) =>
    keepsCyclicLevel (N+1) len start.val w.val)
  have mapped : starts.map e.toEmbedding =
      Finset.univ.filter (fun index : Fin (N+1) => index.val < len) := by
    ext index
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, starts]
    constructor
    · rintro ⟨start, kept, rfl⟩
      exact (keepsCyclicLevel_iff_sub start w).mp kept
    · intro retained
      let start := e.symm index
      have equal : w-start = index := e.apply_symm_apply index
      exact ⟨start, (keepsCyclicLevel_iff_sub start w).mpr (equal.symm ▸ retained),
        e.apply_symm_apply index⟩
  have count := congrArg Finset.card mapped
  rwa [Finset.card_map, Fin.card_filter_val_lt, min_eq_right lengthLe] at count

/-- Uniform starting level and fill bit give exactly this many wrong seeds
out of `2*(N+1)`, independent of the input and target value. -/
theorem cyclicOverwrite_error_card {N len : ℕ} (lengthLe : len ≤ N+1)
    (w : Fin (N+1)) (value : Bool) :
    (Finset.univ.filter (fun s : Fin (N+1) × Bool =>
      overwriteCyclicLevel (N+1) len s.1.val s.2 value w.val ≠ value)).card = (N+1)-len := by
  let removed := Finset.univ.filter (fun start : Fin (N+1) =>
    ¬ keepsCyclicLevel (N+1) len start.val w.val)
  have joint : Finset.univ.filter (fun s : Fin (N+1) × Bool =>
      overwriteCyclicLevel (N+1) len s.1.val s.2 value w.val ≠ value) =
      removed ×ˢ ({!value} : Finset Bool) := by
    ext s
    rcases s with ⟨start, fill⟩
    by_cases kept : keepsCyclicLevel (N+1) len start.val w.val <;>
      cases fill <;> cases value <;>
      simp [overwriteCyclicLevel, removed, kept]
  rw [joint, Finset.card_product, Finset.card_singleton, Nat.mul_one]
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (N+1)))) (fun start => keepsCyclicLevel (N+1) len start.val w.val)
  rw [cyclicRetained_card lengthLe w, Finset.card_univ, Fintype.card_fin] at partition
  change len+removed.card = N+1 at partition
  omega

end PEqualNP.ResolutionCover.SliceComparator
