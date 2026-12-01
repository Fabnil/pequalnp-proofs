import TriangularWitnessTail

namespace PEqualNP.ResolutionCover.SliceComparator.FiniteTransformationWitness

open CutWitnessSearch (Word value)
open TriangularWitnessTail (Rules Checks FirstRise value_lt_iff_firstRise tail_iff_local_checks)

variable {σ : Type}

/-- Each state in a row copies one state of the preceding row. -/
def row (step : ℕ → σ → σ) (base : σ → Bool) : ℕ → σ → Bool
  | 0 => base
  | n + 1 => row step base n ∘ step n

def Valid (step : ℕ → σ → σ) (base : σ → Bool) (n : ℕ)
    (w : Fin (n + 1) → σ → Bool) : Prop :=
  w 0 = base ∧ ∀ i : Fin n, w i.succ = w i.castSucc ∘ step i.val

theorem valid_iff_eq_row (step : ℕ → σ → σ) (base : σ → Bool) (n : ℕ)
    (w : Fin (n + 1) → σ → Bool) :
    Valid step base n w ↔ w = fun i => row step base i.val := by
  constructor
  · rintro ⟨initial, copies⟩
    have follows (t : ℕ) : ∀ i : Fin (n + 1), i.val = t → w i = row step base i.val := by
      induction t with
      | zero =>
        intro i atZero
        have same : i = 0 := Fin.ext atZero
        simpa [same, row] using initial
      | succ t previous =>
        intro i atTime
        let j : Fin n := ⟨t, by have bound := i.isLt; omega⟩
        have same : i = j.succ := Fin.ext atTime
        rw [same, copies j, previous j.castSucc rfl]
        rfl
    funext i
    exact follows i.val i rfl
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

theorem existsUnique_valid (step : ℕ → σ → σ) (base : σ → Bool) (n : ℕ) :
    ∃! w, Valid step base n w :=
  ⟨_, (valid_iff_eq_row step base n _).mpr rfl,
    fun w valid => (valid_iff_eq_row step base n w).mp valid⟩

/-- Follow the copy maps from the end of an interval back to its beginning. -/
def interval (step : ℕ → σ → σ) (start : ℕ) : ℕ → σ → σ
  | 0 => id
  | len + 1 => interval step start len ∘ step (start + len)

theorem row_interval (step : ℕ → σ → σ) (base : σ → Bool) (start len : ℕ) :
    row step base (start + len) = row step base start ∘ interval step start len := by
  induction len with
  | zero => rfl
  | succ len previous =>
    rw [Nat.add_succ]
    change row step base (start + len) ∘ step (start + len) =
      row step base start ∘ (interval step start len ∘ step (start + len))
    rw [previous]
    rfl

/-- An inverse copy interval also allows a later row to supply the prediction. -/
theorem row_of_right_checkpoint (step : ℕ → σ → σ) (base : σ → Bool) (start len : ℕ)
    (back : σ → σ) (undo : ∀ q, interval step start len (back q) = q) :
    row step base start = row step base (start + len) ∘ back := by
  funext q
  rw [row_interval]
  change row step base start q = row step base start (interval step start len (back q))
  rw [undo q]

/-- A reset to a common fixed state makes every later row constant. -/
theorem row_after_reset (step : ℕ → σ → σ) (base : σ → Bool) (sentinel : σ)
    (fixed : ∀ t, step t sentinel = sentinel) (resetAt : ℕ)
    (resets : ∀ q, step resetAt q = sentinel) (later : ℕ) :
    row step base (resetAt + 1 + later) = fun _ => base sentinel := by
  have sentinelColor (t : ℕ) : row step base t sentinel = base sentinel := by
    induction t with
    | zero => rfl
    | succ t previous =>
      change row step base t (step t sentinel) = base sentinel
      rw [fixed t, previous]
  rw [row_interval]
  funext q
  change row step base resetAt (step resetAt (interval step (resetAt + 1) later q)) = base sentinel
  rw [resets, sentinelColor]

/-- For each scan position, the anchor is time zero or a row whose entries
are all represented at earlier scan positions. -/
structure CheckpointPlan (σ : Type) (p : ℕ) where
  time : Fin p → ℕ
  state : Fin p → σ
  anchor : Fin p → ℕ
  le_time : ∀ i, anchor i ≤ time i
  prior : (i : Fin p) → anchor i ≠ 0 → σ → Fin i.val
  prior_time : ∀ i h q, time ((prior i h q).castLT ((prior i h q).isLt.trans i.isLt)) = anchor i
  prior_state : ∀ i h q, state ((prior i h q).castLT ((prior i h q).isLt.trans i.isLt)) = q

def scanWord {p : ℕ} (plan : CheckpointPlan σ p) (step : ℕ → σ → σ)
    (base : σ → Bool) : Word p :=
  fun i => row step base (plan.time i) (plan.state i)

def checkpointRule {p : ℕ} (plan : CheckpointPlan σ p) (step : ℕ → σ → σ)
    (base : σ → Bool) : Rules p := fun i priorBits =>
  let q := interval step (plan.anchor i) (plan.time i - plan.anchor i) (plan.state i)
  if h : plan.anchor i = 0 then base q else priorBits (plan.prior i h q)

theorem scanWord_checks {p : ℕ} (plan : CheckpointPlan σ p) (step : ℕ → σ → σ)
    (base : σ → Bool) (i : Fin p) :
    Checks (checkpointRule plan step base) (scanWord plan step base) i := by
  let q := interval step (plan.anchor i) (plan.time i - plan.anchor i) (plan.state i)
  have correct : scanWord plan step base i = row step base (plan.anchor i) q := by
    have bound := plan.le_time i
    have along := row_interval step base (plan.anchor i) (plan.time i - plan.anchor i)
    have sum : plan.anchor i + (plan.time i - plan.anchor i) = plan.time i := by omega
    rw [sum] at along
    exact congrFun along (plan.state i)
  change scanWord plan step base i = if h : plan.anchor i = 0 then base q else
    scanWord plan step base ((plan.prior i h q).castLT ((plan.prior i h q).isLt.trans i.isLt))
  rw [correct]
  split
  · rename_i zero
    rw [zero]
    rfl
  · rename_i nonzero
    rw [scanWord, plan.prior_time i nonzero q, plan.prior_state i nonzero q]

/-- The first failed short-interval check decides the exact suffix comparator. -/
theorem tail_iff_checkpoint_checks {p : ℕ} (plan : CheckpointPlan σ p)
    (step : ℕ → σ → σ) (base : σ → Bool) (trial : Word p) :
    value trial ≤ value (scanWord plan step base) ↔
      (∀ j, Checks (checkpointRule plan step base) trial j) ∨
      ∃ j : Fin p, (∀ i : Fin p, i < j → Checks (checkpointRule plan step base) trial i) ∧
        trial j = false ∧ ¬ Checks (checkpointRule plan step base) trial j :=
  tail_iff_local_checks _ _ _ (scanWord_checks plan step base)

/-- A threshold with the correct earlier prefix, a one at the read position,
and a zero suffix reads that position of the unique solution. -/
theorem threshold_reads_bit {p : ℕ} (solution threshold : Word p) (j : Fin p)
    (agreesBefore : ∀ i : Fin p, i < j → threshold i = solution i) (atBit : threshold j = true)
    (suffix : ∀ i : Fin p, j < i → threshold i = false) :
    value threshold ≤ value solution ↔ solution j = true := by
  constructor
  · intro ordered
    cases atSol : solution j
    · have rises : FirstRise solution threshold :=
        ⟨j, fun i early => (agreesBefore i early).symm, atSol, atBit⟩
      exact (not_lt_of_ge ordered ((value_lt_iff_firstRise _ _).mpr rises)).elim
    · rfl
  · intro atSol
    apply le_of_not_gt
    intro less
    obtain ⟨i, _, low, high⟩ := (value_lt_iff_firstRise _ _).mp less
    rcases lt_trichotomy i j with early | rfl | late
    · rw [agreesBefore i early, low] at high
      cases high
    · rw [atSol] at low
      cases low
    · rw [suffix i late] at high
      cases high

end PEqualNP.ResolutionCover.SliceComparator.FiniteTransformationWitness
