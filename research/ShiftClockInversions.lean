import GuardedOrbitCut

namespace PEqualNP.ResolutionCover.SliceComparator.ShiftClockInversions

open Function

abbrev ShiftWord (L : ℕ) := LayeredWord (2 * L + 1)

def cell {L : ℕ} (x : ShiftWord L) (k : ℕ) : Bool :=
  if inside : k < 2 * L + 1 then x ⟨k, inside⟩ else false

def shift {L : ℕ} (x : ShiftWord L) : ShiftWord L :=
  fun k => cell x (k.val + 1)

theorem cell_shift {L : ℕ} (x : ShiftWord L) (k : ℕ) :
    cell (shift x) k = cell x (k + 1) := by
  by_cases inside : k < 2 * L + 1
  · simp only [cell, dite_eq_left inside, shift]
  · have outside : ¬ k + 1 < 2 * L + 1 := by omega
    simp [cell, inside, outside]

theorem cell_iterate_shift {L : ℕ} (x : ShiftWord L) (t k : ℕ) :
    cell (((shift (L := L))^[t]) x) k = cell x (k + t) := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', cell_shift, ih]
    congr 1
    omega

def starts {L : ℕ} (x : ShiftWord L) : Bool :=
  decide (∃ k < L, cell x k = true)

noncomputable def graph (L : ℕ) : LayeredCutGraph (2 * L + 1) L :=
  GuardedOrbitCut.graph shift (fun x => !(cell x 0)) starts (fun _ => true) L

theorem graph_safe (L : ℕ) : ¬ (graph L).HasFullPath := by
  rintro ⟨path, witness⟩
  have initial : starts (path 0) = true := witness.starts
  obtain ⟨k, before, hit⟩ := of_decide_eq_true initial
  have suffix : (graph L).ReachesFinish 0 (path 0) :=
    ⟨path, rfl, witness.finishes, fun j _ => witness.edges j⟩
  obtain ⟨_, guard⟩ := (GuardedOrbitCut.suffix_iff_canFinish shift
    (fun x => !(cell x 0)) starts (fun _ => true) 0 (path 0)).mp suffix
  have allowed := guard k (by simpa using before)
  simp [cell_iterate_shift, hit] at allowed

private def preload {L : ℕ} (i : ℕ) (y : ShiftWord L) : ShiftWord L :=
  fun k => if i ≤ k.val then cell y (k.val - i) else false

private theorem preload_before {L : ℕ} (y : ShiftWord L) {i k : ℕ}
    (before : k < i) (inWidth : k < 2 * L + 1) :
    cell (preload i y) k = false := by
  simp [cell, preload, inWidth, Nat.not_le_of_lt before]

private theorem preload_index {L : ℕ} (y : ShiftWord L) (i k : ℕ)
    (inWidth : i + k < 2 * L + 1) : cell (preload i y) (i + k) = cell y k := by
  simp only [cell, dite_eq_left inWidth, preload, Nat.le_add_right, ite_true,
    Nat.add_sub_cancel_left]

private theorem positive_reaches {L : ℕ} (i : Fin (L + 1)) (y : ShiftWord L)
    (supported : ∀ j, L ≤ j → cell y j = false)
    (hit : ∃ k < L - i.val, cell y k = true) : (graph L).Reaches i y := by
  let x := preload i.val y
  have iBound := i.isLt
  obtain ⟨k, before, found⟩ := hit
  refine ⟨fun t => ((shift (L := L))^[t.val]) x, ?_, ?_, ?_⟩
  · change starts x = true
    apply decide_eq_true
    exact ⟨i.val + k, by omega, (preload_index y i.val k (by omega)).trans found⟩
  · funext j
    have evaluated : ((shift^[i.val]) x) j = cell x (j.val + i.val) := by
      simpa only [cell, dite_eq_left j.isLt] using cell_iterate_shift x i.val j.val
    change ((shift^[i.val]) x) j = y j
    rw [evaluated, Nat.add_comm j.val i.val]
    by_cases fits : i.val + j.val < 2 * L + 1
    · exact (preload_index y i.val j.val fits).trans (by simp only [cell, dite_eq_left j.isLt])
    · have jBig : L ≤ j.val := by omega
      have zero : y j = false := by
        simpa only [cell, dite_eq_left j.isLt] using supported j.val jBig
      simp only [cell, zero, dite_eq_right fits]
  · intro j early
    apply (GuardedOrbitCut.edge_iff shift (fun z => !(cell z 0)) starts
      (fun _ => true) j _ _).mpr
    constructor
    · change (!(cell (((shift)^[j.val]) x) 0)) = true
      rw [cell_iterate_shift, Nat.zero_add, preload_before y early (by omega)]
      rfl
    · exact (iterate_succ_apply' shift j.val x).symm

/-- Width \(2L+1\) leaves room for a zero prefix and any state supported in
the lowest \(L\) positions. On that slice every coherent cut is forced. -/
theorem cut_eq_on_low_support {L : ℕ} {c : Fin (L + 1) → ShiftWord L → Bool}
    (cut : LayeredGraphCut (graph L) c) (i : Fin (L + 1)) (y : ShiftWord L)
    (supported : ∀ j, L ≤ j → cell y j = false) :
    c i y = decide (∃ k < L - i.val, cell y k = true) := by
  by_cases hit : ∃ k < L - i.val, cell y k = true
  · rw [decide_eq_true hit]
    exact cut.accepts_reaches (positive_reaches i y supported hit)
  · rw [decide_eq_false hit]
    apply cut.rejects_reachesFinish
    apply (GuardedOrbitCut.suffix_iff_canFinish shift (fun x => !(cell x 0))
      starts (fun _ => true) i y).mpr
    refine ⟨rfl, fun j before => ?_⟩
    change (!(cell ((shift^[j]) y) 0)) = true
    rw [cell_iterate_shift, Nat.zero_add]
    cases value : cell y j with
    | false => rfl
    | true => exact (hit ⟨j, before, value⟩).elim

def horizon (h : ℕ) : ℕ := 2 ^ h - 1

def layer (h j : ℕ) (inside : j ≤ h) : Fin (horizon h + 1) :=
  ⟨2 ^ j - 1, by
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) inside
    unfold horizon
    omega⟩

def remaining (h j : ℕ) : ℕ := horizon h - (2 ^ j - 1)

def chainState (h j : ℕ) : ShiftWord (horizon h) :=
  fun k => decide (remaining h (j + 1) ≤ k.val ∧ k.val < horizon h)

private theorem chain_cell (h j k : ℕ) :
    cell (chainState h j) k =
      decide (remaining h (j + 1) ≤ k ∧ k < horizon h) := by
  by_cases fits : k < 2 * horizon h + 1
  · simp [cell, chainState, fits]
  · have beyond : ¬ k < horizon h := by omega
    simp [cell, fits, beyond]

theorem chainState_mono (h : ℕ) : Monotone (chainState h) := by
  intro a b before k
  apply Bool.le_iff_imp.mpr
  intro value
  obtain ⟨lower, upper⟩ := of_decide_eq_true value
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ before)
  apply decide_eq_true
  refine ⟨?_, upper⟩
  unfold remaining at lower ⊢
  omega

theorem clock_drop_labels (h : ℕ) {c : Fin (horizon h + 1) → ShiftWord (horizon h) → Bool}
    (cut : LayeredGraphCut (graph (horizon h)) c) (j : Fin h) :
    c (layer h j.val j.isLt.le) (chainState h j.val) = true ∧
    c (layer h (j.val + 1) j.isLt) (chainState h j.val) = false := by
  have supports : ∀ k, horizon h ≤ k → cell (chainState h j.val) k = false := by
    intro k bound
    rw [chain_cell]
    simp [Nat.not_lt_of_ge bound]
  have gap : remaining h (j.val + 1) < remaining h j.val := by
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) j.isLt
    have positive : 0 < 2 ^ j.val := Nat.two_pow_pos _
    unfold remaining horizon
    rw [Nat.pow_succ]
    omega
  have leftBound : remaining h (j.val + 1) < horizon h := by
    exact gap.trans_le (Nat.sub_le _ _)
  rw [cut_eq_on_low_support cut _ _ supports, cut_eq_on_low_support cut _ _ supports]
  constructor
  · apply decide_eq_true
    refine ⟨remaining h (j.val + 1), gap, ?_⟩
    rw [chain_cell]
    exact decide_eq_true ⟨le_rfl, leftBound⟩
  · apply decide_eq_false
    rintro ⟨k, before, hit⟩
    rw [chain_cell] at hit
    exact (Nat.not_le_of_lt before) (of_decide_eq_true hit).1

def clockCode (h : ℕ) (i : Fin (horizon h + 1)) : LayeredWord h :=
  fun k => i.val.testBit k.val

def chainInput (h : ℕ) (k : Fin (2 * h)) : (Fin h ⊕ Fin (2 * horizon h + 1)) → Bool :=
  indexedCutInput (clockCode h) (layer h ((k.val + 1) / 2) (by have := k.isLt; omega))
    (chainState h (k.val / 2))

theorem chainInput_mono (h : ℕ) : Monotone (chainInput h) := by
  intro a b before k
  have bound : a.val ≤ b.val := before
  rcases k with i | j
  · change (2 ^ ((a.val + 1) / 2) - 1).testBit i.val ≤
      (2 ^ ((b.val + 1) / 2) - 1).testBit i.val
    simp only [Nat.testBit_two_pow_sub_one]
    apply Bool.le_iff_imp.mpr
    intro low
    have inside := of_decide_eq_true low
    exact decide_eq_true (by omega)
  · exact chainState_mono h (by omega : a.val / 2 ≤ b.val / 2) j

/-- The \(2h\) inputs form an increasing Boolean chain and each even-to-odd
step is a forced label drop for any forward-clock coherent cut. -/
theorem chainInput_h_drops (h : ℕ) {f : ((Fin h ⊕ Fin (2 * horizon h + 1)) → Bool) → Bool}
    (cut : LayeredGraphCut (graph (horizon h)) (fun i x => f (indexedCutInput (clockCode h) i x)))
    (j : Fin h) :
    f (chainInput h ⟨2 * j.val, by have := j.isLt; omega⟩) = true ∧
    f (chainInput h ⟨2 * j.val + 1, by have := j.isLt; omega⟩) = false := by
  have drops := clock_drop_labels h cut j
  have lower : (2 * j.val + 1) / 2 = j.val := by omega
  have upper : (2 * j.val + 1 + 1) / 2 = j.val + 1 := by omega
  have state : (2 * j.val) / 2 = j.val := by omega
  simpa only [chainInput, lower, upper, state] using drops

end PEqualNP.ResolutionCover.SliceComparator.ShiftClockInversions
