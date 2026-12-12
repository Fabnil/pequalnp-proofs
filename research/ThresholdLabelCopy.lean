import Mathlib

namespace PEqualNP.Research.ThresholdLabelCopy

def bit (threshold input : ℕ) : ℕ := if threshold ≤ input then 1 else 0

def pack (labels : List ℕ) (input : ℕ) : ℕ :=
  match labels with
  | [] => 0
  | a :: rest => 2 ^ rest.length * bit a input + pack rest input

theorem bit_mono (threshold : ℕ) : Monotone (bit threshold) := by
  intro x y le
  by_cases h : threshold ≤ x
  · simp [bit, h, h.trans le]
  · simp [bit, h]

theorem pack_lt (labels : List ℕ) (input : ℕ) : pack labels input < 2 ^ labels.length := by
  induction labels with
  | nil => simp [pack]
  | cons a rest ih =>
    simp only [pack, List.length_cons, pow_succ]
    by_cases h : a ≤ input <;> simp only [bit, h, ite_true, ite_false, mul_one, mul_zero] <;> omega

theorem pack_mono (labels : List ℕ) : Monotone (pack labels) := by
  intro x y le
  induction labels with
  | nil => exact le_rfl
  | cons a rest ih =>
    simp only [pack]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (bit_mono a le)) ih

/-- A stored threshold separates every input below it from its own code. -/
theorem pack_strict_at_stored {labels : List ℕ} {a x : ℕ} (present : a ∈ labels)
    (below : x < a) : pack labels x < pack labels a := by
  induction labels with
  | nil => simp at present
  | cons head tail ih =>
    rcases List.mem_cons.mp present with equal | inside
    · subst head
      have smaller := pack_lt tail x
      simp only [pack, bit, Nat.not_le_of_lt below, le_refl, ite_false, ite_true,
        mul_zero, mul_one, zero_add]
      omega
    · simp only [pack]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (bit_mono head below.le)) (ih inside)

theorem threshold_at_stored {labels : List ℕ} {a : ℕ} (present : a ∈ labels) (x : ℕ) :
    pack labels a ≤ pack labels x ↔ a ≤ x := by
  constructor
  · intro le
    by_contra! below
    exact not_lt_of_ge le (pack_strict_at_stored present below)
  · intro le
    exact pack_mono labels le

private theorem pack_snoc (labels : List ℕ) (old input : ℕ) :
    pack (labels ++ [old]) input = 2 * pack labels input + bit old input := by
  induction labels with
  | nil => simp [pack]
  | cons a tail ih =>
    simp only [List.cons_append, pack, List.length_append, List.length_singleton, pow_succ, ih]
    ring

/-- The high comparison bit is followed by a fixed right shift. -/
def step (belowHigh threshold x : ℕ) : ℕ :=
  2 ^ belowHigh * bit threshold x + x / 2

theorem step_mono (belowHigh threshold : ℕ) : Monotone (step belowHigh threshold) := by
  intro x y le
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (bit_mono threshold le))
    (Nat.div_le_div_right le)

theorem step_preserves_width (belowHigh threshold x : ℕ) (inside : x < 2 ^ (belowHigh + 1)) :
    step belowHigh threshold x < 2 ^ (belowHigh + 1) := by
  have half : x / 2 < 2 ^ belowHigh := by rw [pow_succ] at inside; omega
  simp only [step, pow_succ]
  by_cases h : threshold ≤ x <;> simp only [bit, h, ite_true, ite_false, mul_one, mul_zero] <;> omega

private theorem emit_when (front : List ℕ) (old a threshold input : ℕ)
    (same : bit threshold (pack (front ++ [old]) input) = bit a input) :
    step front.length threshold (pack (front ++ [old]) input) = pack (a :: front) input := by
  have small : bit old input ≤ 1 := by
    by_cases h : old ≤ input <;> simp [bit, h]
  have shift : pack (front ++ [old]) input / 2 = pack front input := by
    rw [pack_snoc]
    omega
  simp only [step, same, shift, pack]

theorem emit_stored (front : List ℕ) (old a input : ℕ) (present : a ∈ front ++ [old]) :
    step front.length (pack (front ++ [old]) a) (pack (front ++ [old]) input) =
      pack (a :: front) input := by
  apply emit_when
  simp only [bit, threshold_at_stored present]

/-- Ascending copies read a later original slot, before that slot can change. -/
theorem ascending_source (target : ℕ → ℕ) (j : ℕ) (rise : j < target j) :
    (if target j < j ∧ target j < target (target j) then target (target j) else target j) =
      target j := by
  rw [ite_eq_right]
  omega

/-- A descending copy cannot need an original slot overwritten by the
ascending sweep. Monotonicity forces the earlier slot's target down as well. -/
theorem descending_source (target : ℕ → ℕ) (ordered : Monotone target)
    (j : ℕ) (fall : target j < j) :
    (if target j < target (target j) ∨ (j < target j ∧ target (target j) < target j)
     then target (target j) else target j) = target j := by
  have cannotRise : target (target j) ≤ target j := ordered fall.le
  rw [ite_eq_right]
  omega


/-- Each step emits a threshold already present, or one of the constants. -/
inductive LabelSteps (bound : ℕ) : ℕ → List ℕ → List ℕ → Prop
  | nil (labels : List ℕ) : LabelSteps bound 0 labels labels
  | write {k : ℕ} {start front : List ℕ} {old fresh : ℕ} :
      LabelSteps bound k start (front ++ [old]) →
      (fresh = 0 ∨ fresh = bound + 1 ∨ fresh ∈ front ++ [old]) →
      LabelSteps bound (k + 1) start (fresh :: front)

namespace LabelSteps

variable {bound : ℕ}

theorem append {u v z : List ℕ} {j k : ℕ} (first : LabelSteps bound j u v)
    (last : LabelSteps bound k v z) : LabelSteps bound (j + k) u z := by
  induction last with
  | nil => exact first
  | write _ allowed ih => exact .write (ih first) allowed

theorem move_suffix (pre suffix : List ℕ) :
    LabelSteps bound suffix.length (pre ++ suffix) (suffix ++ pre) := by
  induction suffix using List.reverseRecOn generalizing pre with
  | nil => simpa using LabelSteps.nil (bound := bound) pre
  | append_singleton tail head ih =>
    have turn : LabelSteps bound 1 ((pre ++ tail) ++ [head]) (head :: (pre ++ tail)) :=
      .write (.nil _) (Or.inr (Or.inr (by simp)))
    have next := append turn (ih (head :: pre))
    simpa [List.append_assoc, Nat.add_comm] using next

/-- One full rotation overwrites the chosen position and restores all the
other slots. The new label is copied from a surviving threshold or a constant. -/
theorem replace_slot (pre suffix : List ℕ) (old fresh : ℕ)
    (available : fresh = 0 ∨ fresh = bound + 1 ∨ fresh ∈ pre ++ [old] ++ suffix) :
    LabelSteps bound (pre.length + 1 + suffix.length)
      (pre ++ [old] ++ suffix) (pre ++ [fresh] ++ suffix) := by
  have moved : LabelSteps bound suffix.length
      (pre ++ [old] ++ suffix) ((suffix ++ pre) ++ [old]) := by
    simpa only [List.append_assoc] using move_suffix (bound := bound) (pre ++ [old]) suffix
  have available' : fresh = 0 ∨ fresh = bound + 1 ∨ fresh ∈ (suffix ++ pre) ++ [old] := by
    simpa only [List.mem_append, or_assoc, or_comm, or_left_comm] using available
  have write := LabelSteps.write moved available'
  have restored := append write (move_suffix (bound := bound) (fresh :: suffix) pre)
  simpa [List.append_assoc, Nat.add_comm, Nat.add_left_comm] using restored

private theorem preserves_length {u v : List ℕ} {k : ℕ} (path : LabelSteps bound k u v) :
    u.length = v.length := by
  induction path with
  | nil => rfl
  | write _ _ ih => simpa using ih

def rawRun (belowHigh : ℕ) (thresholds : List ℕ) (x : ℕ) : ℕ :=
  thresholds.foldl (fun value threshold => step belowHigh threshold value) x

theorem realized {u v : List ℕ} {k : ℕ} (path : LabelSteps bound k u v) :
    ∃ thresholds : List ℕ, thresholds.length = k ∧
      (∀ θ ∈ thresholds, θ ≤ 2 ^ u.length) ∧
      ∀ x ≤ bound, rawRun (u.length - 1) thresholds (pack u x) = pack v x := by
  induction path with
  | nil => exact ⟨[], rfl, by simp, fun _ _ => rfl⟩
  | @write k initial front old a prior allowed ih =>
    obtain ⟨word, length, within, agrees⟩ := ih
    have lengths : initial.length = front.length + 1 := by
      simpa only [List.length_append, List.length_singleton] using preserves_length prior
    have headIndex : initial.length - 1 = front.length := by
      omega
    have choice : ∃ θ : ℕ, θ ≤ 2 ^ initial.length ∧ ∀ x ≤ bound,
        step front.length θ (pack (front ++ [old]) x) = pack (a :: front) x := by
      rcases allowed with zero | top | stored
      · subst a
        refine ⟨0, Nat.zero_le _, fun x _ => emit_when front old 0 0 x ?_⟩
        simp [bit]
      · subst a
        refine ⟨2 ^ (front.length + 1), by rw [lengths],
          fun x hx => emit_when front old _ _ x ?_⟩
        have legal : pack (front ++ [old]) x < 2 ^ (front.length + 1) := by
          simpa only [List.length_append, List.length_singleton] using pack_lt (front ++ [old]) x
        simp [bit, Nat.not_le_of_lt legal, Nat.not_le_of_lt (Nat.lt_succ_of_le hx)]
      · refine ⟨pack (front ++ [old]) a, ?_, fun x _ => emit_stored front old a x stored⟩
        have sized := pack_lt (front ++ [old]) a
        simpa only [lengths, List.length_append, List.length_singleton] using sized.le
    obtain ⟨θ, permitted, ready⟩ := choice
    refine ⟨word ++ [θ], by simp [length], ?_, ?_⟩
    · intro cutoff member
      rcases List.mem_append.mp member with earlier | last
      · exact within cutoff earlier
      · simpa only [List.mem_singleton.mp last] using permitted
    · intro x hx
      have last : rawRun (initial.length - 1) (word ++ [θ]) (pack initial x) =
          step (initial.length - 1) θ (rawRun (initial.length - 1) word (pack initial x)) := by
        simp [rawRun, List.foldl_append]
      rw [last, agrees x hx, headIndex]
      exact ready x hx

end LabelSteps


namespace LabelSteps

private theorem replace_index {bound : ℕ} (labels : List ℕ) (i fresh : ℕ)
    (inside : i < labels.length) (available : fresh = 0 ∨ fresh = bound + 1 ∨ fresh ∈ labels) :
    LabelSteps bound labels.length labels (labels.set i fresh) := by
  have splitAt : labels = labels.take i ++ labels[i] :: labels.drop (i + 1) := by
    calc
      labels = labels.take i ++ labels.drop i := (List.take_append_drop i labels).symm
      _ = _ := by rw [List.drop_eq_getElem_cons inside]
  have source : labels.take i ++ [labels[i]] ++ labels.drop (i + 1) = labels := by
    simp
  have size : (labels.take i).length + 1 + (labels.drop (i + 1)).length = labels.length := by
    simp only [List.length_take, List.length_drop, Nat.min_eq_left inside.le]
    omega
  have rewriteSlot := replace_slot (bound := bound) (labels.take i) (labels.drop (i + 1))
    labels[i] fresh (by simpa only [source] using available)
  rw [size, source] at rewriteSlot
  rw [List.set_eq_take_append_cons_drop, ite_eq_left inside]
  simpa [List.append_assoc] using rewriteSlot

private theorem edit {d bound : ℕ} (before after : Fin d → ℕ) (j : Fin d)
    (same : ∀ i ≠ j, after i = before i)
    (available : after j = 0 ∨ after j = bound + 1 ∨ ∃ i, before i = after j) :
    LabelSteps bound d (List.ofFn before) (List.ofFn after) := by
  have membership : after j = 0 ∨ after j = bound + 1 ∨ after j ∈ List.ofFn before := by
    simpa only [List.mem_ofFn] using available
  have action := replace_index (List.ofFn before) j.val (after j) (by simp) membership
  have result : (List.ofFn before).set j.val (after j) = List.ofFn after := by
    apply List.ext_getElem
    · simp
    · intro k insideSet insideAfter
      have hfin : k < d := by simpa using insideAfter
      by_cases onSlot : k = j.val
      · subst k
        simp
      · have different : (⟨k, hfin⟩ : Fin d) ≠ j := fun e => onSlot (congrArg Fin.val e)
        rw [List.getElem_set_ne (Ne.symm onSlot), List.getElem_ofFn, List.getElem_ofFn]
        exact (same _ different).symm
  rw [List.length_ofFn, result] at action
  exact action

private def asc (target : ℕ → ℕ) (cut i : ℕ) : ℕ :=
  if i < cut ∧ i < target i then target i else i

private def desc (target : ℕ → ℕ) (cut i : ℕ) : ℕ :=
  if i < target i ∨ (cut < i ∧ target i < i) then target i else i

private theorem ascend_one {d : ℕ} (target : ℕ → ℕ) (j : ℕ) (valid : 0 < j ∧ j ≤ d)
    (bounds : ∀ i ≤ d, target i ≤ d + 1) :
    LabelSteps d d (List.ofFn fun i : Fin d => asc target j (i.val + 1))
      (List.ofFn fun i : Fin d => asc target (j + 1) (i.val + 1)) := by
  let slot : Fin d := ⟨j - 1, by omega⟩
  have atSlot : slot.val + 1 = j := by dsimp [slot]; omega
  apply edit _ _ slot
  · intro i other
    have different : i.val + 1 ≠ j := by
      intro eq
      exact other (Fin.ext (by omega))
    have sameCut : (i.val + 1 < j + 1) ↔ (i.val + 1 < j) := by omega
    simp only [asc, sameCut]
  · simp only [atSlot]
    by_cases rise : j < target j
    · rw [asc, ite_eq_left ⟨Nat.lt_succ_self j, rise⟩]
      by_cases constant : target j = d + 1
      · exact Or.inr (Or.inl constant)
      · have h := bounds j valid.2
        let home : Fin d := ⟨target j - 1, by omega⟩
        have atHome : home.val + 1 = target j := by dsimp [home]; omega
        refine Or.inr (Or.inr ⟨home, ?_⟩)
        rw [atHome]
        exact ascending_source target j rise
    · refine Or.inr (Or.inr ⟨slot, ?_⟩)
      simp [atSlot, asc, rise]

private theorem descend_one {d : ℕ} (target : ℕ → ℕ) (ordered : Monotone target)
    (j : ℕ) (valid : 0 < j ∧ j ≤ d) :
    LabelSteps d d (List.ofFn fun i : Fin d => desc target j (i.val + 1))
      (List.ofFn fun i : Fin d => desc target (j - 1) (i.val + 1)) := by
  let slot : Fin d := ⟨j - 1, by omega⟩
  have atSlot : slot.val + 1 = j := by dsimp [slot]; omega
  apply edit _ _ slot
  · intro i other
    have different : i.val + 1 ≠ j := by
      intro eq
      exact other (Fin.ext (by omega))
    have sameCut : (j - 1 < i.val + 1) ↔ (j < i.val + 1) := by omega
    simp only [desc, sameCut]
  · simp only [atSlot]
    by_cases fall : target j < j
    · rw [desc, ite_eq_left (Or.inr ⟨by omega, fall⟩)]
      by_cases constant : target j = 0
      · exact Or.inl constant
      · let home : Fin d := ⟨target j - 1, by omega⟩
        have atHome : home.val + 1 = target j := by dsimp [home]; omega
        refine Or.inr (Or.inr ⟨home, ?_⟩)
        rw [atHome]
        exact descending_source target ordered j fall
    · refine Or.inr (Or.inr ⟨slot, ?_⟩)
      simp [atSlot, desc, fall]

/-- The two sweeps need two rotations per slot, with no scratch slots. -/
theorem compile_labels (d : ℕ) (target : ℕ → ℕ) (ordered : Monotone target)
    (bounds : ∀ i ≤ d, target i ≤ d + 1) :
    LabelSteps d (d * d + d * d) (List.ofFn fun i : Fin d => i.val + 1)
      (List.ofFn fun i : Fin d => target (i.val + 1)) := by
  have up (k : ℕ) (hk : k ≤ d) : LabelSteps d (k * d)
      (List.ofFn fun i : Fin d => i.val + 1)
      (List.ofFn fun i : Fin d => asc target (k + 1) (i.val + 1)) := by
    induction k with
    | zero =>
      have same : (fun i : Fin d => asc target (0 + 1) (i.val + 1)) =
          fun i => i.val + 1 := by
        funext i
        simp [asc]
      rw [same, Nat.zero_mul]
      exact .nil _
    | succ k ih =>
      simpa only [Nat.succ_mul] using append (ih (by omega))
        (ascend_one target (k + 1) ⟨by omega, hk⟩ bounds)
  have down (k : ℕ) (hk : k ≤ d) : LabelSteps d (k * d)
      (List.ofFn fun i : Fin d => desc target d (i.val + 1))
      (List.ofFn fun i : Fin d => desc target (d - k) (i.val + 1)) := by
    induction k with
    | zero => simpa only [Nat.sub_zero, Nat.zero_mul] using
        LabelSteps.nil (bound := d) (List.ofFn fun i : Fin d => desc target d (i.val + 1))
    | succ k ih =>
      have cut : d - (k + 1) = d - k - 1 := by omega
      rw [Nat.succ_mul, cut]
      exact append (ih (by omega)) (descend_one target ordered (d - k) ⟨by omega, by omega⟩)
  have join : (fun i : Fin d => asc target (d + 1) (i.val + 1)) =
      fun i => desc target d (i.val + 1) := by
    funext i
    have earlier : i.val + 1 < d + 1 := by have := i.isLt; omega
    have notLater : ¬ d < i.val + 1 := by omega
    simp [asc, desc, earlier, notLater]
  have finish : (fun i : Fin d => desc target (d - d) (i.val + 1)) =
      fun i => target (i.val + 1) := by
    funext i
    by_cases equal : target (i.val + 1) = i.val + 1
    · simp [desc, equal]
    · have differs : i.val + 1 < target (i.val + 1) ∨
          (d - d < i.val + 1 ∧ target (i.val + 1) < i.val + 1) := by omega
      exact ite_eq_left differs
  have first := up d le_rfl
  rw [join] at first
  have last := down d le_rfl
  rw [finish] at last
  exact append first last

end LabelSteps

/-- Standard thermometer embedding, with the nonconstant tests in order. -/
def encode (d x : ℕ) : ℕ := pack (List.ofFn fun i : Fin d => i.val + 1) x

theorem encode_range (d x : ℕ) : encode d x < 2 ^ d := by
  simpa only [encode, List.length_ofFn] using pack_lt (List.ofFn fun i : Fin d => i.val + 1) x

theorem encode_strict (d : ℕ) : StrictMono (fun x : Fin (d + 1) => encode d x.val) := by
  intro x y smaller
  have positive : 0 < y.val := Nat.zero_lt_of_lt smaller
  let i : Fin d := ⟨y.val - 1, by have h := y.isLt; omega⟩
  have stored : y.val ∈ List.ofFn (fun j : Fin d => j.val + 1) := by
    exact List.mem_ofFn.mpr ⟨i, by dsimp [i]; omega⟩
  exact pack_strict_at_stored stored smaller

private def cut {d : ℕ} (f : Fin (d + 1) → Fin (d + 1)) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun x => (f x).val < i).card

private theorem cut_mono {d : ℕ} (f : Fin (d + 1) → Fin (d + 1)) : Monotone (cut f) := by
  intro i j comparison
  apply Finset.card_le_card
  intro x member
  have before := (Finset.mem_filter.mp member).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, before.trans_le comparison⟩

private theorem cut_le_iff {d : ℕ} {f : Fin (d + 1) → Fin (d + 1)}
    (monotone : Monotone f) (i : ℕ) (x : Fin (d + 1)) : cut f i ≤ x.val ↔ i ≤ (f x).val := by
  constructor
  · intro count
    by_contra! below
    have included : Finset.Iic x ⊆ Finset.univ.filter (fun y => (f y).val < i) := by
      intro y member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (monotone (Finset.mem_Iic.mp member)) below⟩
    have tooMany := Finset.card_le_card included
    simp only [Fin.card_Iic] at tooMany
    exact Nat.not_succ_le_self x.val (tooMany.trans count)
  · intro above
    have included : Finset.univ.filter (fun y => (f y).val < i) ⊆ Finset.Iio x := by
      intro y member
      apply Finset.mem_Iio.mpr
      by_contra! later
      exact (not_lt_of_ge (above.trans (monotone later))) (Finset.mem_filter.mp member).2
    simpa only [cut, Fin.card_Iio] using Finset.card_le_card included

private theorem pack_equal {d : ℕ} {a b : Fin d → ℕ} {x y : ℕ}
    (equal : ∀ i, bit (a i) x = bit (b i) y) :
    pack (List.ofFn a) x = pack (List.ofFn b) y := by
  induction d with
  | zero => simp [pack]
  | succ d ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [pack, List.length_ofFn, equal, ih (fun i => equal i.succ)]

/-- Every ordered transition on `d + 1` states uses `d` physical bits and
exactly `2 * d ^ 2` threshold shifts, with one word for all source states. -/
theorem compile_ordered (d : ℕ) (f : Fin (d + 1) → Fin (d + 1)) (ordered : Monotone f) :
    ∃ thresholds : List ℕ, thresholds.length = d * d + d * d ∧
      (∀ θ ∈ thresholds, θ ≤ 2 ^ d) ∧
      ∀ x, LabelSteps.rawRun (d - 1) thresholds (encode d x.val) = encode d (f x).val := by
  have bounds (i : ℕ) : cut f i ≤ d + 1 := by
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  obtain ⟨word, length, allowed, run⟩ := LabelSteps.realized
    (LabelSteps.compile_labels d (cut f) (cut_mono f) (fun i _ => bounds i))
  simp only [List.length_ofFn] at allowed run
  refine ⟨word, length, allowed, fun x => ?_⟩
  unfold encode
  rw [run x.val (Nat.le_of_lt_succ x.isLt)]
  apply pack_equal
  intro i
  simp only [bit, cut_le_iff ordered]

end PEqualNP.Research.ThresholdLabelCopy

#print axioms PEqualNP.Research.ThresholdLabelCopy.step_preserves_width
#print axioms PEqualNP.Research.ThresholdLabelCopy.emit_stored
#print axioms PEqualNP.Research.ThresholdLabelCopy.ascending_source
#print axioms PEqualNP.Research.ThresholdLabelCopy.descending_source
#print axioms PEqualNP.Research.ThresholdLabelCopy.LabelSteps.replace_slot
#print axioms PEqualNP.Research.ThresholdLabelCopy.LabelSteps.realized
#print axioms PEqualNP.Research.ThresholdLabelCopy.LabelSteps.compile_labels
#print axioms PEqualNP.Research.ThresholdLabelCopy.encode_range
#print axioms PEqualNP.Research.ThresholdLabelCopy.encode_strict
#print axioms PEqualNP.Research.ThresholdLabelCopy.compile_ordered
