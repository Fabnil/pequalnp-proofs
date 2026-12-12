import Mathlib

namespace PEqualNP.Research.ThresholdShiftCompiler

def letter (d threshold x : ℕ) : ℕ :=
  x / 2 + if threshold ≤ x then 2 ^ (d - 1) else 0

theorem letter_mono (d threshold : ℕ) : Monotone (letter d threshold) := by
  intro x y h
  apply Nat.add_le_add (Nat.div_le_div_right h)
  by_cases ht : threshold ≤ x
  · simp [ht, ht.trans h]
  · simp [ht]

theorem letter_range {d threshold x : ℕ} (hd : 0 < d) (hx : x < 2 ^ d) :
    letter d threshold x < 2 ^ d := by
  have high : 2 ^ d = 2 ^ (d - 1) * 2 := by
    conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ]
  have h : x / 2 < 2 ^ (d - 1) :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (high ▸ hx)
  rw [letter, high]
  split <;> omega

def bitsValue : List Bool → ℕ
  | [] => 0
  | b :: tail => b.toNat + 2 * bitsValue tail

private theorem bitsValue_append (a b : List Bool) :
    bitsValue (a ++ b) = bitsValue a + 2 ^ a.length * bitsValue b := by
  induction a with
  | nil => simp [bitsValue]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, bitsValue, ih, pow_succ]
    ring

private theorem bitsValue_range (a : List Bool) : bitsValue a < 2 ^ a.length := by
  induction a with
  | nil => decide
  | cons b tail ih =>
    simp only [bitsValue, List.length_cons, pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega

private theorem bitsValue_zeros (n : ℕ) : bitsValue (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsValue, ih]

private theorem letter_bits {w : List Bool} {threshold : ℕ} {bit : Bool}
    (hw : w ≠ []) (emits : decide (threshold ≤ bitsValue w) = bit) :
    letter w.length threshold (bitsValue w) = bitsValue (w.drop 1 ++ [bit]) := by
  cases w with
  | nil => contradiction
  | cons b tail =>
    have shift : bitsValue (b :: tail) / 2 = bitsValue tail := by
      cases b <;> simp [bitsValue, Bool.toNat]
      omega
    rw [letter, shift, List.length_cons, Nat.add_sub_cancel, List.drop_succ_cons,
      List.drop_zero, bitsValue_append]
    cases bit
    · rw [ite_eq_right (decide_eq_false_iff_not.mp emits)]
      simp [bitsValue, Bool.toNat]
    · rw [ite_eq_left (of_decide_eq_true emits)]
      simp [bitsValue, Bool.toNat]

private def Below (x y : Bool) : Prop := x.toNat ≤ y.toNat

private theorem bitsValue_weak {a b : List Bool} (h : List.Forall₂ Below a b) :
    bitsValue a ≤ bitsValue b := by
  induction h with
  | nil => rfl
  | cons hb _ ih =>
    simp only [bitsValue]
    dsimp [Below] at hb
    omega

private theorem bitsValue_strict {a b : List Bool} (h : List.Forall₂ Below a b)
    (hne : a ≠ b) : bitsValue a < bitsValue b := by
  induction h with
  | nil => contradiction
  | @cons x y xs ys hxy _ ih =>
    simp only [bitsValue]
    dsimp [Below] at hxy
    by_cases ht : xs = ys
    · have hb : x ≠ y := by
        intro same
        exact hne (by rw [ht, same])
      cases x <;> cases y <;> simp_all [Bool.toNat]
    · have := ih ht
      omega

def thermometer (l j : ℕ) : List Bool :=
  (List.range l).map (fun i => decide (l ≤ j + i))

@[simp] private theorem thermometer_length (l j : ℕ) : (thermometer l j).length = l := by
  simp [thermometer]

private theorem thermometer_bit (l j i : ℕ) (hi : i < (thermometer l j).length) :
    (thermometer l j)[i] = decide (l ≤ j + i) := by
  simp [thermometer]

private theorem thermometer_rel {l j k : ℕ} (hjk : j ≤ k) :
    List.Forall₂ Below (thermometer l j) (thermometer l k) := by
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro i hj hk
  change Below (thermometer l j)[i] (thermometer l k)[i]
  rw [thermometer_bit, thermometer_bit]
  unfold Below
  by_cases h : l ≤ j + i
  · have h' : l ≤ k + i := by omega
    simp [h, h']
  · simp [h, Bool.toNat]

private theorem thermometer_ne {l j k : ℕ} (hjk : j < k) (hk : k ≤ l) :
    thermometer l j ≠ thermometer l k := by
  let i := l - k
  have hi : i < l := by dsimp [i]; omega
  have hjlo : ¬l ≤ j + i := by dsimp [i]; omega
  have hkhi : l ≤ k + i := by dsimp [i]; omega
  intro eq
  have same := congrArg (fun digits : List Bool => digits[i]?) eq
  have h1 : i < (thermometer l j).length := by simpa
  have h2 : i < (thermometer l k).length := by simpa
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      thermometer_bit, thermometer_bit] at same
  simp [hjlo, hkhi] at same

private theorem thermometer_strict {l j k : ℕ} (hjk : j < k) (hk : k ≤ l) :
    bitsValue (thermometer l j) < bitsValue (thermometer l k) :=
  bitsValue_strict (thermometer_rel hjk.le) (thermometer_ne hjk hk)

private def targetKey (l i y : ℕ) : List Bool :=
  thermometer l y ++ (thermometer l y).take i

private theorem targetKey_strict {l i j k : ℕ} (hjk : j < k) (hk : k ≤ l) :
    bitsValue (targetKey l i j) < bitsValue (targetKey l i k) := by
  simp only [targetKey, bitsValue_append, thermometer_length]
  exact Nat.add_lt_add_of_lt_of_le (thermometer_strict hjk hk)
    (Nat.mul_le_mul_left _
      (bitsValue_weak (List.forall₂_take i (thermometer_rel hjk.le))))

private def firstWord (l : ℕ) (f : ℕ → ℕ) (i j : ℕ) : List Bool :=
  (thermometer l j).drop i ++ (thermometer l j ++ (thermometer l (f j)).take i)

private def secondWord (l : ℕ) (f : ℕ → ℕ) (i j : ℕ) : List Bool :=
  (thermometer l j).drop i ++ targetKey l i (f j)

private theorem firstWord_strict {l i j k : ℕ} {f : ℕ → ℕ} (hf : Monotone f)
    (hjk : j < k) (hk : k ≤ l) :
    bitsValue (firstWord l f i j) < bitsValue (firstWord l f i k) := by
  have hkey :
      bitsValue (thermometer l j ++ (thermometer l (f j)).take i) <
      bitsValue (thermometer l k ++ (thermometer l (f k)).take i) := by
    simp only [bitsValue_append, thermometer_length]
    exact Nat.add_lt_add_of_lt_of_le (thermometer_strict hjk hk)
      (Nat.mul_le_mul_left _
        (bitsValue_weak (List.forall₂_take i (thermometer_rel (hf hjk.le)))))
  unfold firstWord
  simp only [bitsValue_append, List.length_drop, thermometer_length] at hkey ⊢
  exact Nat.add_lt_add_of_le_of_lt
    (bitsValue_weak (List.forall₂_drop i (thermometer_rel (l := l) hjk.le)))
    (Nat.mul_lt_mul_of_pos_left hkey (Nat.pow_pos (by decide : 0 < 2)))

private theorem firstWord_length {l i j : ℕ} (f : ℕ → ℕ) (hi : i ≤ l) :
    (firstWord l f i j).length = 2 * l := by
  simp [firstWord, Nat.min_eq_left hi]
  omega

private theorem secondWord_length {l i j : ℕ} (f : ℕ → ℕ) (hi : i ≤ l) :
    (secondWord l f i j).length = 2 * l := by
  simp [secondWord, targetKey, Nat.min_eq_left hi]
  omega

private theorem shift_shape {a b mid : List Bool} {i : ℕ}
    (ha : i < a.length) (hb : i < b.length) :
    (a.drop i ++ (mid ++ b.take i)).drop 1 ++ [b[i]] =
      a.drop (i + 1) ++ (mid ++ b.take (i + 1)) := by
  rw [List.drop_append_of_le_length (by simp; omega : 1 ≤ (a.drop i).length),
      List.drop_drop, List.take_succ_eq_append_getElem hb]
  simp [List.append_assoc]

private theorem cutoff_exists {l : ℕ} {f c : ℕ → ℕ} (hf : Monotone f)
    (hc : ∀ j k, j < k → k ≤ l → c j < c k) (p : ℕ) :
    ∃ threshold, ∀ j ≤ l, threshold ≤ c j ↔ p ≤ f j := by
  classical
  by_cases available : ∃ j, j ≤ l ∧ p ≤ f j
  · let q := Nat.find available
    have hq := Nat.find_spec available
    refine ⟨c q, fun j hj => ⟨?_, ?_⟩⟩
    · intro cmp
      have notBefore : q ≤ j := by
        by_contra! before
        exact (not_le_of_gt (hc j q before hq.1)) cmp
      exact hq.2.trans (hf notBefore)
    · intro success
      have first : q ≤ j := Nat.find_min' available ⟨hj, success⟩
      rcases eq_or_lt_of_le first with eq | lt
      · rw [eq]
      · exact (hc q j lt hj).le
  · refine ⟨c l + 1, fun j hj => ⟨?_, ?_⟩⟩
    · intro cmp
      rcases eq_or_lt_of_le hj with eq | lt
      · subst j; omega
      · have := hc j l lt le_rfl
        omega
    · intro success
      exact (available ⟨j, hj, success⟩).elim

private theorem first_step {l i : ℕ} {f : ℕ → ℕ} (hf : Monotone f) (hi : i < l) :
    ∃ threshold, ∀ j ≤ l, letter (2 * l) threshold (bitsValue (firstWord l f i j)) =
      bitsValue (firstWord l f (i + 1) j) := by
  obtain ⟨threshold, test⟩ := cutoff_exists hf
    (fun _ _ hlt hk => firstWord_strict (l := l) (i := i) hf hlt hk) (l - i)
  refine ⟨threshold, fun j hj => ?_⟩
  let bit := (thermometer l (f j))[i]'(by simpa)
  have gate : decide (threshold ≤ bitsValue (firstWord l f i j)) = bit := by
    rw [show bit = decide (l ≤ f j + i) from thermometer_bit _ _ _ _]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (test j hj).trans (by omega)
  have shape : (firstWord l f i j).drop 1 ++ [bit] = firstWord l f (i + 1) j :=
    shift_shape (by simpa) (by simpa)
  rw [← firstWord_length (j := j) f hi.le, letter_bits (by
        intro empty
        have len := firstWord_length (j := j) f hi.le
        rw [empty, List.length_nil] at len
        omega) gate, shape]

private theorem second_threshold {l i j : ℕ} {f : ℕ → ℕ} (bounded : f j ≤ l) :
    2 ^ (l - i) * bitsValue (targetKey l i (l - i)) ≤ bitsValue (secondWord l f i j) ↔
      l - i ≤ f j := by
  unfold secondWord
  rw [bitsValue_append, List.length_drop, thermometer_length]
  constructor
  · intro cmp
    by_contra! small
    have key := targetKey_strict (i := i) small (Nat.sub_le l i)
    have room := bitsValue_range ((thermometer l j).drop i)
    simp only [List.length_drop, thermometer_length] at room
    have capped :
        bitsValue ((thermometer l j).drop i) +
            2 ^ (l - i) * bitsValue (targetKey l i (f j)) <
          2 ^ (l - i) * (bitsValue (targetKey l i (f j)) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact (not_le_of_gt (capped.trans_le (Nat.mul_le_mul_left _ key))) cmp
  · intro pass
    have key : bitsValue (targetKey l i (l - i)) ≤ bitsValue (targetKey l i (f j)) := by
      rcases eq_or_lt_of_le pass with eq | lt
      · rw [eq]
      · exact (targetKey_strict lt bounded).le
    exact (Nat.mul_le_mul_left _ key).trans (Nat.le_add_left _ _)

private theorem second_step {l i : ℕ} {f : ℕ → ℕ} (hi : i < l)
    (hf : ∀ j ≤ l, f j ≤ l) :
    ∃ threshold, ∀ j ≤ l, letter (2 * l) threshold (bitsValue (secondWord l f i j)) =
      bitsValue (secondWord l f (i + 1) j) := by
  let threshold := 2 ^ (l - i) * bitsValue (targetKey l i (l - i))
  refine ⟨threshold, fun j hj => ?_⟩
  let bit := (thermometer l (f j))[i]'(by simpa)
  have gate : decide (threshold ≤ bitsValue (secondWord l f i j)) = bit := by
    rw [show bit = decide (l ≤ f j + i) from thermometer_bit _ _ _ _]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (second_threshold (i := i) (l := l) (hf j hj)).trans (by omega)
  have shape : (secondWord l f i j).drop 1 ++ [bit] = secondWord l f (i + 1) j :=
    shift_shape (by simpa) (by simpa)
  rw [← secondWord_length (j := j) f hi.le, letter_bits (by
        intro empty
        have len := secondWord_length (j := j) f hi.le
        rw [empty, List.length_nil] at len
        omega) gate, shape]

def run (d : ℕ) (word : List ℕ) (x : ℕ) : ℕ :=
  word.foldl (fun state threshold => letter d threshold state) x

private theorem run_append (d : ℕ) (a b : List ℕ) (x : ℕ) :
    run d (a ++ b) x = run d b (run d a x) := by
  simp [run, List.foldl_append]

private theorem run_slots {d l : ℕ} (threshold : Fin l → ℕ) (state : ℕ → ℕ)
    (next : ∀ i : Fin l, letter d (threshold i) (state i) = state (i + 1)) :
    run d (List.ofFn threshold) (state 0) = state l := by
  induction l generalizing state with
  | zero => simp [run]
  | succ l ih =>
    rw [List.ofFn_succ]
    change run d (List.ofFn fun i : Fin l => threshold i.succ)
      (letter d (threshold 0) (state 0)) = state (l + 1)
    have first := next 0
    simp only [Fin.val_zero] at first
    rw [first]
    exact ih (fun i => threshold i.succ) (fun i => state (i + 1))
      (fun i => next i.succ)

def encode (l j : ℕ) : ℕ := bitsValue (thermometer l j ++ thermometer l j)

theorem encode_strict {l j k : ℕ} (hjk : j < k) (hk : k ≤ l) : encode l j < encode l k := by
  simp only [encode, bitsValue_append, thermometer_length]
  exact Nat.add_lt_add_of_lt_of_le (thermometer_strict hjk hk)
    (Nat.mul_le_mul_left _ (bitsValue_weak (thermometer_rel hjk.le)))

theorem encode_range (l j : ℕ) : encode l j < 2 ^ (2 * l) := by
  have h := bitsValue_range (thermometer l j ++ thermometer l j)
  simpa only [encode, List.length_append, thermometer_length, two_mul] using h

theorem two_copy_compiler (l : ℕ) (f : ℕ → ℕ) (hf : Monotone f)
    (bounded : ∀ j ≤ l, f j ≤ l) :
    ∃ word : List ℕ, word.length = 2 * l ∧
      ∀ j ≤ l, run (2 * l) word (encode l j) = encode l (f j) := by
  choose threshold₁ step₁ using fun i : Fin l => first_step hf i.isLt
  choose threshold₂ step₂ using fun i : Fin l => second_step i.isLt bounded
  refine ⟨List.ofFn threshold₁ ++ List.ofFn threshold₂, by simp; omega, fun j hj => ?_⟩
  have runFirst := run_slots threshold₁ (fun i => bitsValue (firstWord l f i j))
    (fun i => step₁ i j hj)
  have runSecond := run_slots threshold₂ (fun i => bitsValue (secondWord l f i j))
    (fun i => step₂ i j hj)
  have firstStart : bitsValue (firstWord l f 0 j) = encode l j := by simp [firstWord, encode]
  have seam : firstWord l f l j = secondWord l f 0 j := by simp [firstWord, secondWord, targetKey, List.take_of_length_le, List.drop_eq_nil_of_le]
  have secondFinish : bitsValue (secondWord l f l j) = encode l (f j) := by
    simp [secondWord, targetKey, encode, List.take_of_length_le, List.drop_eq_nil_of_le]
  rw [run_append, ← firstStart, runFirst, seam, runSecond, secondFinish]


private def rawDigits : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, x => (decide (x % 2 = 1)) :: rawDigits d (x / 2)

@[simp] private theorem rawDigits_length (d x : ℕ) : (rawDigits d x).length = d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp [rawDigits, ih]

private theorem rawDigits_value {d x : ℕ} (h : x < 2 ^ d) :
    bitsValue (rawDigits d x) = x := by
  induction d generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    simp [this, rawDigits, bitsValue]
  | succ d ih =>
    have small : x / 2 < 2 ^ d := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [pow_succ] using h)
    simp only [rawDigits, bitsValue, ih small]
    by_cases hbit : x % 2 = 1 <;> simp [hbit, Bool.toNat] <;> omega

private theorem rawDigits_inverse (w : List Bool) : rawDigits w.length (bitsValue w) = w := by
  induction w with
  | nil => rfl
  | cons b tail ih =>
    change decide ((b.toNat + 2 * bitsValue tail) % 2 = 1) ::
        rawDigits tail.length ((b.toNat + 2 * bitsValue tail) / 2) = b :: tail
    have div : (b.toNat + 2 * bitsValue tail) / 2 = bitsValue tail := by
      cases b <;> simp [Bool.toNat]
      omega
    have mod : decide ((b.toNat + 2 * bitsValue tail) % 2 = 1) = b := by
      cases b <;> simp [Bool.toNat]
    rw [div, mod, ih]

private def trace (d : ℕ) : List ℕ → ℕ → List Bool
  | [], _ => []
  | θ :: w, x => decide (θ ≤ x) :: trace d w (letter d θ x)

@[simp] private theorem trace_length (d : ℕ) (w : List ℕ) (x : ℕ) :
    (trace d w x).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons θ w ih => simp [trace, ih]

private theorem trace_mono (d : ℕ) (w : List ℕ) {x y : ℕ} (hxy : x ≤ y) :
    List.Forall₂ Below (trace d w x) (trace d w y) := by
  induction w generalizing x y with
  | nil => exact .nil
  | cons θ w ih =>
    apply List.Forall₂.cons
    · unfold Below
      by_cases h : θ ≤ x
      · simp [h, h.trans hxy]
      · simp [h, Bool.toNat]
    · exact ih (letter_mono d θ hxy)

private theorem run_repr {d : ℕ} (w : List ℕ) (a : List Bool)
    (ha : a.length = d) (hw : w.length ≤ d) :
    run d w (bitsValue a) = bitsValue (a.drop w.length ++ trace d w (bitsValue a)) := by
  induction w generalizing a with
  | nil => simp [run, trace]
  | cons θ w ih =>
    simp only [List.length_cons] at hw
    have nonempty : a ≠ [] := by intro eq; simp [eq] at ha; simp [← ha] at hw
    let bit := decide (θ ≤ bitsValue a)
    let next := a.drop 1 ++ [bit]
    have shift : letter d θ (bitsValue a) = bitsValue next := by
      rw [← ha]
      exact letter_bits nonempty rfl
    have dpos : 0 < d := by simpa only [← ha, List.length_pos_iff] using nonempty
    have lengthNext : next.length = d := by
      simp [next, ha]; omega
    change run d w (letter d θ (bitsValue a)) =
      bitsValue (a.drop (w.length + 1) ++ (bit :: trace d w (letter d θ (bitsValue a))))
    rw [shift, ih next lengthNext (Nat.le_of_succ_le hw)]
    unfold next
    rw [List.drop_append_of_le_length (by simp [ha]; omega), List.drop_drop]
    simp [List.append_assoc, Nat.add_comm 1]

private theorem count_strict {a b : List Bool} (h : List.Forall₂ Below a b) (hne : a ≠ b) :
    a.count true < b.count true := by
  induction h with
  | nil => contradiction
  | @cons x y xs ys hxy _ ih =>
    dsimp [Below] at hxy
    by_cases hr : xs = ys
    · have diff : x ≠ y := fun h => hne (by rw [h, hr])
      cases x <;> cases y <;> simp_all [Bool.toNat]
    · have diff := ih hr
      cases x <;> cases y <;> simp_all [Bool.toNat]
      omega

def productRank (d : ℕ) (word : List ℕ) : ℕ :=
  ((Finset.range (2 ^ d)).image (run d word)).card

theorem productRank_at_d {d : ℕ} {word : List ℕ} (h : word.length = d) :
    productRank d word ≤ d + 1 := by
  let count (x : ℕ) := (rawDigits d x).count true
  let R := (Finset.range (2 ^ d)).image (run d word)
  have trace_eq {x : ℕ} (hx : x < 2 ^ d) :
      rawDigits d (run d word x) = trace d word x := by
    have written := run_repr word (rawDigits d x) (rawDigits_length d x) h.le
    simp only [rawDigits_value hx, h, List.drop_eq_nil_of_le (by simp : (rawDigits d x).length ≤ d),
      List.nil_append] at written
    rw [written]
    have inv := rawDigits_inverse (trace d word x)
    simpa only [trace_length, h] using inv
  have countInjective : Set.InjOn count R := by
    intro x hx y hy same
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    change (rawDigits d (run d word a)).count true =
      (rawDigits d (run d word b)).count true at same
    rw [trace_eq ha', trace_eq hb'] at same
    have identical : trace d word a = trace d word b := by
      by_contra! different
      rcases le_total a b with hab | hba
      · exact (count_strict (trace_mono d word hab) different).ne same
      · exact (count_strict (trace_mono d word hba) (Ne.symm different)).ne same.symm
    have value_eq (y : ℕ) (hy : y < 2 ^ d) : run d word y = bitsValue (trace d word y) := by
      have hs := run_repr word (rawDigits d y) (rawDigits_length d y) h.le
      simpa only [rawDigits_value hy, h,
        List.drop_eq_nil_of_le (by simp : (rawDigits d y).length ≤ d), List.nil_append] using hs
    rw [value_eq a ha', value_eq b hb', identical]
  have countBound : R.image count ⊆ Finset.range (d + 1) := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    apply Finset.mem_range.mpr
    have hcount := List.count_le_length (a := true) (l := rawDigits d x)
    simpa [count, Nat.lt_succ_iff] using hcount
  change R.card ≤ d + 1
  rw [← Finset.card_image_of_injOn countInjective, ← Finset.card_range (d + 1)]
  exact Finset.card_le_card countBound

private theorem run_range (d : ℕ) (w : List ℕ) (x : ℕ) (hd : 0 < d) (hx : x < 2 ^ d) :
    run d w x < 2 ^ d := by
  induction w generalizing x with
  | nil => exact hx
  | cons θ w ih =>
    exact ih (letter d θ x) (letter_range hd hx)

private theorem run_cap {d x : ℕ} (word : List ℕ) (hd : 0 < d) (hx : x < 2 ^ d) :
    run d (word.map (min (2 ^ d))) x = run d word x := by
  induction word generalizing x with
  | nil => rfl
  | cons θ tail ih =>
    have same : letter d (min (2 ^ d) θ) x = letter d θ x := by
      by_cases hθ : θ ≤ 2 ^ d
      · rw [min_eq_right hθ]
      · have hcap : 2 ^ d ≤ θ := by omega
        have hlarge : ¬θ ≤ x := by omega
        simp [letter, min_eq_left hcap, Nat.not_le_of_gt hx, hlarge]
    change run d (tail.map (min (2 ^ d))) (letter d (min (2 ^ d) θ) x) =
      run d tail (letter d θ x)
    rw [same]
    exact ih (letter_range hd hx)

theorem bounded_two_copy_compiler (l : ℕ) (hpos : 0 < l) (f : ℕ → ℕ) (hf : Monotone f)
    (bounded : ∀ j ≤ l, f j ≤ l) :
    ∃ word : List ℕ, word.length = 2 * l ∧ (∀ θ ∈ word, θ ≤ 2 ^ (2 * l)) ∧
      ∀ j ≤ l, run (2 * l) word (encode l j) = encode l (f j) := by
  obtain ⟨word, length, sim⟩ := two_copy_compiler l f hf bounded
  refine ⟨word.map (min (2 ^ (2 * l))), by simpa using length, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hθ
    exact min_le_left _ q
  · intro j hj
    rw [run_cap word (by omega) (encode_range l j)]
    exact sim j hj

theorem productRank_le {d : ℕ} (w : List ℕ) (hd : 0 < d) (hw : d ≤ w.length) :
    productRank d w ≤ d + 1 := by
  let start := w.take (w.length - d)
  let last := w.drop (w.length - d)
  have split : w = start ++ last := (List.take_append_drop _ _).symm
  have lengthLast : last.length = d := by simp [last]; omega
  have imageSubset :
      (Finset.range (2 ^ d)).image (run d w) ⊆ (Finset.range (2 ^ d)).image (run d last) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨run d start x, ?_, ?_⟩
    · exact Finset.mem_range.mpr (run_range d start x hd (Finset.mem_range.mp hx))
    · rw [split, run_append]
  exact (Finset.card_le_card imageSubset).trans (productRank_at_d lengthLast)

private theorem below_append {a b x y : List Bool} (h₁ : List.Forall₂ Below a b)
    (h₂ : List.Forall₂ Below x y) : List.Forall₂ Below (a ++ x) (b ++ y) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

private def rotateWord (l i j : ℕ) : List Bool :=
  (thermometer l j).drop i ++ (thermometer l j).take i

private theorem rotate_length (l i j : ℕ) : (rotateWord l i j).length = l := by
  simp [rotateWord]
  omega

private theorem rotate_order {l i j k : ℕ} (hjk : j < k) (hk : k ≤ l) :
    bitsValue (rotateWord l i j) < bitsValue (rotateWord l i k) := by
  have hr := thermometer_rel (l := l) hjk.le
  apply bitsValue_strict (below_append (List.forall₂_drop i hr) (List.forall₂_take i hr))
  intro eq
  obtain ⟨drops, takes⟩ := List.append_inj eq (by simp)
  exact thermometer_ne hjk hk (by rw [← List.take_append_drop i (thermometer l j), takes, drops,
    List.take_append_drop])

private theorem rotate_step {l i : ℕ} (hi : i < l) :
    ∃ threshold, ∀ j ≤ l,
      letter l threshold (bitsValue (rotateWord l i j)) = bitsValue (rotateWord l (i + 1) j) := by
  obtain ⟨threshold, test⟩ := cutoff_exists
    (show Monotone (fun j : ℕ => j) from monotone_id)
    (fun _ _ hlt hk => rotate_order (i := i) hlt hk) (l - i)
  refine ⟨threshold, fun j hj => ?_⟩
  let bit := (thermometer l j)[i]'(by simpa)
  have gate : decide (threshold ≤ bitsValue (rotateWord l i j)) = bit := by
    rw [show bit = decide (l ≤ j + i) from thermometer_bit _ _ _ _]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (test j hj).trans (by omega)
  have shape : (rotateWord l i j).drop 1 ++ [bit] = rotateWord l (i + 1) j := by
    simpa [rotateWord] using
      (shift_shape (a := thermometer l j) (b := thermometer l j) (mid := [])
        (i := i) (by simpa) (by simpa))
  have nonempty : rotateWord l i j ≠ [] := by
    intro empty
    have len := rotate_length l i j
    rw [empty, List.length_nil] at len
    omega
  have moved := letter_bits nonempty gate
  rw [rotate_length, shape] at moved
  exact moved

theorem sharp_productRank (d : ℕ) (hd : 0 < d) :
    ∃ word : List ℕ, word.length = d ∧ productRank d word = d + 1 := by
  choose threshold step using fun i : Fin d => rotate_step i.isLt
  let word := List.ofFn threshold
  have length : word.length = d := by simp [word]
  have fixed (j : ℕ) (hj : j ≤ d) :
      run d word (bitsValue (thermometer d j)) = bitsValue (thermometer d j) := by
    have runRot := run_slots threshold (fun i => bitsValue (rotateWord d i j))
      (fun i => step i j hj)
    simpa [rotateWord, word, List.take_of_length_le, List.drop_eq_nil_of_le] using runRot
  let codes := (Finset.range (d + 1)).image (fun j => bitsValue (thermometer d j))
  have codesSub : codes ⊆ (Finset.range (2 ^ d)).image (run d word) := by
    intro code hcode
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hcode
    have fit := bitsValue_range (thermometer d j)
    rw [thermometer_length] at fit
    exact Finset.mem_image.mpr ⟨bitsValue (thermometer d j), Finset.mem_range.mpr fit,
      fixed j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩
  have codesCard : codes.card = d + 1 := by
    have inj : Set.InjOn (fun j => bitsValue (thermometer d j)) (Finset.range (d + 1)) := by
      intro a ha b hb equal
      rcases lt_trichotomy a b with lt | eq | gt
      · exact ((thermometer_strict lt (Nat.le_of_lt_succ (Finset.mem_range.mp hb))).ne equal).elim
      · exact eq
      · exact ((thermometer_strict gt (Nat.le_of_lt_succ (Finset.mem_range.mp ha))).ne equal.symm).elim
    simp [codes, Finset.card_image_of_injOn inj]
  refine ⟨word, length, le_antisymm (productRank_le word hd length.ge) ?_⟩
  exact codesCard ▸ Finset.card_le_card codesSub

end PEqualNP.Research.ThresholdShiftCompiler

#print axioms PEqualNP.Research.ThresholdShiftCompiler.letter_mono
#print axioms PEqualNP.Research.ThresholdShiftCompiler.letter_range
#print axioms PEqualNP.Research.ThresholdShiftCompiler.encode_strict
#print axioms PEqualNP.Research.ThresholdShiftCompiler.encode_range
#print axioms PEqualNP.Research.ThresholdShiftCompiler.two_copy_compiler
#print axioms PEqualNP.Research.ThresholdShiftCompiler.bounded_two_copy_compiler
#print axioms PEqualNP.Research.ThresholdShiftCompiler.productRank_at_d
#print axioms PEqualNP.Research.ThresholdShiftCompiler.productRank_le
#print axioms PEqualNP.Research.ThresholdShiftCompiler.sharp_productRank
