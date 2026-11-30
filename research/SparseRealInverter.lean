import ExplicitRealBasis

/-!
# A sparse real inverter on two-choice weights

The circuit computes the binary digits of the sum of the selectors using
a fixed clamp. One complement of each digit gives the complement of that
sum. Two affine scans then recover the complementary selector at each input.
-/

namespace PEqualNP.ResolutionCover.ExplicitReal

open BoundedComplement

private abbrev scanTail (n : ℕ) := (n+1)+((n+1)+(1+n))
private abbrev stepTail (n d : ℕ) := 4*d+scanTail n
private abbrev invSize (n d : ℕ) := n+(n+(1+stepTail n d))

private abbrev rawWire {n d : ℕ} (i : Fin n) : Fin (invSize n d) :=
  i.castAdd _

private abbrev bitWire {n d : ℕ} (i : Fin n) : Fin (invSize n d) :=
  Fin.natAdd n (i.castAdd _)

private abbrev initialWire (n d : ℕ) : Fin (invSize n d) :=
  Fin.natAdd n (Fin.natAdd n ((0 : Fin 1).castAdd _))

private abbrev place (n d : ℕ) (u : Fin (stepTail n d)) : Fin (invSize n d) :=
  Fin.natAdd n (Fin.natAdd n (Fin.natAdd 1 u))

private abbrev stepWire (n d : ℕ) (u : Fin (4*d)) : Fin (invSize n d) :=
  place n d (u.castAdd (scanTail n))

private abbrev stageSlot {d : ℕ} (i : Fin d) (k : Fin 4) : Fin (4*d) :=
  ⟨4*i.val+k.val, by have := i.isLt; have := k.isLt; omega⟩

private abbrev shiftWire {n d : ℕ} (i : Fin d) : Fin (invSize n d) :=
  stepWire n d (stageSlot i 0)

private abbrev quotWire {n d : ℕ} (i : Fin d) : Fin (invSize n d) :=
  stepWire n d (stageSlot i 1)

private abbrev negWire {n d : ℕ} (i : Fin d) : Fin (invSize n d) :=
  stepWire n d (stageSlot i 2)

private abbrev rankWire (n d : ℕ) (i : Fin (d+1)) : Fin (invSize n d) :=
  ⟨n+(n+4*i.val), by
    have := i.isLt
    unfold invSize stepTail scanTail
    omega⟩

private abbrev afterSteps (n d : ℕ) (u : Fin (scanTail n)) : Fin (invSize n d) :=
  place n d (Fin.natAdd (4*d) u)

private abbrev prefixWire {n d : ℕ} (j : Fin (n+1)) : Fin (invSize n d) :=
  afterSteps n d (j.castAdd _)

private abbrev suffixWire {n d : ℕ} (j : Fin (n+1)) : Fin (invSize n d) :=
  afterSteps n d (Fin.natAdd (n+1) (j.castAdd _))

private abbrev sumNegWire (n d : ℕ) : Fin (invSize n d) :=
  afterSteps n d (Fin.natAdd (n+1) (Fin.natAdd (n+1) ((0 : Fin 1).castAdd n)))

private abbrev outWire {n d : ℕ} (i : Fin n) : Fin (invSize n d) :=
  afterSteps n d (Fin.natAdd (n+1) (Fin.natAdd (n+1) (Fin.natAdd 1 i)))

private def power (d i : ℕ) : ℕ := 2^(d-(i+1))

private theorem power_pos (d i : ℕ) : 0 < power d i := Nat.two_pow_pos _

private def selectorWeight {n : ℕ} (span : Fin n → ℕ) (i : Fin n) : Weight :=
  ⟨1/(span i : ℚ), by positivity⟩

private def bitGate {n : ℕ} (span : Fin n → ℕ) (i : Fin n) : Gate (Fin n) (n+i.val) :=
  .affine (-(selectorWeight span i).val)
    [(⟨i.val, by have := i.isLt; omega⟩, selectorWeight span i)]

private def initialGate (n : ℕ) (i : Fin 1) : Gate (Fin n) (n+(n+i.val)) :=
  .affine 0 (List.ofFn fun j : Fin n =>
    (⟨n+j.val, by have := j.isLt; omega⟩, unitWeight))

private abbrev stepIndex (n : ℕ) (u : ℕ) : ℕ := n+(n+(1+u))

private def stepRankRef (n : ℕ) {d : ℕ} (u : Fin (4*d)) : Fin (stepIndex n u.val) :=
  ⟨n+(n+4*(u.val/4)), by dsimp [stepIndex]; omega⟩

private def stepPrevRef (n : ℕ) {d : ℕ} (u : Fin (4*d)) : Fin (stepIndex n u.val) :=
  ⟨n+(n+u.val), by dsimp [stepIndex]; omega⟩

private def stepGate (n d : ℕ) (u : Fin (4*d)) : Gate (Fin n) (stepIndex n u.val) :=
  let p := power d (u.val/4)
  if u.val%4=0 then
    .affine (1-(p:ℚ)) [(stepRankRef n u, unitWeight)]
  else if u.val%4=1 then
    .clamp (stepPrevRef n u)
  else if u.val%4=2 then
    .neg (stepPrevRef n u)
  else
    .affine (-(p:ℚ)) [(stepRankRef n u, unitWeight), (stepPrevRef n u, integerWeight p)]

private abbrev afterStepIndex (n d : ℕ) (u : ℕ) : ℕ := stepIndex n (4*d+u)

private def prefixGate (n d : ℕ) (j : Fin (n+1)) :
    Gate (Fin n) (afterStepIndex n d j.val) :=
  if h : j.val=0 then .affine 0 []
  else .affine 0
    [(⟨afterStepIndex n d (j.val-1), by dsimp [afterStepIndex, stepIndex]; omega⟩, unitWeight),
      (⟨n+(j.val-1), by dsimp [afterStepIndex, stepIndex]; omega⟩, unitWeight)]

private abbrev suffixIndex (n d : ℕ) (j : ℕ) : ℕ := afterStepIndex n d (n+1+j)

private def suffixGate (n d : ℕ) (j : Fin (n+1)) :
    Gate (Fin n) (suffixIndex n d j.val) :=
  if h : j.val=0 then .affine 0 []
  else .affine 0
    [(⟨suffixIndex n d (j.val-1), by dsimp [suffixIndex, afterStepIndex, stepIndex]; omega⟩, unitWeight),
      (⟨n+(n-j.val), by dsimp [suffixIndex, afterStepIndex, stepIndex]; omega⟩, unitWeight)]

private abbrev outIndex (n d : ℕ) (j : ℕ) : ℕ := suffixIndex n d (n+1+j)

private def sumNegGate (n d : ℕ) (j : Fin 1) :
    Gate (Fin n) (outIndex n d j.val) :=
  .affine (1-∑ i : Fin d, (power d i.val : ℚ))
    (List.ofFn fun i : Fin d =>
      (⟨stepIndex n (4*i.val+2), by have := i.isLt; dsimp [outIndex, suffixIndex, afterStepIndex, stepIndex]; omega⟩, integerWeight (power d i.val)))

private def outGate (n d : ℕ) (i : Fin n) :
    Gate (Fin n) (outIndex n d (1+i.val)) :=
  .affine 0
    [(⟨outIndex n d 0, by dsimp [outIndex, suffixIndex, afterStepIndex, stepIndex]; omega⟩, unitWeight),
      (⟨afterStepIndex n d i.val, by dsimp [outIndex, suffixIndex, afterStepIndex, stepIndex]; omega⟩, unitWeight),
      (⟨suffixIndex n d (n-(i.val+1)), by have := i.isLt; dsimp [outIndex, suffixIndex, afterStepIndex, stepIndex]; omega⟩, unitWeight)]

private def inverter {n : ℕ} (span : Fin n → ℕ) (d : ℕ) : Circuit (Fin n) (invSize n d) where
  gates := Fin.addCases (motive := fun g => Gate (Fin n) g.val) (fun i => .input i)
    (Fin.addCases (motive := fun g => Gate (Fin n) (n+g.val)) (bitGate span)
      (Fin.addCases (motive := fun g => Gate (Fin n) (n+(n+g.val))) (initialGate n)
        (Fin.addCases (motive := fun u => Gate (Fin n) (stepIndex n u.val)) (stepGate n d)
          (Fin.addCases (motive := fun u => Gate (Fin n) (afterStepIndex n d u.val))
            (prefixGate n d)
            (Fin.addCases (motive := fun u => Gate (Fin n) (suffixIndex n d u.val))
              (suffixGate n d)
              (Fin.addCases (motive := fun u => Gate (Fin n) (outIndex n d u.val))
                (sumNegGate n d) (outGate n d)))))))
  output := initialWire n d

section Inverter

variable {n d : ℕ} (span : Fin n → ℕ)

local notation "C" => inverter span d

private theorem gate_raw (i : Fin n) : (C).gates (rawWire i) = .input i := by
  simp only [inverter, rawWire, Fin.addCases_left]

private theorem gate_bit (i : Fin n) : (C).gates (bitWire i) = bitGate span i := by
  simp only [inverter, bitWire, Fin.addCases_right, Fin.addCases_left]

private theorem gate_initial : (C).gates (initialWire n d) = initialGate n 0 := by
  simp only [inverter, initialWire, Fin.addCases_right, Fin.addCases_left]

private theorem gate_step (u : Fin (4*d)) : (C).gates (stepWire n d u) = stepGate n d u := by
  simp only [inverter, stepWire, place, Fin.addCases_right, Fin.addCases_left]

private theorem gate_prefix (j : Fin (n+1)) : (C).gates (prefixWire j) = prefixGate n d j := by
  simp only [inverter, prefixWire, afterSteps, place, Fin.addCases_right, Fin.addCases_left]

private theorem gate_suffix (j : Fin (n+1)) : (C).gates (suffixWire j) = suffixGate n d j := by
  simp only [inverter, suffixWire, afterSteps, place, Fin.addCases_right, Fin.addCases_left]

private theorem gate_sumNeg : (C).gates (sumNegWire n d) = sumNegGate n d 0 := by
  simp only [inverter, sumNegWire, afterSteps, place, Fin.addCases_right, Fin.addCases_left]

private theorem gate_out (i : Fin n) : (C).gates (outWire i) = outGate n d i := by
  simp only [inverter, outWire, afterSteps, place, Fin.addCases_right]

private theorem eval_raw (w : Fin n → ℝ) (i : Fin n) : eval C w (rawWire i) = w i := by
  rw [eval, gate_raw]

private theorem eval_bit (w : Fin n → ℝ) (i : Fin n) :
    eval C w (bitWire i) = (w i-1)/(span i:ℝ) := by
  rw [eval, gate_bit]
  change ((-(selectorWeight span i).val : ℚ) : ℝ) +
    (((selectorWeight span i).val:ℝ)*eval C w (rawWire i)+0) = _
  simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, selectorWeight, add_zero, eval_raw]
  ring

private theorem eval_initial (w : Fin n → ℝ) :
    eval C w (initialWire n d) = ∑ i : Fin n, eval C w (bitWire i) := by
  rw [eval, gate_initial]
  simp only [initialGate]
  rw [List.map_ofFn, List.sum_ofFn]
  change (0:ℝ) + (∑ i : Fin n, (unitWeight.val:ℝ)*eval C w (bitWire i)) = _
  simp [unitWeight]

private theorem stepSlot_mod (i : Fin d) (k : Fin 4) : (stageSlot i k).val%4 = k.val := by
  change (4*i.val+k.val)%4 = k.val
  have := k.isLt
  omega

private theorem stepSlot_div (i : Fin d) (k : Fin 4) : (stageSlot i k).val/4 = i.val := by
  change (4*i.val+k.val)/4 = i.val
  have := k.isLt
  omega

@[simp] private theorem rank_start : rankWire n d 0 = initialWire n d := rfl

private theorem rank_next (i : Fin d) : rankWire n d i.succ = stepWire n d (stageSlot i 3) := by
  apply Fin.ext
  change n+(n+4*(i.val+1)) = n+(n+(1+(4*i.val+3)))
  omega

private theorem rank_parent (i : Fin d) (k : Fin 4) :
    child (stepWire n d (stageSlot i k)) (stepRankRef n (stageSlot i k)) =
      rankWire n d i.castSucc := by
  apply Fin.ext
  change n+(n+4*((stageSlot i k).val/4)) = n+(n+4*i.val)
  rw [stepSlot_div]

private theorem prev_parent (i : Fin d) (k : Fin 3) :
    child (stepWire n d (stageSlot i k.succ)) (stepPrevRef n (stageSlot i k.succ)) =
      stepWire n d (stageSlot i (k.castAdd 1)) := by
  apply Fin.ext
  change n+(n+(4*i.val+(k.val+1))) = n+(n+(1+(4*i.val+k.val)))
  omega

private theorem eval_shift (w : Fin n → ℝ) (i : Fin d) : eval C w (shiftWire i) =
    eval C w (rankWire n d i.castSucc)-(power d i.val:ℝ)+1 := by
  rw [shiftWire, eval, gate_step, stepGate, stepSlot_mod, stepSlot_div]
  simp only [Fin.val_zero, ite_true]
  change ((1-(power d i.val:ℚ):ℚ):ℝ) +
    ((unitWeight.val:ℝ)*eval C w
      (child (stepWire n d (stageSlot i 0)) (stepRankRef n (stageSlot i 0)))+0) = _
  rw [rank_parent]
  simp [unitWeight]
  ring

private theorem eval_quot (w : Fin n → ℝ) (i : Fin d) : eval C w (quotWire i) =
    unitClamp (eval C w (shiftWire i)) := by
  rw [quotWire, eval, gate_step, stepGate, stepSlot_mod]
  simp only [Fin.val_one, Nat.one_ne_zero, ite_false, ite_true]
  change unitClamp (eval C w (child (stepWire n d (stageSlot i (0 : Fin 3).succ))
    (stepPrevRef n (stageSlot i (0 : Fin 3).succ)))) = _
  rw [prev_parent]
  rfl

private theorem eval_neg (w : Fin n → ℝ) (i : Fin d) : eval C w (negWire i) =
    1-eval C w (quotWire i) := by
  rw [negWire, eval, gate_step, stepGate, stepSlot_mod]
  simp only [Fin.val_two, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide, ite_false, ite_true]
  change 1-eval C w (child (stepWire n d (stageSlot i (1 : Fin 3).succ))
    (stepPrevRef n (stageSlot i (1 : Fin 3).succ))) = _
  rw [prev_parent]
  rfl

private theorem eval_next (w : Fin n → ℝ) (i : Fin d) :
    eval C w (rankWire n d i.succ) = eval C w (rankWire n d i.castSucc)
      + (power d i.val:ℝ)*eval C w (negWire i) - (power d i.val:ℝ) := by
  rw [rank_next, eval, gate_step, stepGate, stepSlot_mod, stepSlot_div]
  simp only [show (3:Fin 4).val = 3 by rfl, show (3:ℕ) ≠ 0 by decide,
    show (3:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 2 by decide, ite_false]
  change ((-(power d i.val:ℚ)):ℝ) +
    ((unitWeight.val:ℝ)*eval C w (child (stepWire n d (stageSlot i 3)) (stepRankRef n (stageSlot i 3))) +
      (((integerWeight (power d i.val)).val:ℝ)*eval C w
        (child (stepWire n d (stageSlot i 3)) (stepPrevRef n (stageSlot i 3)))+0)) = _
  have previous := prev_parent (n:=n) i (2 : Fin 3)
  change child (stepWire n d (stageSlot i 3)) (stepPrevRef n (stageSlot i 3)) = negWire i at previous
  rw [rank_parent, previous]
  simp [integerWeight, unitWeight]
  ring

private def residues (d initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | j+1 => residues d initial j % power d j

private theorem residues_lt (initial : ℕ) (fits : initial < 2^d) (j : ℕ) :
    residues d initial j < 2^(d-j) := by
  cases j with
  | zero => exact fits
  | succ j => exact Nat.mod_lt _ (power_pos d j)

private theorem quotient_range (initial : ℕ) (fits : initial < 2^d) (i : Fin d) :
    residues d initial i.val < 2*power d i.val := by
  have exp : d-i.val = (d-(i.val+1))+1 := by have := i.isLt; omega
  have bound := residues_lt initial fits i.val
  rw [exp, pow_succ, Nat.mul_comm] at bound
  exact bound

private theorem eval_rank (w : Fin n → ℝ) (initial : ℕ)
    (start : (∑ i : Fin n, eval C w (bitWire i)) = (initial:ℝ))
    (fits : initial < 2^d) (j : Fin (d+1)) :
    eval C w (rankWire n d j) = (residues d initial j.val:ℝ) := by
  induction j using Fin.induction with
  | zero => rw [rank_start, eval_initial, start]; rfl
  | succ i ih =>
    rw [eval_next, eval_neg, eval_quot, eval_shift, ih]
    exact clipped_quotient_remainder _ _ (power_pos d i.val) (quotient_range initial fits i)

private theorem eval_neg_bit (w : Fin n → ℝ) (initial : ℕ)
    (start : (∑ i : Fin n, eval C w (bitWire i)) = (initial:ℝ))
    (fits : initial < 2^d) (i : Fin d) :
    eval C w (negWire i) = 0 ∨ eval C w (negWire i) = 1 := by
  rw [eval_neg, eval_quot, eval_shift, eval_rank span w initial start fits i.castSucc]
  change 1-unitClamp ((residues d initial i.val:ℝ)-(power d i.val:ℝ)+1) = 0 ∨
    1-unitClamp ((residues d initial i.val:ℝ)-(power d i.val:ℝ)+1) = 1
  rw [unitClamp_quotient_on_nat _ _ (power_pos d i.val) (quotient_range initial fits i)]
  have qSmall : residues d initial i.val / power d i.val < 2 :=
    (Nat.div_lt_iff_lt_mul (power_pos d i.val)).mpr (quotient_range initial fits i)
  have bit : residues d initial i.val / power d i.val = 0 ∨
      residues d initial i.val / power d i.val = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ qSmall)
  rcases bit with h | h <;> simp [h]

private theorem eval_rank_end (w : Fin n → ℝ) (initial : ℕ)
    (start : (∑ i : Fin n, eval C w (bitWire i)) = (initial:ℝ))
    (fits : initial < 2^d) :
    eval C w (rankWire n d (Fin.last d)) = 0 := by
  rw [eval_rank span w initial start fits]
  have zero : residues d initial d = 0 := by
    have bound := residues_lt initial fits d
    simpa using bound
  simp [zero]

private theorem eval_prefix_sum (w : Fin n → ℝ) (j : Fin (n+1)) :
    eval C w (prefixWire j) = ∑ i : Fin n with i.val<j.val, eval C w (bitWire i) := by
  induction j using Fin.induction with
  | zero => rw [eval, gate_prefix]; simp [prefixGate]
  | succ i ih =>
    rw [eval, gate_prefix]
    simp only [prefixGate, Fin.val_succ, Nat.succ_ne_zero]
    change ((0:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval C w (prefixWire i.castSucc) +
      ((unitWeight.val:ℝ)*eval C w (bitWire i)+0)) = _
    simp only [Rat.cast_zero, unitWeight, Rat.cast_one, one_mul, add_zero, zero_add, ih]
    exact (sum_prefix_step (fun k => eval C w (bitWire k)) i).symm

private theorem eval_suffix_sum (w : Fin n → ℝ) (j : Fin (n+1)) :
    eval C w (suffixWire j) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => n-j.val ≤ i.val), eval C w (bitWire i) := by
  induction j using Fin.induction with
  | zero =>
    have empty : (Finset.univ : Finset (Fin n)).filter (fun i => n ≤ i.val) = ∅ := by
      ext i
      simp [Nat.not_le_of_lt i.isLt]
    rw [eval, gate_suffix]
    simp [suffixGate, empty]
  | succ i ih =>
    let k : Fin n := ⟨n-(i.val+1), by have := i.isLt; omega⟩
    have prior : n-i.val = k.val+1 := by dsimp [k]; have := i.isLt; omega
    rw [eval, gate_suffix]
    simp only [suffixGate, Fin.val_succ, Nat.succ_ne_zero]
    change ((0:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval C w (suffixWire i.castSucc) +
      ((unitWeight.val:ℝ)*eval C w (bitWire k)+0)) =
      ∑ a : Fin n with k.val≤a.val, eval C w (bitWire a)
    simp only [Rat.cast_zero, unitWeight, Rat.cast_one, one_mul, add_zero, zero_add, ih, Fin.val_castSucc,
      prior]
    rw [sum_suffix_step (fun a => eval C w (bitWire a)) k]
    congr 1

private theorem telescope (f : Fin (d+1) → ℝ) :
    (∑ i : Fin d, (f i.succ-f i.castSucc)) = f (Fin.last d)-f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

private theorem eval_complement_sum (w : Fin n → ℝ) :
    eval C w (sumNegWire n d) =
    1+eval C w (rankWire n d (Fin.last d))-eval C w (rankWire n d 0) := by
  rw [eval, gate_sumNeg]
  simp only [sumNegGate]
  rw [List.map_ofFn, List.sum_ofFn]
  change ((1-(∑ i : Fin d, (power d i.val:ℚ)):ℚ):ℝ) +
      (∑ i : Fin d, ((integerWeight (power d i.val)).val:ℝ)*eval C w (negWire i)) = _
  simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Rat.cast_natCast, integerWeight]
  have readings (i : Fin d) : (power d i.val:ℝ)*eval C w (negWire i) =
      (power d i.val:ℝ) +
        (eval C w (rankWire n d i.succ)-eval C w (rankWire n d i.castSucc)) := by
    linarith only [eval_next span w i]
  simp_rw [readings, Finset.sum_add_distrib]
  rw [telescope (fun i => eval C w (rankWire n d i))]
  ring

private theorem eval_out (w : Fin n → ℝ) (i : Fin n) :
    eval C w (outWire i) = eval C w (sumNegWire n d) +
      ∑ j ∈ Finset.univ.erase i, eval C w (bitWire j) := by
  let rev : Fin (n+1) := ⟨n-(i.val+1), by omega⟩
  have lower : n-rev.val = i.val+1 := by dsimp [rev]; have := i.isLt; omega
  rw [eval, gate_out]
  change ((0:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval C w (sumNegWire n d) +
    ((unitWeight.val:ℝ)*eval C w (prefixWire i.castSucc) +
      ((unitWeight.val:ℝ)*eval C w (suffixWire rev)+0))) = _
  simp only [Rat.cast_zero, unitWeight, Rat.cast_one, one_mul, add_zero, zero_add]
  rw [eval_prefix_sum, eval_suffix_sum, lower, sum_erase_eq_prefix_add_suffix]
  simp only [Fin.val_castSucc, Nat.succ_le_iff]

/-- The two positive weights at coordinate i are 1 and 1+span i. -/
noncomputable def twoChoiceInput (b : Fin n → Bool) (i : Fin n) : ℝ :=
  1+(span i:ℝ)*MonotoneReal.bitValue (b i)

private theorem eval_bit_on_choice (positive : ∀ i, 0 < span i) (b : Fin n → Bool) (i : Fin n) :
    eval C (twoChoiceInput span b) (bitWire i) = MonotoneReal.bitValue (b i) := by
  rw [eval_bit, twoChoiceInput]
  have nonzero : (span i:ℝ) ≠ 0 := by exact_mod_cast (positive i).ne'
  field_simp
  ring

private def choiceRank (b : Fin n → Bool) : ℕ := ∑ i, (b i).toNat

private theorem choiceRank_le (b : Fin n → Bool) : choiceRank b ≤ n := by
  calc
    _ ≤ ∑ i : Fin n, 1 := Finset.sum_le_sum fun i _ => by cases b i <;> decide
    _ = n := by simp

private theorem choiceRank_start (positive : ∀ i, 0 < span i) (b : Fin n → Bool) :
    (∑ i : Fin n, eval C (twoChoiceInput span b) (bitWire i)) = (choiceRank b:ℝ) := by
  simp only [choiceRank, Nat.cast_sum, eval_bit_on_choice span positive]
  exact Finset.sum_congr rfl fun i _ => by cases b i <;> simp [MonotoneReal.bitValue]

private theorem eval_out_on_choice (positive : ∀ i, 0 < span i) (enough : n+1≤2^d)
    (b : Fin n → Bool) (i : Fin n) :
    eval C (twoChoiceInput span b) (outWire i) = 1-MonotoneReal.bitValue (b i) := by
  let w := twoChoiceInput span b
  have start := choiceRank_start (d:=d) span positive b
  have fits : choiceRank b < 2^d := (choiceRank_le b).trans_lt (Nat.lt_of_succ_le enough)
  change eval C w (outWire i) = _
  rw [eval_out, eval_complement_sum, eval_rank_end span w _ start fits, rank_start, eval_initial]
  have rail := complemented_rank_reads_dual (fun j => eval C w (bitWire j)) 1
    (1-∑ j : Fin n, eval C w (bitWire j)) rfl i
  rw [eval_bit_on_choice span positive b i] at rail
  linarith only [rail]

private theorem inverter_index_cases (P : Fin (invSize n d) → Prop)
    (rawBlock : ∀ i : Fin n, P (rawWire i)) (bitBlock : ∀ i : Fin n, P (bitWire i))
    (initial : P (initialWire n d)) (stepBlock : ∀ u : Fin (4*d), P (stepWire n d u))
    (prefixBlock : ∀ j : Fin (n+1), P (prefixWire j))
    (suffixBlock : ∀ j : Fin (n+1), P (suffixWire j))
    (sumNeg : P (sumNegWire n d)) (outBlock : ∀ i : Fin n, P (outWire i))
    (g : Fin (invSize n d)) : P g := by
  refine Fin.addCases (motive := P) rawBlock ?_ g
  intro rest
  refine Fin.addCases (motive := fun u => P (Fin.natAdd n u)) bitBlock ?_ rest
  intro rest
  refine Fin.addCases (motive := fun u => P (Fin.natAdd n (Fin.natAdd n u))) ?_ ?_ rest
  · intro j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact initial
  · intro tail
    refine Fin.addCases (motive := fun u => P (place n d u)) stepBlock ?_ tail
    intro scans
    refine Fin.addCases (motive := fun u => P (afterSteps n d u)) prefixBlock ?_ scans
    intro scans
    refine Fin.addCases (motive := fun u => P (afterSteps n d (Fin.natAdd (n+1) u)))
      suffixBlock ?_ scans
    intro last
    refine Fin.addCases (motive := fun u =>
      P (afterSteps n d (Fin.natAdd (n+1) (Fin.natAdd (n+1) u)))) ?_ outBlock last
    intro j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact sumNeg

private theorem inverter_step_is_not (u : Fin (4*d)) :
    ((C).gates (stepWire n d u)).isNot = decide (u.val % 4 = 2) := by
  rw [gate_step, stepGate]
  by_cases h0 : u.val % 4 = 0
  · simp [h0, Gate.isNot]
  · by_cases h1 : u.val % 4 = 1
    · simp [h1, Gate.isNot]
    · by_cases h2 : u.val % 4 = 2 <;> simp [h0, h1, h2, Gate.isNot]

private theorem inverter_step_is_nonlinear (u : Fin (4*d)) :
    ((C).gates (stepWire n d u)).isNonlinear = decide (u.val % 4 = 1) := by
  rw [gate_step, stepGate]
  by_cases h0 : u.val % 4 = 0
  · simp [h0, Gate.isNonlinear]
  · by_cases h1 : u.val % 4 = 1
    · simp [h1, Gate.isNonlinear]
    · by_cases h2 : u.val % 4 = 2 <;> simp [h0, h1, h2, Gate.isNonlinear]

private theorem inverter_not_gates :
    (C).notGates = Finset.univ.image (negWire (n:=n) (d:=d)) := by
  ext g
  constructor
  · refine inverter_index_cases (fun g =>
      g ∈ (C).notGates → g ∈ Finset.univ.image (negWire (n:=n) (d:=d)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ g
    · intro i h
      simp [Circuit.mem_notGates, gate_raw, Gate.isNot] at h
    · intro i h
      simp [Circuit.mem_notGates, gate_bit, bitGate, Gate.isNot] at h
    · intro h
      simp [Circuit.mem_notGates, gate_initial, initialGate, Gate.isNot] at h
    · intro u h
      have hu : u.val % 4 = 2 := by
        simpa only [Circuit.mem_notGates, inverter_step_is_not, decide_eq_true_eq] using h
      let i : Fin d := ⟨u.val / 4, by have := u.isLt; omega⟩
      have eq : u = stageSlot i 2 := by
        apply Fin.ext
        change u.val = 4 * (u.val / 4) + 2
        omega
      rw [eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · intro j h
      rw [Circuit.mem_notGates, gate_prefix, prefixGate] at h
      split at h <;> simp [Gate.isNot] at h
    · intro j h
      rw [Circuit.mem_notGates, gate_suffix, suffixGate] at h
      split at h <;> simp [Gate.isNot] at h
    · intro h
      simp [Circuit.mem_notGates, gate_sumNeg, sumNegGate, Gate.isNot] at h
    · intro i h
      simp [Circuit.mem_notGates, gate_out, outGate, Gate.isNot] at h
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    simp [Circuit.mem_notGates, negWire, inverter_step_is_not]

private theorem inverter_nonlinear_subset :
    (C).nonlinearGates ⊆ Finset.univ.image (quotWire (n:=n) (d:=d)) := by
  intro g
  refine inverter_index_cases (fun g =>
    g ∈ (C).nonlinearGates → g ∈ Finset.univ.image (quotWire (n:=n) (d:=d)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ g
  · intro i h
    simp [Circuit.mem_nonlinearGates, gate_raw, Gate.isNonlinear] at h
  · intro i h
    simp [Circuit.mem_nonlinearGates, gate_bit, bitGate, Gate.isNonlinear] at h
  · intro h
    simp [Circuit.mem_nonlinearGates, gate_initial, initialGate, Gate.isNonlinear] at h
  · intro u h
    have hu : u.val % 4 = 1 := by
      simpa only [Circuit.mem_nonlinearGates, inverter_step_is_nonlinear, decide_eq_true_eq] using h
    let i : Fin d := ⟨u.val / 4, by have := u.isLt; omega⟩
    have eq : u = stageSlot i 1 := by
      apply Fin.ext
      change u.val = 4 * (u.val / 4) + 1
      omega
    rw [eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · intro j h
    rw [Circuit.mem_nonlinearGates, gate_prefix, prefixGate] at h
    split at h <;> simp [Gate.isNonlinear] at h
  · intro j h
    rw [Circuit.mem_nonlinearGates, gate_suffix, suffixGate] at h
    split at h <;> simp [Gate.isNonlinear] at h
  · intro h
    simp [Circuit.mem_nonlinearGates, gate_sumNeg, sumNegGate, Gate.isNonlinear] at h
  · intro i h
    simp [Circuit.mem_nonlinearGates, gate_out, outGate, Gate.isNonlinear] at h

private theorem inverter_nonlinear_count : (C).nonlinearGates.card ≤ d :=
  (Finset.card_le_card (inverter_nonlinear_subset span)).trans (Finset.card_image_le.trans (by simp))

private theorem inverter_nonlinear_clamp (g : Fin (invSize n d)) (member : g ∈ (C).nonlinearGates) :
    ∃ a : Fin g.val, (C).gates g = .clamp a := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (inverter_nonlinear_subset span member)
  refine ⟨stepPrevRef n (stageSlot i 1), ?_⟩
  simp [quotWire, gate_step, stepGate]

private theorem inverter_read_count : (C).readCount ≤ 9*n+9*d+4 := by
  let reads (g : Fin (invSize n d)) := ((C).gates g).readCount
  have uniform {k : ℕ} (f : Fin k → ℕ) (bound : ℕ) (h : ∀ i, f i ≤ bound) :
      (∑ i, f i) ≤ k * bound := by
    calc
      (∑ i, f i) ≤ ∑ _ : Fin k, bound := Finset.sum_le_sum (fun i _ => h i)
      _ = k * bound := by simp
  have addBlock {a b : ℕ} (f : Fin (a+b) → ℕ) (A B : ℕ)
      (left : (∑ i : Fin a, f (i.castAdd b)) ≤ A)
      (right : (∑ i : Fin b, f (Fin.natAdd a i)) ≤ B) :
      (∑ i, f i) ≤ A+B := by
    rw [Fin.sum_univ_add]
    exact Nat.add_le_add left right
  have rawBound (i : Fin n) : reads (rawWire i) ≤ 0 := by
    simp [reads, gate_raw, Gate.readCount]
  have bitBound (i : Fin n) : reads (bitWire i) ≤ 1 := by
    simp [reads, gate_bit, bitGate, Gate.readCount]
  have stepBound (u : Fin (4*d)) : reads (stepWire n d u) ≤ 2 := by
    change ((C).gates (stepWire n d u)).readCount ≤ 2
    rw [gate_step, stepGate]
    split
    · norm_num [Gate.readCount]
    · split
      · norm_num [Gate.readCount]
      · split <;> norm_num [Gate.readCount]
  have prefixBound (j : Fin (n+1)) : reads (prefixWire j) ≤ 2 := by
    change ((C).gates (prefixWire j)).readCount ≤ 2
    rw [gate_prefix, prefixGate]
    split <;> norm_num [Gate.readCount]
  have suffixBound (j : Fin (n+1)) : reads (suffixWire j) ≤ 2 := by
    change ((C).gates (suffixWire j)).readCount ≤ 2
    rw [gate_suffix, suffixGate]
    split <;> norm_num [Gate.readCount]
  have outBound (i : Fin n) : reads (outWire i) ≤ 3 := by
    simp [reads, gate_out, outGate, Gate.readCount]
  have total : (∑ g, reads g) ≤
      0+(n+(n+((4*d)*2+((n+1)*2+((n+1)*2+(d+n*3)))))) := by
    refine addBlock (a:=n) (b:=n+(1+stepTail n d)) reads _ _ ?_ ?_
    · change (∑ i : Fin n, reads (rawWire i)) ≤ 0
      simpa using uniform _ 0 rawBound
    · refine addBlock (a:=n) (b:=1+stepTail n d)
        (fun u => reads (Fin.natAdd n u)) _ _ ?_ ?_
      · change (∑ i : Fin n, reads (bitWire i)) ≤ n
        simpa using uniform _ 1 bitBound
      · refine addBlock (a:=1) (b:=stepTail n d)
          (fun u => reads (Fin.natAdd n (Fin.natAdd n u))) _ _ ?_ ?_
        · rw [Fin.sum_univ_one]
          change reads (initialWire n d) ≤ n
          simp [reads, gate_initial, initialGate, Gate.readCount]
        · refine addBlock (a:=4*d) (b:=scanTail n)
            (fun u => reads (place n d u)) _ _ ?_ ?_
          · change (∑ u : Fin (4*d), reads (stepWire n d u)) ≤ (4*d)*2
            exact uniform _ 2 stepBound
          · refine addBlock (a:=n+1) (b:=(n+1)+(1+n))
              (fun u => reads (afterSteps n d u)) _ _ ?_ ?_
            · change (∑ j : Fin (n+1), reads (prefixWire j)) ≤ (n+1)*2
              exact uniform _ 2 prefixBound
            · refine addBlock (a:=n+1) (b:=1+n)
                (fun u => reads (afterSteps n d (Fin.natAdd (n+1) u))) _ _ ?_ ?_
              · change (∑ j : Fin (n+1), reads (suffixWire j)) ≤ (n+1)*2
                exact uniform _ 2 suffixBound
              · refine addBlock (a:=1) (b:=n)
                  (fun u => reads (afterSteps n d (Fin.natAdd (n+1) (Fin.natAdd (n+1) u))))
                  _ _ ?_ ?_
                · rw [Fin.sum_univ_one]
                  change reads (sumNegWire n d) ≤ d
                  simp [reads, gate_sumNeg, sumNegGate, Gate.readCount]
                · change (∑ i : Fin n, reads (outWire i)) ≤ n*3
                  exact uniform _ 3 outBound
  change (∑ g, reads g) ≤ 9*n+9*d+4
  exact total.trans (by omega)

end Inverter

/-- On n two-choice weights, every selector and its complement can be
read from a sparse rational circuit. The only nonlinear gates are fixed
clamps. All d NOTs are Boolean on the promised inputs. -/
theorem exists_sparse_two_choice_inverter (n d : ℕ) (span : Fin n → ℕ)
    (positive : ∀ i, 0 < span i) (enough : n+1≤2^d) :
    ∃ (s : ℕ) (C : Circuit (Fin n) s) (bit dual : Fin n → Fin s),
      s = 5*n+4*d+4 ∧ C.readCount ≤ 9*n+9*d+4 ∧
      C.notGates.card = d ∧ C.nonlinearGates.card ≤ d ∧
      (∀ g ∈ C.nonlinearGates, ∃ a : Fin g.val, C.gates g = .clamp a) ∧
      (∀ (b : Fin n → Bool) g, g ∈ C.notGates →
        eval C (twoChoiceInput span b) g = 0 ∨ eval C (twoChoiceInput span b) g = 1) ∧
      ∀ (b : Fin n → Bool) (i : Fin n),
        eval C (twoChoiceInput span b) (bit i) = MonotoneReal.bitValue (b i) ∧
        eval C (twoChoiceInput span b) (dual i) = MonotoneReal.bitValue (!(b i)) := by
  have injective : Function.Injective (negWire (n:=n) (d:=d)) := by
    intro i j same
    apply Fin.ext
    have sameVal := congrArg Fin.val same
    change n+(n+(1+(4*i.val+2))) = n+(n+(1+(4*j.val+2))) at sameVal
    omega
  have count : (inverter span d).notGates.card = d := by
    rw [inverter_not_gates span, Finset.card_image_of_injective _ injective]
    simp
  refine ⟨invSize n d, inverter span d, bitWire, outWire, by
    unfold invSize stepTail scanTail
    omega,
    inverter_read_count span, count, inverter_nonlinear_count span, inverter_nonlinear_clamp span, ?_, ?_⟩
  · intro b g member
    rw [inverter_not_gates span] at member
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
    exact eval_neg_bit span _ (choiceRank b) (choiceRank_start span positive b)
      ((choiceRank_le b).trans_lt (Nat.lt_of_succ_le enough)) i
  · intro b i
    refine ⟨eval_bit_on_choice span positive b i, ?_⟩
    rw [eval_out_on_choice span positive enough]
    cases b i <;> norm_num [MonotoneReal.bitValue]

end PEqualNP.ResolutionCover.ExplicitReal
