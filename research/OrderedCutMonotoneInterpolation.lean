import OrderedWitnessCut
import Mathlib.Data.List.OfFn

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedCutMonotoneInterpolation

open OrderedCutBlock

variable {m : ℕ}

def paddedStep (a b : Bool) (i : Fin 8) : Update :=
  match i.val with
  | 0 => entry
  | 1 => if a then setBit else id
  | 2 => if b then setBit else id
  | 3 => expose
  | 4 => if a then clearBit else id
  | 5 => if b then clearBit else id
  | 6 => exit
  | _ => id

theorem paddedStep_nondecreasing (a b : Bool) (i : Fin 8) : Monotone (paddedStep a b i) := by
  cases a <;> cases b <;> fin_cases i <;> decide

def low (q : State) : Bool := decide (q.val < 2)

def paddedLabel (choose : Bool) (j : Fin 9) (q : State) : Bool :=
  if j.val = 5 then decide (q = 0) || (choose && decide (q = 1))
  else if j.val = 6 then decide (q = 0)
  else low q

def phaseCode (j : Fin 8) : Fin 8 :=
  match j.val with
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 6
  | 5 => 1
  | 6 => 0
  | _ => 7

theorem phaseCode_injective : Function.Injective phaseCode := by
  decide

def positiveLabel (s hi lo k₂ k₁ k₀ : Bool) : Bool :=
  hi && (lo || k₂ || k₁ || (k₀ && s))

theorem paddedLabel_positive_recode : ∀ (s : Bool) (j : Fin 8) (q : State),
    paddedLabel s j.castSucc q = positiveLabel s ((3 - q.val).testBit 1)
      ((3 - q.val).testBit 0) ((phaseCode j).val.testBit 2)
      ((phaseCode j).val.testBit 1) ((phaseCode j).val.testBit 0) := by
  decide

theorem paddedLabel_mono (j : Fin 9) (q : State) : Monotone fun s => paddedLabel s j q := by
  fin_cases j <;> fin_cases q <;> decide

theorem paddedLabel_step : ∀ (a b s : Bool), (if s then b else a) = true →
    ∀ (t : Fin 8) (q : State),
      paddedLabel s t.castSucc q ≤ paddedLabel s t.succ (paddedStep a b t q) := by
  decide

def routeState (a b : Bool) (q : State) (j : Fin 9) : State :=
  run ((List.ofFn (paddedStep a b)).take j.val) q

theorem routeState_step (a b : Bool) (q : State) (i : Fin 8) :
    routeState a b q i.succ = paddedStep a b i (routeState a b q i.castSucc) := by
  unfold routeState
  have bound : i.val < (List.ofFn (paddedStep a b)).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [Fin.val_succ, List.take_succ_eq_append_getElem bound, run_append, run_cons, run_nil]
  simp

theorem routeState_zero (a b : Bool) (q : State) : routeState a b q 0 = q := rfl

theorem routeState_last : ∀ (a b : Bool) (q : State), routeState a b q 8 = entry q := by
  decide

theorem routeState_positive : routeState false true 0 5 = 1 := by decide

def BlockStep (a b : Bool) (c : Fin 9 → State → Bool) : Prop :=
  ∀ t q, c t.castSucc q ≤ c t.succ (paddedStep a b t q)

theorem along_local_route {a b : Bool} {c : Fin 9 → State → Bool}
    (step : BlockStep a b c) (q : State) : Monotone fun j => c j (routeState a b q j) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [routeState_step]
  exact step i _

theorem local_positive {c : Fin 9 → State → Bool} (step : BlockStep false true c)
    (start : c 0 0 = true) : c 5 1 = true := by
  have move := along_local_route step 0 (show (0 : Fin 9) ≤ 5 by decide)
  change c 0 (routeState false true 0 0) ≤ c 5 (routeState false true 0 5) at move
  rw [routeState_zero, routeState_positive, start] at move
  exact le_antisymm (Bool.le_true _) move

theorem local_negative {c : Fin 9 → State → Bool} (step : BlockStep true false c)
    (finish : c 8 2 = false) : c 5 1 = false := by
  have first : c 5 1 ≤ c 6 1 := step 5 1
  have second : c 6 1 ≤ c 7 2 := step 6 1
  have third : c 7 2 ≤ c 8 2 := step 7 2
  have move := first.trans (second.trans third)
  rw [finish] at move
  exact le_antisymm move (Bool.false_le _)

def blockTime (x : Fin m) (j : Fin 9) : Fin (8 * m + 1) :=
  ⟨8 * x.val + j.val, by have hx := x.isLt; have hj := j.isLt; omega⟩

def stepTime (x : Fin m) (j : Fin 8) : Fin (8 * m) :=
  ⟨8 * x.val + j.val, by have hx := x.isLt; have hj := j.isLt; omega⟩

def boundary (x : Fin (m + 1)) : Fin (8 * m + 1) :=
  ⟨8 * x.val, by have hx := x.isLt; omega⟩

def addressBlock (t : Fin (8 * m)) : Fin m :=
  ⟨t.val / 8, by have bound := t.isLt; omega⟩

def addressPhase (t : Fin (8 * m)) : Fin 8 := ⟨t.val % 8, by omega⟩

@[simp] theorem addressBlock_step (x : Fin m) (j : Fin 8) :
    addressBlock (stepTime x j) = x := Fin.ext (by
  change (8 * x.val + j.val) / 8 = x.val
  have hj := j.isLt
  omega)

@[simp] theorem addressPhase_step (x : Fin m) (j : Fin 8) :
    addressPhase (stepTime x j) = j := Fin.ext (by
  change (8 * x.val + j.val) % 8 = j.val
  have hj := j.isLt
  omega)

@[simp] theorem stepTime_castSucc (x : Fin m) (j : Fin 8) :
    (stepTime x j).castSucc = blockTime x j.castSucc := rfl

@[simp] theorem stepTime_succ (x : Fin m) (j : Fin 8) :
    (stepTime x j).succ = blockTime x j.succ := Fin.ext (by
  change 8 * x.val + j.val + 1 = 8 * x.val + (j.val + 1)
  omega)

@[simp] theorem blockTime_zero (x : Fin m) : blockTime x 0 = boundary x.castSucc :=
  Fin.ext (by simp [blockTime, boundary])

@[simp] theorem blockTime_end (x : Fin m) : blockTime x 8 = boundary x.succ := Fin.ext (by
  change 8 * x.val + 8 = 8 * (x.val + 1)
  omega)

@[simp] theorem boundary_zero : boundary (0 : Fin (m + 1)) = 0 := rfl

@[simp] theorem boundary_last : boundary (Fin.last m) = Fin.last (8 * m) := rfl

def clockGraph (tests : Fin m → Bool × Bool) : LayeredCutGraph 2 (8 * m) where
  start w := !(w 1)
  finish w := w 1
  edge t u v := decide
    (paddedStep (tests (addressBlock t)).1 (tests (addressBlock t)).2
      (addressPhase t) (decode u) = decode v)

abbrev ClockLabel (m : ℕ) := Fin (8 * m + 1) → LayeredWord 2 → Bool

def localRead (c : ClockLabel m) (x : Fin m) (j : Fin 9) (q : State) : Bool :=
  c (blockTime x j) (encode q)

theorem localRead_step {tests : Fin m → Bool × Bool} {c : ClockLabel m}
    (cut : LayeredGraphCut (clockGraph tests) c) (x : Fin m) :
    BlockStep (tests x).1 (tests x).2 (localRead c x) := by
  intro i q
  let j := stepTime x i
  let next := paddedStep (tests x).1 (tests x).2 i q
  have edge : (clockGraph tests).edge j (encode q) (encode next) = true := by
    simp [clockGraph, j, next]
  simpa [localRead, j, next] using cut.step j edge

theorem across_boundaries {tests : Fin m → Bool × Bool} {c : ClockLabel m}
    (cut : LayeredGraphCut (clockGraph tests) c) {q : State} (fixed : entry q = q) :
    Monotone fun x : Fin (m + 1) => c (boundary x) (encode q) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro x
  have h := along_local_route (localRead_step cut x) q (show (0 : Fin 9) ≤ 8 by decide)
  change localRead c x 0 (routeState (tests x).1 (tests x).2 q 0) ≤
    localRead c x 8 (routeState (tests x).1 (tests x).2 q 8) at h
  simpa [localRead, routeState_zero, routeState_last, fixed] using h

theorem clock_positive {tests : Fin m → Bool × Bool} {c : ClockLabel m}
    (cut : LayeredGraphCut (clockGraph tests) c) (x : Fin m)
    (row : tests x = (false, true)) : localRead c x 5 1 = true := by
  apply local_positive (by simpa [row] using localRead_step cut x)
  have move := across_boundaries cut (q := 0) (by decide) (Fin.zero_le x.castSucc)
  have start : c 0 (encode 0) = true := cut.accepts _ (show !(encode 0 1) = true by decide)
  simp only [boundary_zero, start] at move
  exact le_antisymm (Bool.le_true _) (by simpa [localRead] using move)

theorem clock_negative {tests : Fin m → Bool × Bool} {c : ClockLabel m}
    (cut : LayeredGraphCut (clockGraph tests) c) (x : Fin m)
    (row : tests x = (true, false)) : localRead c x 5 1 = false := by
  apply local_negative (by simpa [row] using localRead_step cut x)
  have move := across_boundaries cut (q := 2) (by decide) (Fin.le_last x.succ)
  have finish : c (Fin.last (8 * m)) (encode 2) = false :=
    cut.rejects _ (show encode 2 1 = true by decide)
  simp only [boundary_last, finish] at move
  exact le_antisymm (by simpa [localRead] using move) (Bool.false_le _)

def compiledLabel (choose : Fin m → Bool) (t : Fin (8 * m + 1)) (w : LayeredWord 2) : Bool :=
  if h : t.val / 8 < m then
    paddedLabel (choose ⟨t.val / 8, h⟩) ⟨t.val % 8, by omega⟩ (decode w)
  else low (decode w)

theorem compiledLabel_window (choose : Fin m → Bool) (x : Fin m) (j : Fin 9)
    (w : LayeredWord 2) : compiledLabel choose (blockTime x j) w = paddedLabel (choose x) j (decode w) := by
  by_cases endOfBlock : j.val = 8
  · have phase : (blockTime x j).val % 8 = 0 := by
      change (8 * x.val + j.val) % 8 = 0
      omega
    unfold compiledLabel
    split <;> simp [paddedLabel, phase, endOfBlock]
  · have row : (blockTime x j).val / 8 = x.val := by
      change (8 * x.val + j.val) / 8 = x.val
      have bound := j.isLt
      omega
    have phase : (blockTime x j).val % 8 = j.val := by
      change (8 * x.val + j.val) % 8 = j.val
      have bound := j.isLt
      omega
    have bound : (blockTime x j).val / 8 < m := by rw [row]; exact x.isLt
    simp only [compiledLabel, dite_eq_left bound]
    have rowIndex : (⟨(blockTime x j).val / 8, bound⟩ : Fin m) = x := Fin.ext row
    have phaseIndex : (⟨(blockTime x j).val % 8, by omega⟩ : Fin 9) = j := Fin.ext phase
    rw [rowIndex, phaseIndex]

theorem low_decode (w : LayeredWord 2) : low (decode w) = !(w 1) := by
  cases h0 : w 0 <;> cases h1 : w 1 <;> simp [low, decode, h0, h1]

theorem compiledLabel_valid {tests : Fin m → Bool × Bool} (choose : Fin m → Bool)
    (correct : ∀ x, (if choose x then (tests x).2 else (tests x).1) = true) :
    LayeredGraphCut (clockGraph tests) (compiledLabel choose) := by
  constructor
  · intro w hw
    have start : !(w 1) = true := hw
    simpa [compiledLabel, paddedLabel, low_decode] using start
  · intro w hw
    have finish : w 1 = true := hw
    simp [compiledLabel, low_decode, finish]
  · intro i u v edge
    let x := addressBlock i
    let t := addressPhase i
    have equals : stepTime x t = i := Fin.ext (by
      change 8 * (i.val / 8) + i.val % 8 = i.val
      omega)
    have motion : paddedStep (tests x).1 (tests x).2 t (decode u) = decode v :=
      of_decide_eq_true edge
    rw [← equals, stepTime_castSucc, stepTime_succ, compiledLabel_window,
      compiledLabel_window, ← motion]
    exact paddedLabel_step _ _ _ (correct x) t (decode u)

def testsFromCertificates (positive negative : Fin m → Bool) (x : Fin m) : Bool × Bool :=
  (!(positive x), !(negative x))

def MonotoneInData (comparable : Fin m → Fin m → Prop) (c : ClockLabel m) : Prop :=
  ∀ ⦃x y⦄, comparable x y → ∀ j q, localRead c x j q ≤ localRead c y j q

/-- Coherent cuts monotone on aligned data ports correspond to monotone separators. -/
theorem clock_iff_separator (comparable : Fin m → Fin m → Prop)
    (positive negative : Fin m → Bool)
    (disjoint : ∀ x, positive x = true → negative x = false) :
    (∃ c, LayeredGraphCut (clockGraph (testsFromCertificates positive negative)) c ∧
      MonotoneInData comparable c) ↔
    (∃ f : Fin m → Bool, (∀ ⦃x y⦄, comparable x y → f x ≤ f y) ∧
      (∀ x, positive x = true → f x = true) ∧ (∀ x, negative x = true → f x = false)) := by
  constructor
  · rintro ⟨c, cut, mono⟩
    refine ⟨fun x => localRead c x 5 1, fun _ _ xy => mono xy 5 1, ?_, ?_⟩
    · intro x hp
      exact clock_positive cut x (by simp [testsFromCertificates, hp, disjoint x hp])
    · intro x hn
      have hp : positive x = false := by
        cases h : positive x
        · rfl
        · have clash := disjoint x h
          simp [hn] at clash
      exact clock_negative cut x (by simp [testsFromCertificates, hp, hn])
  · rintro ⟨f, mono, accept, reject⟩
    refine ⟨compiledLabel f, compiledLabel_valid f ?_, ?_⟩
    · intro x
      cases hf : f x
      · have hp : positive x = false := by
          cases hp : positive x
          · rfl
          · have clash := accept x hp
            simp [hf] at clash
        simp [testsFromCertificates, hp]
      · have hn : negative x = false := by
          cases hn : negative x
          · rfl
          · have clash := reject x hn
            simp [hf] at clash
        simp [testsFromCertificates, hn]
    · intro x y xy j q
      simp only [localRead, compiledLabel_window, decode_encode]
      exact paddedLabel_mono j q (mono xy)

theorem clock_has_ordinary_cut (positive negative : Fin m → Bool)
    (disjoint : ∀ x, positive x = true → negative x = false) :
    LayeredGraphCut (clockGraph (testsFromCertificates positive negative)) (compiledLabel positive) := by
  apply compiledLabel_valid
  intro x
  cases hp : positive x
  · simp [testsFromCertificates, hp]
  · simp [testsFromCertificates, hp, disjoint x hp]

/-- Lift a separator through data fields, or extract one at the projected block addresses. -/
theorem clock_iff_projected_separator {β : Type*} [Preorder β]
    (U V : β → Prop) (data : Fin m → β) (probe : β → Fin m)
    (comparable : Fin m → Fin m → Prop)
    (positive negative : Fin m → Bool)
    (disjoint : ∀ i, positive i = true → negative i = false)
    (dataMono : ∀ ⦃i j⦄, comparable i j → data i ≤ data j)
    (probeMono : ∀ ⦃x y⦄, x ≤ y → comparable (probe x) (probe y))
    (positiveSound : ∀ i, positive i = true → U (data i))
    (negativeSound : ∀ i, negative i = true → V (data i))
    (positiveBelow : ∀ x, U x → ∃ i, comparable i (probe x) ∧ positive i = true)
    (negativeAbove : ∀ x, V x → ∃ i, comparable (probe x) i ∧ negative i = true) :
    (∃ c, LayeredGraphCut (clockGraph (testsFromCertificates positive negative)) c ∧
      MonotoneInData comparable c) ↔
    (∃ f : β → Bool, Monotone f ∧
      (∀ x, U x → f x = true) ∧ (∀ x, V x → f x = false)) := by
  rw [clock_iff_separator comparable positive negative disjoint]
  constructor
  · rintro ⟨choose, mono, accept, reject⟩
    refine ⟨fun x => choose (probe x), fun _ _ xy => mono (probeMono xy), ?_, ?_⟩
    · intro x hx
      obtain ⟨i, below, cert⟩ := positiveBelow x hx
      have le := mono below
      rw [accept i cert] at le
      exact le_antisymm (Bool.le_true _) le
    · intro x hx
      obtain ⟨i, above, cert⟩ := negativeAbove x hx
      have le := mono above
      rw [reject i cert] at le
      exact le_antisymm le (Bool.false_le _)
  · rintro ⟨f, mono, accept, reject⟩
    exact ⟨fun i => f (data i), fun _ _ ij => mono (dataMono ij),
      fun i cert => accept _ (positiveSound i cert),
      fun i cert => reject _ (negativeSound i cert)⟩

def dualRails {ι : Type*} (x : ι → Bool) : (ι → Bool) × (ι → Bool) :=
  (x, fun i => !(x i))

theorem dualRails_le_iff {ι : Type*} {x y : ι → Bool} :
    dualRails x ≤ dualRails y ↔ x = y := by
  constructor
  · intro h
    funext i
    have first : x i ≤ y i := h.1 i
    have second : (!(x i)) ≤ (!(y i)) := h.2 i
    have impossible : ¬ (true : Bool) ≤ false := by decide
    cases hx : x i <;> cases hy : y i <;> simp_all
  · rintro rfl
    exact le_rfl

theorem dualRails_order_disjoint {ι : Type*} (U V : (ι → Bool) → Prop)
    (disjoint : ∀ x, U x → ¬ V x) {u v : ι → Bool} (hu : U u) (hv : V v) :
    ¬ dualRails u ≤ dualRails v := by
  intro h
  have same := dualRails_le_iff.mp h
  exact disjoint u hu (same.symm ▸ hv)

end PEqualNP.ResolutionCover.SliceComparator.OrderedCutMonotoneInterpolation
