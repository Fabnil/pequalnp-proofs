import Mathlib

namespace PEqualNP.Research.CubicFourFibrePackets

def upper (e : Bool) (x : Fin 8) : Fin 4 :=
  if e then (![0, 0, 0, 0, 1, 2, 2, 3] : Fin 8 → Fin 4) x
  else (![0, 1, 1, 2, 3, 3, 3, 3] : Fin 8 → Fin 4) x

def step (e j : Bool) (x : Fin 8) : Fin 8 :=
  Fin.ofNat 8 (2 * (upper e x).val + j.toNat)

def reflect (x : Fin 8) : Fin 8 := Fin.ofNat 8 (7 - x.val)

def high (e a b c : Bool) : Bool :=
  (b && c) ^^ a ^^ (a && b && c) ^^ (e && ((b && c) ^^ a ^^ (a && c) ^^ (a && b)))

def low (e a b c : Bool) : Bool :=
  a ^^ b ^^ c ^^ (a && c) ^^ (a && b) ^^ (e && (b ^^ c))

theorem step_bits : ∀ (e j : Bool) (x : Fin 8),
    let a := x.val.testBit 2
    let b := x.val.testBit 1
    let c := x.val.testBit 0
    (step e j x).val = 4 * (high e a b c).toNat + 2 * (low e a b c).toNat + j.toNat := by
  decide

theorem step_mono : ∀ (e j : Bool) (x y : Fin 8), x ≤ y → step e j x ≤ step e j y := by
  decide

theorem step_fibre_bound : ∀ (e j : Bool) (y : Fin 8),
    (Finset.univ.filter (fun x => step e j x = y)).card ≤ 4 := by
  decide

theorem reflect_step :
    ∀ (e j : Bool) (x : Fin 8), reflect (step e j (reflect x)) = step (!e) (!j) x := by
  decide

def offset (mode : Fin 4) (t : ℕ) : Bool :=
  ((![14, 9, 5, 11] : Fin 4 → ℕ) mode).testBit t

def offsetFormula (a b u v : Bool) : Bool :=
  u ^^ v ^^ (u && v) ^^ b ^^ (u && v && b) ^^ a ^^ (v && a) ^^
    (u && v && a) ^^ (b && a) ^^ (u && b && a) ^^ (v && b && a)

theorem offset_bits : ∀ (mode t : Fin 4),
    offset mode t.val =
      offsetFormula (mode.val.testBit 1) (mode.val.testBit 0) (t.val.testBit 0) (t.val.testBit 1) := by
  decide

def packet (mode : Fin 4) (colour : Bool) (x : Fin 8) : Fin 8 :=
  (List.range 4).foldl
    (fun y t => step (t.testBit 0 ^^ t.testBit 1) (offset mode t ^^ colour) y) x

def foldPackets (mode : Fin 4) (middle : List Bool) (x : Fin 8) : Fin 8 :=
  middle.foldl (fun y colour => packet mode colour y) x

def phase (mode : Fin 4) (middle : List Bool) (x : Fin 8) : Fin 8 :=
  packet mode false (foldPackets mode middle (packet mode false x))

private theorem fold_invariant {P : Fin 8 → Prop} {mode : Fin 4}
    (preserve : ∀ x q, P x → P (packet mode q x))
    (middle : List Bool) (x : Fin 8) (hx : P x) :
    P (foldPackets mode middle x) := by
  induction middle generalizing x with
  | nil => exact hx
  | cons q rest ih => exact ih (packet mode q x) (preserve x q hx)

private theorem phase_invariant {P : Fin 8 → Prop} {mode : Fin 4} {x y : Fin 8}
    (enter : P (packet mode false x))
    (preserve : ∀ x q, P x → P (packet mode q x))
    (leave : ∀ x, P x → packet mode false x = y)
    (middle : List Bool) : phase mode middle x = y := by
  exact leave _ (fold_invariant preserve middle _ enter)

theorem prepare_pending (x : Fin 8) (hx : x.val < 4) (middle : List Bool) :
    phase 0 middle x = 3 := by
  have enter : ∀ x : Fin 8, x.val < 4 → (packet 0 false x).val < 4 := by decide
  apply phase_invariant (P := fun y => y.val < 4) (enter x hx)
  · decide
  · decide

theorem prepare_success (x : Fin 8) (hx : 4 ≤ x.val) (middle : List Bool) :
    phase 0 middle x = 7 := by
  have enter : ∀ x : Fin 8, 4 ≤ x.val → 4 ≤ (packet 0 false x).val := by decide
  apply phase_invariant (P := fun y => 4 ≤ y.val) (enter x hx)
  · decide
  · decide

theorem test_pending (middle : List Bool) :
    phase 1 middle 3 = if middle.any id then 1 else 3 := by
  have zero : packet 1 false 3 = 3 := by decide
  have one : packet 1 true 3 = 2 := by decide
  have closed : ∀ (x : Fin 8) (q : Bool), x.val ≤ 2 → (packet 1 q x).val ≤ 2 := by decide
  have reject : ∀ x : Fin 8, x.val ≤ 2 → packet 1 false x = 1 := by decide
  unfold phase
  rw [zero]
  induction middle with
  | nil => exact zero
  | cons q rest ih =>
    cases q
    · change packet 1 false (foldPackets 1 rest (packet 1 false 3)) =
        if rest.any id then 1 else 3
      simpa only [zero] using ih
    · change packet 1 false (foldPackets 1 rest (packet 1 true 3)) = 1
      rw [one]
      exact reject _ (fold_invariant closed rest 2 (by decide))

theorem test_success (middle : List Bool) : phase 1 middle 7 = 7 := by
  apply phase_invariant (P := fun x => 4 ≤ x.val)
  · decide
  · decide
  · decide

theorem latch_reject (middle : List Bool) : phase 2 middle 1 = 2 := by
  apply phase_invariant (P := fun x => x.val ≤ 2)
  · decide
  · decide
  · decide

theorem latch_accept (x : Fin 8) (hx : 3 ≤ x.val) (middle : List Bool) :
    phase 2 middle x = 6 := by
  have enter : ∀ x : Fin 8, 3 ≤ x.val → 4 ≤ (packet 2 false x).val := by decide
  apply phase_invariant (P := fun y => 4 ≤ y.val) (enter x hx)
  · decide
  · decide

theorem finish_reject (middle : List Bool) : phase 3 middle 2 = 1 := by
  apply phase_invariant (P := fun x => x.val ≤ 2)
  · decide
  · decide
  · decide

theorem finish_accept (middle : List Bool) : phase 3 middle 6 = 7 := by
  apply phase_invariant (P := fun x => 4 ≤ x.val)
  · decide
  · decide
  · decide

def candidate (middle : List Bool) (x : Fin 8) : Fin 8 :=
  phase 3 middle (phase 2 middle (phase 1 middle (phase 0 middle x)))

theorem candidate_pending (middle : List Bool) (x : Fin 8) (hx : x.val < 4) :
    candidate middle x = if middle.any id then 1 else 7 := by
  unfold candidate
  rw [prepare_pending x hx, test_pending]
  cases hb : middle.any id
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [latch_accept 3 (by decide), finish_accept]
  · simp only [↓reduceIte]
    rw [latch_reject, finish_reject]

theorem candidate_success (middle : List Bool) (x : Fin 8) (hx : 4 ≤ x.val) :
    candidate middle x = 7 := by
  unfold candidate
  rw [prepare_success x hx, test_success, latch_accept 7 (by decide), finish_accept]

def scan (candidates : List (List Bool)) (x : Fin 8) : Fin 8 :=
  candidates.foldl (fun y middle => candidate middle y) x

def succeeds (candidates : List (List Bool)) : Bool :=
  candidates.any (fun middle => !(middle.any id))

theorem scan_success (candidates : List (List Bool)) : scan candidates 7 = 7 := by
  induction candidates with
  | nil => rfl
  | cons middle rest ih =>
    change scan rest (candidate middle 7) = 7
    rw [candidate_success middle 7 (by decide), ih]

theorem scan_pending (candidates : List (List Bool)) :
    scan candidates 1 = if succeeds candidates then 7 else 1 := by
  induction candidates with
  | nil => rfl
  | cons middle rest ih =>
    change scan rest (candidate middle 1) = if !(middle.any id) || succeeds rest then 7 else 1
    rw [candidate_pending middle 1 (by decide)]
    cases middle.any id
    · exact scan_success rest
    · exact ih

private theorem scan_alias_low (first : List Bool) (rest : List (List Bool))
    (x : Fin 8) (hx : x.val < 4) :
    scan (first :: rest) x = scan (first :: rest) 1 := by
  simp only [scan, List.foldl_cons, candidate_pending first x hx,
    candidate_pending first 1 (by decide)]

private theorem scan_alias_high (first : List Bool) (rest : List (List Bool))
    (x : Fin 8) (hx : 4 ≤ x.val) :
    scan (first :: rest) x = 7 := by
  change scan rest (candidate first x) = 7
  exact (congrArg (scan rest) (candidate_success first x hx)).trans (scan_success rest)

def suffix (candidates : List (List Bool)) (x : Fin 8) : Fin 8 :=
  reflect (scan candidates (reflect x))

/-- Positive words visit probe 7. Negative words take the probe's suffix
to the unique taboo 6. The actual start 1 always finishes at 0. -/
theorem probe_outcomes (first : List Bool) (rest : List (List Bool)) :
    let cs := first :: rest
    scan cs 1 = (if succeeds cs then 7 else 1) ∧
    suffix cs (scan cs 1) = 0 ∧
    suffix cs 7 = (if succeeds cs then 0 else 6) := by
  dsimp only
  have pending := scan_pending (first :: rest)
  have fromZero := scan_alias_low first rest 0 (by decide)
  have fromSix := scan_alias_high first rest 6 (by decide)
  refine ⟨pending, ?_, ?_⟩
  · cases hit : succeeds (first :: rest)
    · have last : scan (first :: rest) 1 = 1 := by simpa [hit] using pending
      rw [last]
      unfold suffix
      rw [show reflect 1 = 6 by decide, fromSix]
      decide
    · have last : scan (first :: rest) 1 = 7 := by simpa [hit] using pending
      rw [last]
      unfold suffix
      rw [show reflect 7 = 0 by decide, fromZero, last]
      decide
  · unfold suffix
    rw [show reflect 7 = 0 by decide, fromZero, pending]
    cases succeeds (first :: rest) <;> decide

end PEqualNP.Research.CubicFourFibrePackets

#print axioms PEqualNP.Research.CubicFourFibrePackets.step_bits
#print axioms PEqualNP.Research.CubicFourFibrePackets.step_mono
#print axioms PEqualNP.Research.CubicFourFibrePackets.step_fibre_bound
#print axioms PEqualNP.Research.CubicFourFibrePackets.reflect_step
#print axioms PEqualNP.Research.CubicFourFibrePackets.offset_bits
#print axioms PEqualNP.Research.CubicFourFibrePackets.probe_outcomes
