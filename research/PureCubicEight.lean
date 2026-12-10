import Lean

namespace PEqualNP.Research.PureCubicEight

def step (e j : Bool) (x : Fin 8) : Fin 8 :=
  let upper := if e then min x.val 3 else x.val - 4
  Fin.ofNat 8 (2 * upper + j.toNat)

def upperBit (e a b : Bool) : Bool := (a && b) ^^ (e && (a ^^ b))

theorem step_bits :
    ∀ (e j : Bool) (x : Fin 8),
      let a := x.val.testBit 2
      let b := x.val.testBit 1
      let c := x.val.testBit 0
      (step e j x).val = 4 * (upperBit e a b).toNat + 2 * (upperBit e a c).toNat + j.toNat := by
  decide

theorem step_mono :
    ∀ (e j : Bool) (x y : Fin 8), x ≤ y → step e j x ≤ step e j y := by
  decide

def reflect (x : Fin 8) : Fin 8 := Fin.ofNat 8 (7 - x.val)

theorem reflect_step :
    ∀ (e j : Bool) (x : Fin 8), reflect (step e j (reflect x)) = step (!e) (!j) x := by
  decide

def sign (mode : Fin 4) (t : Nat) : Bool :=
  t.testBit 0 ^^ mode.val.testBit 1 ^^ mode.val.testBit 0

def offset (mode : Fin 4) (t : Nat) : Bool :=
  let alpha := mode.val.testBit 1
  let beta := mode.val.testBit 0
  let u := t.testBit 0
  true ^^ u ^^ (alpha && u) ^^ (alpha && beta)

def packet (mode : Fin 4) (colour : Bool) (x : Fin 8) : Fin 8 :=
  (List.range 4).foldl (fun state t => step (sign mode t) (offset mode t ^^ colour) state) x

/-- Both points encode the same rail. A neutral packet returns its first point. -/
def Stable (mode : Fin 4) (x y : Fin 8) : Prop :=
  packet mode false x = x ∧ packet mode false y = x ∧
    packet mode true x = y ∧ packet mode true y = y

instance (mode : Fin 4) (x y : Fin 8) : Decidable (Stable mode x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem prepare_pending : Stable 0 2 1 ∧ packet 0 false 0 = 2 ∧ packet 0 false 1 = 2 := by
  decide

theorem prepare_success : Stable 0 6 7 ∧ packet 0 false 7 = 6 := by
  decide

theorem test_rails :
    Stable 1 0 1 ∧ Stable 1 6 5 ∧ packet 1 false 2 = 2 ∧ packet 1 true 2 = 1 := by
  decide

theorem latch_rails :
    Stable 2 1 0 ∧ Stable 2 7 4 ∧ packet 2 false 0 = 1 ∧
    packet 2 false 2 = 7 ∧ packet 2 false 6 = 7 := by
  decide

theorem finish_rails :
    Stable 3 0 3 ∧ Stable 3 6 7 ∧ packet 3 false 1 = 0 ∧ packet 3 false 7 = 6 := by
  decide

def foldPackets (mode : Fin 4) (middle : List Bool) (x : Fin 8) : Fin 8 :=
  middle.foldl (fun state q => packet mode q state) x

def phase (mode : Fin 4) (middle : List Bool) (x : Fin 8) : Fin 8 :=
  packet mode false (foldPackets mode middle (packet mode false x))

private theorem stable_step {mode : Fin 4} {a b x : Fin 8}
    (rail : Stable mode a b) (hx : x = a ∨ x = b) (q : Bool) :
    packet mode q x = a ∨ packet mode q x = b := by
  rcases hx with rfl | rfl
  · cases q
    · exact Or.inl rail.1
    · exact Or.inr rail.2.2.1
  · cases q
    · exact Or.inl rail.2.1
    · exact Or.inr rail.2.2.2

private theorem stable_tail {mode : Fin 4} {a b x : Fin 8}
    (rail : Stable mode a b) (hx : x = a ∨ x = b) (middle : List Bool) :
    packet mode false (foldPackets mode middle x) = a := by
  induction middle generalizing x with
  | nil =>
    rcases hx with rfl | rfl
    · exact rail.1
    · exact rail.2.1
  | cons q rest ih => exact ih (stable_step rail hx q)

private theorem stable_phase {mode : Fin 4} {a b x : Fin 8}
    (rail : Stable mode a b) (entry : packet mode false x = a) (middle : List Bool) :
    phase mode middle x = a := by
  unfold phase
  rw [entry]
  exact stable_tail rail (Or.inl rfl) middle

theorem test_live (middle : List Bool) :
    phase 1 middle 2 = if middle.any id then 0 else 2 := by
  unfold phase
  rw [test_rails.2.2.1]
  induction middle with
  | nil => exact test_rails.2.2.1
  | cons q rest ih =>
    cases q
    · change packet 1 false (foldPackets 1 rest (packet 1 false 2)) =
        if rest.any id then 0 else 2
      rw [test_rails.2.2.1]
      exact ih
    · change packet 1 false (foldPackets 1 rest (packet 1 true 2)) = 0
      rw [test_rails.2.2.2]
      exact stable_tail test_rails.1 (Or.inr rfl) rest

def candidate (middle : List Bool) (x : Fin 8) : Fin 8 :=
  phase 3 middle (phase 2 middle (phase 1 middle (phase 0 middle x)))

theorem candidate_pending (middle : List Bool) :
    candidate middle 0 = if middle.any id then 0 else 6 := by
  unfold candidate
  rw [stable_phase prepare_pending.1 prepare_pending.2.1, test_live]
  cases h : middle.any id
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [stable_phase latch_rails.2.1 latch_rails.2.2.2.1]
    exact stable_phase finish_rails.2.1 finish_rails.2.2.2 middle
  · simp only [↓reduceIte]
    rw [stable_phase latch_rails.1 latch_rails.2.2.1]
    exact stable_phase finish_rails.1 finish_rails.2.2.1 middle

theorem candidate_success (middle : List Bool) : candidate middle 6 = 6 := by
  unfold candidate
  rw [stable_phase prepare_success.1 prepare_success.1.1,
      stable_phase test_rails.2.1 test_rails.2.1.1,
      stable_phase latch_rails.2.1 latch_rails.2.2.2.2]
  exact stable_phase finish_rails.2.1 finish_rails.2.2.2 middle

theorem candidate_aliases (middle : List Bool) :
    candidate middle 1 = candidate middle 0 ∧ candidate middle 7 = candidate middle 6 := by
  unfold candidate
  rw [stable_phase prepare_pending.1 prepare_pending.2.2,
      stable_phase prepare_pending.1 prepare_pending.2.1,
      stable_phase prepare_success.1 prepare_success.2,
      stable_phase prepare_success.1 prepare_success.1.1]
  exact ⟨rfl, rfl⟩

def scanPass (candidates : List (List Bool)) (x : Fin 8) : Fin 8 :=
  candidates.foldl (fun state middle => candidate middle state) x

def succeeds (candidates : List (List Bool)) : Bool :=
  candidates.any (fun middle => !(middle.any id))

theorem pass_success (candidates : List (List Bool)) : scanPass candidates 6 = 6 := by
  induction candidates with
  | nil => rfl
  | cons middle rest ih =>
    change scanPass rest (candidate middle 6) = 6
    rw [candidate_success]
    exact ih

theorem pass_pending (candidates : List (List Bool)) :
    scanPass candidates 0 = if succeeds candidates then 6 else 0 := by
  induction candidates with
  | nil => rfl
  | cons middle rest ih =>
    change scanPass rest (candidate middle 0) =
      if !(middle.any id) || succeeds rest then 6 else 0
    rw [candidate_pending]
    cases middle.any id
    · exact pass_success rest
    · exact ih

theorem pass_aliases (first : List Bool) (rest : List (List Bool)) :
    scanPass (first :: rest) 1 = scanPass (first :: rest) 0 ∧
    scanPass (first :: rest) 7 = scanPass (first :: rest) 6 := by
  change scanPass rest (candidate first 1) = scanPass rest (candidate first 0) ∧
    scanPass rest (candidate first 7) = scanPass rest (candidate first 6)
  rw [(candidate_aliases first).1, (candidate_aliases first).2]
  exact ⟨rfl, rfl⟩

def reflectedPass (candidates : List (List Bool)) (x : Fin 8) : Fin 8 :=
  reflect (scanPass candidates (reflect x))

theorem reflected_probe (first : List Bool) (rest : List (List Bool)) :
    reflectedPass (first :: rest) 6 = if succeeds (first :: rest) then 1 else 7 := by
  unfold reflectedPass
  change reflect (scanPass (first :: rest) 1) = _
  rw [(pass_aliases first rest).1, pass_pending]
  cases succeeds (first :: rest) <;> rfl

theorem safe_start (first : List Bool) (rest : List (List Bool)) :
    reflectedPass (first :: rest) (scanPass (first :: rest) 0) = 1 := by
  rw [pass_pending]
  cases yes : succeeds (first :: rest)
  · change reflect (scanPass (first :: rest) 7) = 1
    rw [(pass_aliases first rest).2, pass_success]
    rfl
  · change reflectedPass (first :: rest) 6 = 1
    rw [reflected_probe, yes]
    rfl

theorem prepare_entry :
    ∀ x : Fin 8, packet 0 false x = if 5 ≤ x.val then 6 else 2 := by
  decide

private theorem prepare_phase (middle : List Bool) (x : Fin 8) :
    phase 0 middle x = if 5 ≤ x.val then 6 else 2 := by
  by_cases high : 5 ≤ x.val
  · rw [ite_eq_left high]
    exact stable_phase prepare_success.1 (by rw [prepare_entry, ite_eq_left high]) middle
  · rw [ite_eq_right high]
    exact stable_phase prepare_pending.1 (by rw [prepare_entry, ite_eq_right high]) middle

private theorem candidate_split (middle : List Bool) (x : Fin 8) :
    candidate middle x = candidate middle (if 5 ≤ x.val then 6 else 0) := by
  by_cases high : 5 ≤ x.val
  · rw [ite_eq_left high]
    unfold candidate
    rw [prepare_phase middle x, ite_eq_left high,
      stable_phase prepare_success.1 prepare_success.1.1]
  · rw [ite_eq_right high]
    unfold candidate
    rw [prepare_phase middle x, ite_eq_right high,
      stable_phase prepare_pending.1 prepare_pending.2.1]

theorem full_pass_table (first : List Bool) (rest : List (List Bool)) (x : Fin 8) :
    scanPass (first :: rest) x = if 5 ≤ x.val then 6
      else if succeeds (first :: rest) then 6 else 0 := by
  change scanPass rest (candidate first x) = _
  rw [candidate_split]
  by_cases high : 5 ≤ x.val
  · simp only [ite_eq_left high, candidate_success, pass_success]
  · simp only [ite_eq_right high]
    exact pass_pending (first :: rest)

def twoPass (candidates : List (List Bool)) (x : Fin 8) : Fin 8 :=
  reflectedPass candidates (scanPass candidates x)

theorem two_pass_table (first : List Bool) (rest : List (List Bool)) (x : Fin 8) :
    twoPass (first :: rest) x =
      if succeeds (first :: rest) then 1 else if 5 ≤ x.val then 7 else 1 := by
  by_cases high : 5 ≤ x.val
  · unfold twoPass
    rw [full_pass_table, ite_eq_left high, reflected_probe, ite_eq_left high]
  · unfold twoPass
    rw [full_pass_table]
    simp only [ite_eq_right high, ite_self]
    rw [← pass_pending, safe_start]

def rank (f : Fin 8 → Fin 8) : Nat :=
  ((List.finRange 8).map f).eraseDups.length

theorem letter_rank : ∀ (e j : Bool), rank (step e j) = 4 := by
  decide

theorem full_pass_rank (first : List Bool) (rest : List (List Bool)) :
    rank (scanPass (first :: rest)) = if succeeds (first :: rest) then 1 else 2 := by
  have table : scanPass (first :: rest) = fun x =>
      if 5 ≤ x.val then 6 else if succeeds (first :: rest) then 6 else 0 :=
    funext (full_pass_table first rest)
  rw [table]
  generalize succeeds (first :: rest) = yes
  cases yes <;> decide

theorem two_pass_rank (first : List Bool) (rest : List (List Bool)) :
    rank (twoPass (first :: rest)) = if succeeds (first :: rest) then 1 else 2 := by
  have table : twoPass (first :: rest) = fun x =>
      if succeeds (first :: rest) then 1 else if 5 ≤ x.val then 7 else 1 :=
    funext (two_pass_table first rest)
  rw [table]
  generalize succeeds (first :: rest) = yes
  cases yes <;> decide

end PEqualNP.Research.PureCubicEight

#print axioms PEqualNP.Research.PureCubicEight.step_bits
#print axioms PEqualNP.Research.PureCubicEight.step_mono
#print axioms PEqualNP.Research.PureCubicEight.reflect_step
#print axioms PEqualNP.Research.PureCubicEight.prepare_pending
#print axioms PEqualNP.Research.PureCubicEight.prepare_success
#print axioms PEqualNP.Research.PureCubicEight.test_rails
#print axioms PEqualNP.Research.PureCubicEight.latch_rails
#print axioms PEqualNP.Research.PureCubicEight.finish_rails
#print axioms PEqualNP.Research.PureCubicEight.candidate_pending
#print axioms PEqualNP.Research.PureCubicEight.candidate_success
#print axioms PEqualNP.Research.PureCubicEight.pass_pending
#print axioms PEqualNP.Research.PureCubicEight.reflected_probe
#print axioms PEqualNP.Research.PureCubicEight.safe_start
#print axioms PEqualNP.Research.PureCubicEight.full_pass_table
#print axioms PEqualNP.Research.PureCubicEight.two_pass_table
#print axioms PEqualNP.Research.PureCubicEight.letter_rank
#print axioms PEqualNP.Research.PureCubicEight.full_pass_rank
#print axioms PEqualNP.Research.PureCubicEight.two_pass_rank
