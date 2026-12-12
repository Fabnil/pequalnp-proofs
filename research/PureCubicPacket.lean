import Lean

namespace PureCubicPacket

def step (sign scalar : Bool) (x : Fin 128) : Fin 128 :=
  let control := x.val / 64
  let upper := if x.val.testBit 5 = sign then 32 * control + x.val % 32
    else 32 * (!sign).toNat + 31 * control
  Fin.ofNat 128 (2 * upper + scalar.toNat)

inductive Mode
  | prep | scan | latch | finish
  deriving DecidableEq

def sign (t : Nat) : Bool := t.testBit 2 ^^ t.testBit 3

def base : Mode → Nat → Bool
  | .prep, t => t.testBit 1
  | .scan, t => t.testBit 3
  | .latch, t => t.testBit 0 ^^ t.testBit 1 ^^ t.testBit 2
  | .finish, t => t.testBit 0 ^^ t.testBit 2 ^^ t.testBit 3

def packet (mode : Mode) (colour : Bool) (x : Fin 128) : Fin 128 :=
  (List.range 32).foldl (fun state t ↦ step (sign t) (base mode t ^^ colour) state) x

def row (mode : Mode) (x a b : Fin 128) : Prop :=
  packet mode false x = a ∧ packet mode true x = b

def stable (mode : Mode) (a b : Fin 128) : Prop :=
  row mode a a b ∧ row mode b a b

instance (mode : Mode) (x a b : Fin 128) : Decidable (row mode x a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (mode : Mode) (a b : Fin 128) : Decidable (stable mode a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem prepTable :
    row .prep 69 67 76 ∧ row .prep 5 19 64 ∧
    row .prep 122 67 76 ∧ row .prep 58 19 64 ∧
    stable .prep 67 76 ∧ stable .prep 19 64 := by
  decide +kernel

theorem scanTable :
    row .scan 67 67 126 ∧ row .scan 19 31 64 ∧
    stable .scan 79 126 ∧ stable .scan 31 64 := by
  decide +kernel

theorem latchTable :
    packet .latch false 79 = 73 ∧ packet .latch false 67 = 9 ∧
    packet .latch false 31 = 9 ∧
    stable .latch 73 70 ∧ stable .latch 9 22 := by
  decide +kernel

theorem finishTable :
    packet .finish false 73 = 69 ∧ packet .finish false 9 = 5 ∧
    stable .finish 69 74 ∧ stable .finish 5 26 := by
  decide +kernel

def selector (alpha beta : Bool) (t : Nat) : Bool :=
  t.testBit 1 ^^ (beta && (t.testBit 1 ^^ t.testBit 3)) ^^
    (alpha && (t.testBit 0 ^^ t.testBit 2))

theorem selectorTable :
    ∀ (t : Fin 32), selector false false t = base .prep t ∧
      selector false true t = base .scan t ∧
      selector true false t = base .latch t ∧
      selector true true t = base .finish t := by
  decide +kernel

def foldPackets (mode : Mode) (colours : List Bool) (state : Fin 128) : Fin 128 :=
  colours.foldl (fun point q => packet mode q point) state

def phasePackets (mode : Mode) (middle : List Bool) (state : Fin 128) : Fin 128 :=
  packet mode false (foldPackets mode middle (packet mode false state))

private theorem stableStep {mode : Mode} {a b state : Fin 128}
    (h : stable mode a b) (hs : state = a ∨ state = b) (q : Bool) :
    packet mode q state = a ∨ packet mode q state = b := by
  obtain ⟨⟨aa, ab⟩, ⟨ba, bb⟩⟩ := h
  rcases hs with rfl | rfl
  · cases q
    · exact Or.inl aa
    · exact Or.inr ab
  · cases q
    · exact Or.inl ba
    · exact Or.inr bb

private theorem stableFold {mode : Mode} {a b state : Fin 128} (h : stable mode a b)
    (hs : state = a ∨ state = b) (colours : List Bool) :
    foldPackets mode colours state = a ∨ foldPackets mode colours state = b := by
  induction colours generalizing state with
  | nil => exact hs
  | cons q qs ih => exact ih (stableStep h hs q)

private theorem stableTail {mode : Mode} {a b state : Fin 128} (h : stable mode a b)
    (hs : state = a ∨ state = b) (middle : List Bool) :
    packet mode false (foldPackets mode middle state) = a := by
  rcases stableFold h hs middle with ha | hb
  · rw [ha]
    exact h.1.1
  · rw [hb]
    exact h.2.1

private theorem stablePhase {mode : Mode} {a b state : Fin 128}
    (h : stable mode a b) (hstart : packet mode false state = a) (middle : List Bool) :
    phasePackets mode middle state = a := by
  unfold phasePackets
  rw [hstart]
  exact stableTail h (Or.inl rfl) middle

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liveScan (middle : List Bool) :
    phasePackets .scan middle 67 = if middle.any id then 79 else 67 := by
  unfold phasePackets
  rw [scanTable.1.1]
  induction middle with
  | nil => exact scanTable.1.1
  | cons q qs ih =>
    cases q
    · change packet .scan false (foldPackets .scan qs (packet .scan false 67)) =
        (if qs.any id then 79 else 67)
      rw [scanTable.1.1]
      exact ih
    · change packet .scan false (foldPackets .scan qs (packet .scan true 67)) = 79
      rw [scanTable.1.2]
      exact stableTail scanTable.2.2.1 (Or.inr rfl) qs

def candidate (middle : List Bool) (state : Fin 128) : Fin 128 :=
  phasePackets .finish middle
    (phasePackets .latch middle (phasePackets .scan middle (phasePackets .prep middle state)))

theorem candidateFromPending (middle : List Bool) :
    candidate middle 69 = if middle.any id then 69 else 5 := by
  unfold candidate
  rw [stablePhase prepTable.2.2.2.2.1 prepTable.1.1, liveScan]
  cases h : middle.any id
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [stablePhase latchTable.2.2.2.2 latchTable.2.1]
    exact stablePhase finishTable.2.2.2 finishTable.2.1 middle
  · simp only [↓reduceIte]
    rw [stablePhase latchTable.2.2.2.1 latchTable.1]
    exact stablePhase finishTable.2.2.1 finishTable.1 middle

theorem candidateFromSuccess (middle : List Bool) : candidate middle 5 = 5 := by
  unfold candidate
  rw [stablePhase prepTable.2.2.2.2.2 prepTable.2.1.1,
      stablePhase scanTable.2.2.2 scanTable.2.1.1,
      stablePhase latchTable.2.2.2.2 latchTable.2.2.1]
  exact stablePhase finishTable.2.2.2 finishTable.2.1 middle

def scanPass (candidates : List (List Bool)) (state : Fin 128) : Fin 128 :=
  candidates.foldl (fun x middle => candidate middle x) state

def successful (candidates : List (List Bool)) : Bool :=
  candidates.any (fun middle => !(middle.any id))

theorem passFromSuccess (candidates : List (List Bool)) : scanPass candidates 5 = 5 := by
  induction candidates with
  | nil => rfl
  | cons middle rest ih =>
    change scanPass rest (candidate middle 5) = 5
    rw [candidateFromSuccess]
    exact ih

theorem passFromPending (candidates : List (List Bool)) :
    scanPass candidates 69 = if successful candidates then 5 else 69 := by
  induction candidates with
  | nil => rfl
  | cons middle rest ih =>
    change scanPass rest (candidate middle 69) =
      (if !(middle.any id) || successful rest then 5 else 69)
    rw [candidateFromPending]
    cases middle.any id
    · exact passFromSuccess rest
    · exact ih

theorem candidateAliases (middle : List Bool) :
    candidate middle 122 = candidate middle 69 ∧ candidate middle 58 = candidate middle 5 := by
  unfold candidate
  rw [stablePhase prepTable.2.2.2.2.1 prepTable.2.2.1.1,
      stablePhase prepTable.2.2.2.2.1 prepTable.1.1,
      stablePhase prepTable.2.2.2.2.2 prepTable.2.2.2.1.1,
      stablePhase prepTable.2.2.2.2.2 prepTable.2.1.1]
  exact ⟨rfl, rfl⟩

theorem nonemptyPassAliases (middle : List Bool) (rest : List (List Bool)) :
    scanPass (middle :: rest) 122 = scanPass (middle :: rest) 69 ∧
    scanPass (middle :: rest) 58 = scanPass (middle :: rest) 5 := by
  change scanPass rest (candidate middle 122) = scanPass rest (candidate middle 69) ∧
    scanPass rest (candidate middle 58) = scanPass rest (candidate middle 5)
  rw [candidateAliases middle |>.1, candidateAliases middle |>.2]
  exact ⟨rfl, rfl⟩

def reflect (x : Fin 128) : Fin 128 := Fin.ofNat 128 (127 - x.val)

def reflectedPass (candidates : List (List Bool)) (state : Fin 128) : Fin 128 :=
  reflect (scanPass candidates (reflect state))

theorem reflectedProbe (first : List Bool) (rest : List (List Bool)) :
    reflectedPass (first :: rest) 5 =
      if successful (first :: rest) then 122 else 58 := by
  unfold reflectedPass
  change reflect (scanPass (first :: rest) 122) = _
  rw [nonemptyPassAliases first rest |>.1, passFromPending]
  cases successful (first :: rest) <;> rfl

theorem safeStart (first : List Bool) (rest : List (List Bool)) :
    reflectedPass (first :: rest) (scanPass (first :: rest) 69) = 122 := by
  rw [passFromPending]
  cases h : successful (first :: rest)
  · change reflect (scanPass (first :: rest) 58) = 122
    rw [nonemptyPassAliases first rest |>.2, passFromSuccess]
    rfl
  · change reflectedPass (first :: rest) 5 = 122
    rw [reflectedProbe, h]
    rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reflectStep :
    ∀ e j x, reflect (step e j (reflect x)) = step (!e) (!j) x := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem adjacentStep :
    ∀ (e j : Bool) (x : Fin 127),
      step e j (Fin.ofNat 128 x.val) ≤ step e j (Fin.ofNat 128 (x.val + 1)) := by
  decide +kernel

end PureCubicPacket

#print axioms PureCubicPacket.prepTable
#print axioms PureCubicPacket.scanTable
#print axioms PureCubicPacket.latchTable
#print axioms PureCubicPacket.finishTable
#print axioms PureCubicPacket.selectorTable
#print axioms PureCubicPacket.candidateFromPending
#print axioms PureCubicPacket.candidateFromSuccess
#print axioms PureCubicPacket.passFromPending
#print axioms PureCubicPacket.reflectedProbe
#print axioms PureCubicPacket.safeStart
#print axioms PureCubicPacket.reflectStep
#print axioms PureCubicPacket.adjacentStep
