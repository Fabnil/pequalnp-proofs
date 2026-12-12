import Mathlib

namespace PEqualNP.Research.TernaryQuarticForcedSat

structure RawState where
  high : Bool
  found : Bool
  latch : Bool
  scratch : Bool
  deriving DecidableEq

def code (state : RawState) : ℕ :=
  8 * state.high.toNat + 4 * state.found.toNat + 2 * state.latch.toNat + state.scratch.toNat

def step (bridge commit check fresh : Bool) (state : RawState) : RawState :=
  if commit then
    if bridge then ⟨state.high || state.found, false, false, fresh⟩
    else ⟨state.high, state.found || state.latch, false, fresh⟩
  else
    ⟨state.high, state.found,
      if check then state.latch && state.scratch else state.latch || state.scratch, fresh⟩

def bit (value : Bool) : ZMod 3 :=
  if value then 1 else 0

def orPolynomial (left right : ZMod 3) : ZMod 3 :=
  left + right - left * right

theorem phasePolynomial (bridge commit check fresh : Bool) (state : RawState) :
    let d := bit bridge
    let a := bit commit
    let b := bit check
    let h := bit state.high
    let g := bit state.found
    let u := bit state.latch
    let v := bit state.scratch
    let output := step bridge commit check fresh state
    bit output.high = h + a * d * g * (1 - h) ∧
      bit output.found = (1 - a) * g + a * (1 - d) * orPolynomial g u ∧
      bit output.latch = (1 - a) * ((1 - b) * orPolynomial u v + b * u * v) ∧
      bit output.scratch = bit fresh := by
  rcases state with ⟨h, g, u, v⟩
  cases bridge <;> cases commit <;> cases check <;> cases fresh <;> cases h <;> cases g <;>
    cases u <;> cases v <;> decide

theorem challengePolynomial : ∀ residual : ZMod 3,
    1 - residual ^ 2 = bit (decide (residual = 0)) := by
  decide

private theorem stepScratch (bridge commit check fresh : Bool) (state : RawState) :
    code (step bridge commit check fresh state) =
      code (step bridge commit check false state) + fresh.toNat := by
  cases commit <;> cases bridge <;> simp [step, code]

set_option maxHeartbeats 1500000 in
private theorem stepOrderedFixedScratch (bridge commit check : Bool) (left right : RawState) :
    code left ≤ code right →
      code (step bridge commit check false left) ≤ code (step bridge commit check false right) := by
  rcases left with ⟨h₁, g₁, u₁, v₁⟩
  rcases right with ⟨h₂, g₂, u₂, v₂⟩
  cases commit with
  | false =>
    have ignoreBridge (state : RawState) :
        step bridge false check false state = step false false check false state := rfl
    simp only [ignoreBridge]
    cases check <;> cases h₁ <;> cases g₁ <;> cases u₁ <;> cases v₁ <;>
      cases h₂ <;> cases g₂ <;> cases u₂ <;> cases v₂ <;> decide
  | true =>
    have ignoreCheck (state : RawState) :
        step bridge true check false state = step bridge true false false state := rfl
    simp only [ignoreCheck]
    cases bridge <;> cases h₁ <;> cases g₁ <;> cases u₁ <;> cases v₁ <;>
      cases h₂ <;> cases g₂ <;> cases u₂ <;> cases v₂ <;> decide

theorem stepOrdered (bridge commit check fresh : Bool) (left right : RawState)
    (ordered : code left ≤ code right) :
    code (step bridge commit check fresh left) ≤ code (step bridge commit check fresh right) := by
  rw [stepScratch bridge commit check fresh left, stepScratch bridge commit check fresh right]
  exact Nat.add_le_add_right (stepOrderedFixedScratch bridge commit check left right ordered) _

def phase (bridge commit check : Bool) : List Bool → RawState → RawState
  | [], state => state
  | fresh :: rest, state => phase bridge commit check rest (step bridge commit check fresh state)

def challengeWord (middle : List Bool) : List Bool :=
  true :: (middle ++ [true])

theorem prepareReady (bridge h g v : Bool) (rest : List Bool) :
    phase bridge false false (rest ++ [true]) ⟨h, g, true, v⟩ = ⟨h, g, true, true⟩ := by
  induction rest generalizing v with
  | nil => simp [phase, step]
  | cons fresh rest ih => simp [phase, step, ih]

theorem prepareExact (bridge : Bool) (state : RawState) (middle : List Bool) :
    phase bridge false false (challengeWord middle) state = ⟨state.high, state.found, true, true⟩ := by
  cases middle with
  | nil => simp [challengeWord, phase, step]
  | cons fresh rest => simp [challengeWord, phase, step, prepareReady]

theorem checkSuffix (bridge h g u v : Bool) (rest : List Bool) :
    phase bridge false true (rest ++ [true]) ⟨h, g, u, v⟩ =
      ⟨h, g, (u && v) && rest.all id, true⟩ := by
  induction rest generalizing u v with
  | nil => simp [phase, step]
  | cons fresh rest ih => simp [phase, step, ih, Bool.and_assoc]

theorem checkExact (bridge h g : Bool) (middle : List Bool) :
    phase bridge false true (challengeWord middle) ⟨h, g, true, true⟩ =
      ⟨h, g, middle.all id, true⟩ := by
  simpa [challengeWord] using checkSuffix bridge h g true true (true :: middle)

theorem commitSuffix (bridge check h g u v : Bool) (rest : List Bool) :
    phase bridge true check (rest ++ [true]) ⟨h, g, u, v⟩ =
      if bridge then ⟨h || g, false, false, true⟩ else ⟨h, g || u, false, true⟩ := by
  induction rest generalizing h g u v with
  | nil => cases bridge <;> simp [phase, step]
  | cons fresh rest ih => cases bridge <;> simp [phase, step, ih]

theorem commitExact (bridge check h g u v : Bool) (middle : List Bool) :
    phase bridge true check (challengeWord middle) ⟨h, g, u, v⟩ =
      if bridge then ⟨h || g, false, false, true⟩ else ⟨h, g || u, false, true⟩ := by
  simpa [challengeWord] using commitSuffix bridge check h g u v (true :: middle)

def candidate (bridge : Bool) (middle : List Bool) (state : RawState) : RawState :=
  let word := challengeWord middle
  let prepared := phase bridge false false word state
  let checked := phase bridge false true word prepared
  let committed := phase bridge true false word checked
  phase bridge true true word committed

theorem candidateExact (bridge : Bool) (middle : List Bool) (state : RawState) :
    candidate bridge middle state =
      if bridge then ⟨state.high || state.found, false, false, true⟩
      else ⟨state.high, state.found || middle.all id, false, true⟩ := by
  cases bridge <;> simp [candidate, prepareExact, checkExact, commitExact]

def quarter (bridge : Bool) : List (List Bool) → RawState → RawState
  | [], state => state
  | middle :: remaining, state => quarter bridge remaining (candidate bridge middle state)

def accepts (candidates : List (List Bool)) : Bool :=
  candidates.any (fun middle => middle.all id)

theorem scanSuffix (candidates : List (List Bool)) (h g : Bool) :
    quarter false candidates ⟨h, g, false, true⟩ = ⟨h, g || accepts candidates, false, true⟩ := by
  induction candidates generalizing g with
  | nil => simp [quarter, accepts]
  | cons middle remaining ih => simp [quarter, candidateExact, ih, accepts, Bool.or_assoc]

theorem scanExact (first : List Bool) (remaining : List (List Bool)) (state : RawState) :
    quarter false (first :: remaining) state =
      ⟨state.high, state.found || accepts (first :: remaining), false, true⟩ := by
  simp [quarter, candidateExact, scanSuffix, accepts, Bool.or_assoc]

theorem bridgeSuffix (candidates : List (List Bool)) (h : Bool) :
    quarter true candidates ⟨h, false, false, true⟩ = ⟨h, false, false, true⟩ := by
  induction candidates with
  | nil => rfl
  | cons middle remaining ih => simp [quarter, candidateExact, ih]

theorem bridgeExact (first : List Bool) (remaining : List (List Bool)) (state : RawState) :
    quarter true (first :: remaining) state = ⟨state.high || state.found, false, false, true⟩ := by
  simp [quarter, candidateExact, bridgeSuffix]

def finish (candidates : List (List Bool)) (state : RawState) : RawState :=
  quarter false candidates (quarter true candidates (quarter false candidates state))

def start : RawState := ⟨false, false, false, false⟩

def probe : RawState := ⟨false, true, false, true⟩

def forbidden (state : RawState) : Bool :=
  state.high && !state.found

theorem finishExact (first : List Bool) (remaining : List (List Bool)) (state : RawState) :
    finish (first :: remaining) state =
      ⟨state.high || state.found || accepts (first :: remaining), accepts (first :: remaining),
        false, true⟩ := by
  simp [finish, scanExact, bridgeExact, Bool.or_assoc]

theorem fullRawImage (first : List Bool) (remaining : List (List Bool)) :
    Set.range (fun state => code (finish (first :: remaining) state)) =
      if accepts (first :: remaining) then {13} else {1, 9} := by
  cases verdict : accepts (first :: remaining) with
  | false =>
    change Set.range (fun state => code (finish (first :: remaining) state)) = {1, 9}
    ext output
    constructor
    · rintro ⟨state, rfl⟩
      change code (finish (first :: remaining) state) ∈ ({1, 9} : Set ℕ)
      rw [finishExact, verdict]
      rcases state with ⟨h, g, u, v⟩
      cases h <;> cases g <;> simp [code]
    · intro membership
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at membership
      rcases membership with rfl | rfl
      · exact ⟨start, by simp [finishExact, verdict, code, start]⟩
      · exact ⟨⟨true, false, false, false⟩, by simp [finishExact, verdict, code]⟩
  | true =>
    change Set.range (fun state => code (finish (first :: remaining) state)) = {13}
    ext output
    constructor
    · rintro ⟨state, rfl⟩
      simp [finishExact, verdict, code]
    · intro membership
      simp only [Set.mem_singleton_iff] at membership
      exact ⟨start, by simp [finishExact, verdict, code, membership]⟩

theorem actualStartSafe (first : List Bool) (remaining : List (List Bool)) :
    forbidden (finish (first :: remaining) start) = false := by
  rw [finishExact]
  cases accepts (first :: remaining) <;> simp [start, forbidden]

theorem suffixFromProbe (first : List Bool) (remaining : List (List Bool)) :
    quarter false (first :: remaining) (quarter true (first :: remaining) probe) =
      ⟨true, accepts (first :: remaining), false, true⟩ := by
  simp [bridgeExact, scanExact, probe]

theorem forcedProbe (first : List Bool) (remaining : List (List Bool))
    (initial boundary afterBridge terminal : RawState → Prop)
    (startIncluded : initial start)
    (scanClosed : ∀ state, initial state → boundary (quarter false (first :: remaining) state))
    (bridgeClosed : ∀ state, boundary state → afterBridge (quarter true (first :: remaining) state))
    (suffixClosed : ∀ state, afterBridge state → terminal (quarter false (first :: remaining) state))
    (terminalExclusion : ∀ state, terminal state → forbidden state = false) :
    boundary probe ↔ accepts (first :: remaining) = true := by
  constructor
  · intro includesProbe
    have includesFinish := suffixClosed _ (bridgeClosed _ includesProbe)
    have allowed := terminalExclusion _ includesFinish
    rw [suffixFromProbe] at allowed
    cases verdict : accepts (first :: remaining) <;> simp_all [forbidden]
  · intro verdict
    have actual := scanClosed _ startIncluded
    simpa [scanExact, verdict, start, probe] using actual

end PEqualNP.Research.TernaryQuarticForcedSat

#print axioms PEqualNP.Research.TernaryQuarticForcedSat.phasePolynomial
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.challengePolynomial
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.stepOrdered
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.prepareExact
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.checkExact
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.commitExact
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.candidateExact
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.scanExact
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.bridgeExact
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.finishExact
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.fullRawImage
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.actualStartSafe
#print axioms PEqualNP.Research.TernaryQuarticForcedSat.forcedProbe
