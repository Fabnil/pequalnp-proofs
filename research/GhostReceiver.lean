import Mathlib

namespace PEqualNP.Research.GhostReceiver

def step (sign feedback : Bool) (state : Fin 128) : Fin 128 :=
  let control := state.val.testBit 6
  if state.val.testBit 5 = sign then
    Fin.ofNat 128 (64 * control.toNat + 2 * (state.val % 32) + feedback.toNat)
  else
    Fin.ofNat 128 (64 * (!sign).toNat + 62 * control.toNat + feedback.toNat)

def run (phase : Bool) (feedback : ℕ → Bool) (state : Fin 128) : Fin 128 :=
  (List.range 64).foldl (fun state t => step (phase ^^ t.testBit 2) (feedback t) state) state

abbrev phaseOne := run true

def coarse (t : ℕ) : Bool := t.testBit 3 ^^ t.testBit 4

def writer (keepIdeal : Bool) (t : ℕ) : Bool :=
  t.testBit 1 ^^ t.testBit 2 ^^ (if keepIdeal then false else coarse t)

def receiver (colour : Bool) (t : ℕ) : Bool := colour ^^ coarse t

def incoming : Fin 3 → Fin 128 := ![0, 60, 124]

def outgoing (colour keepIdeal : Bool) : Fin 3 → Fin 128 :=
  if colour then ![31, 79, 127]
  else if keepIdeal then ![0, 0, 64] else ![0, 64, 126]

theorem ghost_receiver_table (colour keepIdeal : Bool) (i : Fin 3) :
    phaseOne (receiver colour) (phaseOne (writer keepIdeal) (incoming i)) =
      outgoing colour keepIdeal i := by
  cases colour <;> cases keepIdeal <;> revert i <;> decide +kernel

def checkpoint (colour : Bool) : Fin 3 → Fin 128 :=
  if colour then ![31, 79, 127] else ![0, 64, 126]

def ordinaryRemainder (colour : Bool) (state : Fin 128) : Fin 128 :=
  phaseOne (fun t => colour ^^ writer false t)
    (run false (fun t => colour ^^ writer false t)
      (run false (receiver colour) state))

def ordinaryOrdinal (colour : Bool) : Fin 3 → Fin 3 :=
  if colour then ![0, 1, 1] else id

theorem ordinary_macro_table (leftColour rightColour : Bool) (i : Fin 3) :
    phaseOne (receiver rightColour) (ordinaryRemainder leftColour (checkpoint leftColour i)) =
      checkpoint rightColour (ordinaryOrdinal leftColour i) := by
  cases leftColour <;> cases rightColour <;> revert i <;> decide +kernel

#print axioms ghost_receiver_table
#print axioms ordinary_macro_table

end PEqualNP.Research.GhostReceiver
