import Mathlib

namespace PEqualNP.Research.QuadraticPacketOrder

/-- Read strings from most to least significant. -/
def FirstBit (left right : List Bool) : Prop :=
  ∃ common tailLeft tailRight : List Bool,
    left = common ++ false :: tailLeft ∧ right = common ++ true :: tailRight

theorem firstBit_pad {left right : List Bool} (ordered : FirstBit left right)
    (top tailLeft tailRight : List Bool) :
    FirstBit (top ++ left ++ tailLeft) (top ++ right ++ tailRight) := by
  rcases ordered with ⟨common, a, b, rfl, rfl⟩
  exact ⟨top ++ common, a ++ tailLeft, b ++ tailRight,
    by simp [List.append_assoc], by simp [List.append_assoc]⟩

def copyPackets : (ℕ → List Bool → List Bool) → List (List Bool) → List Bool
  | _, [] => []
  | extra, block :: later =>
      (block ++ extra 0 block) ++ copyPackets (fun j => extra (j + 1)) later

theorem copyPackets_firstBlock (extra : ℕ → List Bool → List Bool)
    (common laterLeft laterRight : List (List Bool)) {left right : List Bool}
    (ordered : FirstBit left right) :
    FirstBit (copyPackets extra (common ++ left :: laterLeft))
      (copyPackets extra (common ++ right :: laterRight)) := by
  induction common generalizing extra with
  | nil =>
      simp only [List.nil_append, copyPackets, List.append_assoc]
      simpa only [List.nil_append] using
        (firstBit_pad ordered [] (extra 0 left ++ copyPackets (fun j => extra (j + 1)) laterLeft)
          (extra 0 right ++ copyPackets (fun j => extra (j + 1)) laterRight))
  | cons block common ih =>
      simp only [List.cons_append, copyPackets]
      simpa only [List.append_nil] using
        (firstBit_pad (ih (fun j => extra (j + 1))) (block ++ extra 0 block) [] [])

theorem rawPacketOrder (extra : ℕ → List Bool → List Bool)
    (common laterLeft laterRight : List (List Bool))
    (seed tailLeft tailRight : List Bool) {left right : List Bool}
    (ordered : FirstBit left right) :
    FirstBit (seed ++ copyPackets extra (common ++ left :: laterLeft) ++ tailLeft)
      (seed ++ copyPackets extra (common ++ right :: laterRight) ++ tailRight) :=
  firstBit_pad (copyPackets_firstBlock extra common laterLeft laterRight ordered)
    seed tailLeft tailRight

def advance {α : Type*} (f : α → α) : ℕ → α → α
  | 0, s => s
  | k + 1, s => f (advance f k s)

theorem advance_fromProbe {α : Type*} (f : α → α)
    (steps : ℕ) (initial : α) :
    advance f (steps + 1) initial = advance f steps (f initial) := by
  induction steps with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem closed_advance {α : Type*} (f : α → α) (cut : ℕ → α → Prop)
    {horizon layer steps : ℕ} {s : α}
    (closed : ∀ j < horizon, ∀ p, cut j p → cut (j + 1) (f p))
    (bounded : layer + steps ≤ horizon) (member : cut layer s) :
    cut (layer + steps) (advance f steps s) := by
  induction steps with
  | zero => exact member
  | succ k ih =>
      have earlier := ih (by omega)
      simpa only [Nat.add_succ, advance] using
        (closed (layer + k) (by omega) _ earlier)

theorem traceStart_safeAndForced {α : Type*} {Trace : Type*} (f : α → α)
    (start : Trace → α) (probe : α) (accepts : Trace → Prop) (value : Bool)
    (steps : ℕ) (taboo : α → Prop) (cut : ℕ → α → Prop)
    (traceSound : ∀ w, accepts w → value = true)
    (traceComplete : value = true → ∃ w, accepts w)
    (startToProbe : ∀ w, accepts w → f (start w) = probe)
    (terminalReadout : taboo (advance f steps probe) ↔ value = false)
    (starts : ∀ w, accepts w → cut 0 (start w))
    (closed : ∀ j < 1 + steps, ∀ p, cut j p → cut (j + 1) (f p))
    (avoids : ∀ p, cut (1 + steps) p → ¬taboo p) :
    (∀ w, accepts w → ¬taboo (advance f (steps + 1) (start w))) ∧
      (cut 1 probe ↔ value = true) := by
  constructor
  · intro w good
    rw [advance_fromProbe, startToProbe w good, terminalReadout, traceSound w good]
    decide
  · constructor
    · intro member
      have terminalMember := closed_advance f cut closed
        (Nat.le_refl (1 + steps)) member
      cases value with
      | true => rfl
      | false =>
          exact (avoids _ terminalMember (terminalReadout.mpr rfl)).elim
    · intro yes
      obtain ⟨w, good⟩ := traceComplete yes
      have member := closed 0 (by omega) (start w) (starts w good)
      rw [startToProbe w good] at member
      exact member

end PEqualNP.Research.QuadraticPacketOrder

#print axioms PEqualNP.Research.QuadraticPacketOrder.firstBit_pad
#print axioms PEqualNP.Research.QuadraticPacketOrder.copyPackets_firstBlock
#print axioms PEqualNP.Research.QuadraticPacketOrder.rawPacketOrder
#print axioms PEqualNP.Research.QuadraticPacketOrder.advance_fromProbe
#print axioms PEqualNP.Research.QuadraticPacketOrder.closed_advance
#print axioms PEqualNP.Research.QuadraticPacketOrder.traceStart_safeAndForced
