import Mathlib

namespace PEqualNP.Research.CentralDoubleFacts

abbrev State := Bool × Fin 8

def uniform (b : Bool) : Fin 8 := if b then 7 else 0

def head (q : Fin 8) : Bool := q.val.testBit 2

def shift (q : Fin 8) (b : Bool) : Fin 8 := Fin.ofNat 8 (2 * q.val + b.toNat)

def step (e append : Bool) (z : State) : State :=
  if head z.2 = e then (z.1, shift z.2 append)
  else (!e, uniform z.1)

theorem head_in_two {e a b : Bool} : head (shift (shift (uniform e) a) b) = e := by
  cases e <;> cases a <;> cases b <;> decide

theorem head_after_three {e a b c : Bool} : head (shift (shift (shift (uniform e) a) b) c) = a := by
  cases e <;> cases a <;> cases b <;> cases c <;> decide

theorem late_change_coalesces {f a b z : Bool} :
    step (!f) z (!f, shift (shift (uniform f) a) b) = (f, uniform (!f)) := by
  cases f <;> cases a <;> cases b <;> cases z <;> decide

theorem early_change_head {f a b c z : Bool} (wrong : a = f) :
    step (!f) z (!f, shift (shift (shift (uniform f) a) b) c) = (f, uniform (!f)) := by
  subst a
  cases f <;> cases b <;> cases c <;> cases z <;> decide

theorem endpoint_rank_from_routes {X Y : Type*} [Fintype X] [DecidableEq Y]
    (F G : X → Y) (a b c d a' b' : Y) (possible : ∀ x, F x ∈ ({a,b,c,d} : Finset Y))
    (eliminated : (Finset.univ.image F).card = 4 → ∀ x, G x ∈ ({a',b'} : Finset Y)) :
    (Finset.univ.image F).card ≤ 4 ∧
      ((Finset.univ.image F).card = 4 → (Finset.univ.image G).card ≤ 2) := by
  have subsetF : Finset.univ.image F ⊆ ({a,b,c,d} : Finset Y) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact possible x
  have rankF : ({a,b,c,d} : Finset Y).card ≤ 4 := by
    calc
      ({a,b,c,d} : Finset Y).card ≤ ({b,c,d} : Finset Y).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({c,d} : Finset Y).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ ((({d} : Finset Y).card + 1) + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  refine ⟨(Finset.card_le_card subsetF).trans rankF, ?_⟩
  intro high
  have subsetG : Finset.univ.image G ⊆ ({a',b'} : Finset Y) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact eliminated high x
  exact (Finset.card_le_card subsetG).trans (by simpa using Finset.card_insert_le a' ({b'} : Finset Y))

/-- An old four-head periodic queue starts with the wrong head at a genuine
phase flip. After the two repeated slots and the next slot, its continuation
is already on the corresponding fixed-control or toggling track. -/
theorem ideal_phase_flip_retires (e control append₀ append₁ append₂ : Bool) :
    step e append₂
        (step (!e) append₁
          (step (!e) append₀ (control, shift (uniform e) (!e)))) =
      if control = e then (e, shift (uniform e) append₂) else (!e, uniform e) := by
  cases e <;> cases control <;> cases append₀ <;> cases append₁ <;> cases append₂ <;> decide

/-- A fixed control matching the double must enter the toggling track if its
second queued head is wrong. The other queued bit and feedback are arbitrary. -/
theorem fixed_control_switches_at_double (f last append₀ append₁ append₂ : Bool) :
    step (!f) append₂
        (step f append₁
          (step f append₀
            (f, Fin.ofNat 8 (4 * f.toNat + 2 * (!f).toNat + last.toNat)))) =
      (f, uniform (!f)) := by
  cases f <;> cases last <;> cases append₀ <;> cases append₁ <;> cases append₂ <;> decide

end PEqualNP.Research.CentralDoubleFacts

#print axioms PEqualNP.Research.CentralDoubleFacts.head_after_three
#print axioms PEqualNP.Research.CentralDoubleFacts.late_change_coalesces
#print axioms PEqualNP.Research.CentralDoubleFacts.early_change_head
#print axioms PEqualNP.Research.CentralDoubleFacts.endpoint_rank_from_routes
#print axioms PEqualNP.Research.CentralDoubleFacts.ideal_phase_flip_retires
#print axioms PEqualNP.Research.CentralDoubleFacts.fixed_control_switches_at_double
