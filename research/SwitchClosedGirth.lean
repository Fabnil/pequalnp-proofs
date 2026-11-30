import SwitchPortCollapse

namespace PEqualNP.SwitchSize

open PEqualNP.Outside.L_meta_61145 (Triple NoShort PortsFar)

/-- Identifying the two ports creates no short incidence cycle. -/
theorem noShort_closed {h : Nat} {B : Finset Triple}
    (long : NoShort h B) (far : PortsFar h B) : NoShort h (closedBoard B) := by
  classical
  intro l bound
  rintro ⟨e,a,eInjective,aInjective,meeting⟩
  have lifts (j : Fin (l+2)) : ∃ t ∈ B, closeTriple t = e j := by
    have present := (meeting j).1
    unfold closedBoard at present
    exact Finset.mem_image.mp present
  choose t present closed using lifts
  have liftedLink (j : Fin (l+2)) :
      closeLabel (a j).1 (t j (a j).1) = (a j).2 ∧
      closeLabel (a j).1 (t (j+1) (a j).1) = (a j).2 := by
    constructor
    · change closeTriple (t j) (a j).1 = (a j).2
      rw [closed j]
      exact (meeting j).2.1
    · change closeTriple (t (j+1)) (a j).1 = (a j).2
      rw [closed (j+1)]
      exact (meeting j).2.2
  have portLinks (j : Fin (l+2)) (broken : t j (a j).1 ≠ t (j+1) (a j).1) :
      a j = ((0 : Fin 3),0) ∧
        ((t j 0 = 0 ∧ t (j+1) 0 = 1) ∨ (t j 0 = 1 ∧ t (j+1) 0 = 0)) := by
    have link := liftedLink j
    rcases closeLabel_eq_or_ports (link.1.trans link.2.symm) with same | ⟨bank,ends⟩
    · exact (broken same).elim
    · have ports : (t j 0 = 0 ∧ t (j+1) 0 = 1) ∨
          (t j 0 = 1 ∧ t (j+1) 0 = 0) := by simpa only [bank] using ends
      have label : (a j).2 = 0 := by
        have left := link.1
        rw [bank] at left
        rcases ports with ⟨hit,_⟩ | ⟨hit,_⟩ <;>
          simpa [hit, closeLabel] using left.symm
      exact ⟨Prod.ext bank label,ports⟩
  by_cases survive : ∀ j : Fin (l+2), t j (a j).1 = t (j+1) (a j).1
  · let original (j : Fin (l+2)) : Fin 3 × Nat := ((a j).1,t j (a j).1)
    have tInjective : Function.Injective t := by
      intro j k same
      apply eInjective
      simpa only [closed] using congrArg closeTriple same
    let imageSlot (b : Fin 3 × Nat) : Fin 3 × Nat := (b.1,closeLabel b.1 b.2)
    have slot (j : Fin (l+2)) : imageSlot (original j) = a j :=
      Prod.ext rfl (liftedLink j).1
    have originalInjective : Function.Injective original := by
      intro j k same
      apply aInjective
      simpa only [slot] using congrArg imageSlot same
    exact long l bound ⟨t,original,tInjective,originalInjective,
      fun j => ⟨present j,rfl,(survive j).symm⟩⟩
  · obtain ⟨bad,broken⟩ := not_forall.mp survive
    have collapse := portLinks bad broken
    have otherLinks (j : Fin (l+2)) (different : j ≠ bad) : ∃ i, t j i = t (j+1) i := by
      refine ⟨(a j).1,?_⟩
      by_contra breaks
      exact different (aInjective ((portLinks j breaks).1.trans collapse.1.symm))
    exact opened_cycle_forbidden far bound t present bad otherLinks collapse.2

end PEqualNP.SwitchSize
