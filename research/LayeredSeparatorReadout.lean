import LayeredCutGraph
import Mathlib.Data.Set.Disjoint

namespace PEqualNP.ResolutionCover.SliceComparator

variable {α : Type*} {m L : ℕ}

def SetSeparator (P Q : Set α) (s : α → Bool) : Prop :=
  (∀ z ∈ P, s z = true) ∧ ∀ z ∈ Q, s z = false

/-- A key map reads every separator as a coherent cut exactly when
each required label and edge implication is forced by the pair. -/
theorem layeredSeparatorReadout_iff (G : LayeredCutGraph m L)
    (key : Fin (L+1) → LayeredWord m → α) {P Q : Set α} (disjoint : Disjoint P Q) :
    (∀ s, SetSeparator P Q s → LayeredGraphCut G (fun i x => s (key i x))) ↔
      (∀ x, G.start x = true → key 0 x ∈ P) ∧
      (∀ x, G.finish x = true → key (Fin.last L) x ∈ Q) ∧
      ∀ i x y, G.edge i x y = true →
        key i.castSucc x ∈ Q ∨ key i.succ y ∈ P ∨ key i.castSucc x = key i.succ y := by
  classical
  have apart : ∀ z ∈ P, z ∉ Q := fun _ member => Set.disjoint_left.mp disjoint member
  constructor
  · intro pullback
    have pOnly : SetSeparator P Q (fun z => decide (z ∈ P)) :=
      ⟨fun _ member => decide_eq_true member,
       fun z member => decide_eq_false (fun positive => apart z positive member)⟩
    have outsideQ : SetSeparator P Q (fun z => decide (z ∉ Q)) :=
      ⟨fun z member => decide_eq_true (apart z member),
       fun _ member => decide_eq_false (fun absent => absent member)⟩
    refine ⟨fun x starts => of_decide_eq_true ((pullback _ pOnly).accepts x starts), ?_, ?_⟩
    · intro x finishes
      by_contra absent
      have rejected := (pullback _ outsideQ).rejects x finishes
      exact Bool.false_ne_true (rejected.symm.trans (decide_eq_true absent))
    · intro i x y edge
      by_contra fails
      let u := key i.castSucc x
      let v := key i.succ y
      have uFree : u ∉ Q := fun no => fails (Or.inl no)
      have vFree : v ∉ P := fun yes => fails (Or.inr (Or.inl yes))
      have distinct : u ≠ v := fun same => fails (Or.inr (Or.inr same))
      let test (z : α) : Bool := decide (z ∈ P ∨ z = u)
      have valid : SetSeparator P Q test := by
        constructor
        · intro z positive
          exact decide_eq_true (Or.inl positive)
        · intro z negative
          apply decide_eq_false
          rintro (positive | rfl)
          · exact apart z positive negative
          · exact uFree negative
      have accepts : test u = true := decide_eq_true (Or.inr rfl)
      have rejects : test v = false :=
        decide_eq_false (fun selected => selected.elim vFree (fun same => distinct same.symm))
      have later := Bool.le_iff_imp.mp ((pullback test valid).step i edge) accepts
      exact Bool.false_ne_true (rejects.symm.trans later)
  · rintro ⟨start, finish, steps⟩ s separates
    constructor
    · intro x starts
      exact separates.1 _ (start x starts)
    · intro x finishes
      exact separates.2 _ (finish x finishes)
    · intro i x y edge
      apply Bool.le_iff_imp.mpr
      intro accepted
      rcases steps i x y edge with negative | positive | same
      · exact (Bool.false_ne_true ((separates.2 _ negative).symm.trans accepted)).elim
      · exact separates.1 _ positive
      · simpa only [same] using accepted

end PEqualNP.ResolutionCover.SliceComparator
