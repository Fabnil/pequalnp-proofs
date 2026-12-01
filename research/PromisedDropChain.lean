import ParityReachInterval

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n q : ℕ}
variable {P : (Fin n → Bool) → Prop} {f : (Fin n → Bool) → Bool}
variable {B B' : Fin n → Bool}

/-- An ordered list of promised descents with all endpoints below B. -/
structure PromisedDrops (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (q : ℕ) (B : Fin n → Bool) where
  left : Fin q → Fin n → Bool
  right : Fin q → Fin n → Bool
  up : ∀ i, left i ≤ right i
  before : ∀ i, right i ≤ B
  ordered : ∀ ⦃i j⦄, i < j → right i ≤ left j
  legalLeft : ∀ i, P (left i)
  legalRight : ∀ i, P (right i)
  left_true : ∀ i, f (left i) = true
  right_false : ∀ i, f (right i) = false

namespace PromisedDrops

def empty (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) (B : Fin n → Bool) :
    PromisedDrops P f 0 B where
  left := Fin.elim0
  right := Fin.elim0
  up i := Fin.elim0 i
  before i := Fin.elim0 i
  ordered := fun {i} => Fin.elim0 i
  legalLeft i := Fin.elim0 i
  legalRight i := Fin.elim0 i
  left_true i := Fin.elim0 i
  right_false i := Fin.elim0 i

def weaken (D : PromisedDrops P f q B) (order : B ≤ B') : PromisedDrops P f q B' where
  left := D.left
  right := D.right
  up := D.up
  before i := (D.before i).trans order
  ordered := D.ordered
  legalLeft := D.legalLeft
  legalRight := D.legalRight
  left_true := D.left_true
  right_false := D.right_false

/-- Append the promised true-to-false comparison from B to B'. -/
def append (D : PromisedDrops P f q B) (legalB : P B) (legalB' : P B')
    (order : B ≤ B') (one : f B = true) (zero : f B' = false) : PromisedDrops P f (q+1) B' := by
  let left : Fin (q+1) → Fin n → Bool := Fin.lastCases B D.left
  let right : Fin (q+1) → Fin n → Bool := Fin.lastCases B' D.right
  have entries (i : Fin (q+1)) :
      left i ≤ right i ∧ right i ≤ B' ∧ P (left i) ∧ P (right i) ∧
        f (left i) = true ∧ f (right i) = false := by
    refine Fin.lastCases (motive := fun j =>
      left j ≤ right j ∧ right j ≤ B' ∧ P (left j) ∧ P (right j) ∧
        f (left j) = true ∧ f (right j) = false) ?_ ?_ i
    · simp only [left,right,Fin.lastCases_last]
      exact ⟨order,le_rfl,legalB,legalB',one,zero⟩
    · intro j
      simp only [left,right,Fin.lastCases_castSucc]
      exact ⟨D.up j,(D.before j).trans order,D.legalLeft j,D.legalRight j,D.left_true j,D.right_false j⟩
  have ordered : ∀ ⦃i j : Fin (q+1)⦄, i < j → right i ≤ left j := by
    intro i
    refine Fin.lastCases (motive := fun k => ∀ ⦃j : Fin (q+1)⦄, k < j → right k ≤ left j) ?_ ?_ i
    · intro j beyond
      exact False.elim ((not_lt_of_ge (Fin.le_last j)) beyond)
    · intro k j gap
      refine Fin.lastCases (motive := fun l => k.castSucc < l → right k.castSucc ≤ left l) ?_ ?_ j gap
      · intro _
        simpa only [left,right,Fin.lastCases_castSucc,Fin.lastCases_last] using D.before k
      · intro l earlier
        have old : k < l := earlier
        simpa only [left,right,Fin.lastCases_castSucc] using D.ordered old
  exact ⟨left,right,fun i => (entries i).1,fun i => (entries i).2.1,ordered,
    fun i => (entries i).2.2.1,fun i => (entries i).2.2.2.1,
    fun i => (entries i).2.2.2.2.1,fun i => (entries i).2.2.2.2.2⟩

end PromisedDrops

theorem hammingWeight_lt_of_le_ne {X Y : Fin n → Bool} (order : X ≤ Y) (different : X ≠ Y) :
    hammingWeight X < hammingWeight Y :=
  lt_of_le_of_ne (hammingWeight_mono order)
    (fun equal => different (eq_of_le_of_hammingWeight_eq order equal))

end PEqualNP.ResolutionCover.SliceComparator
