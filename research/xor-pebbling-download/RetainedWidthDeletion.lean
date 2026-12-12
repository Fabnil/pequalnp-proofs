import Mathlib

/-! Raw semantics of the three-literal conflict and group construction. -/

namespace RetainedWidthDeletion

variable {Switch : Type*} {m : ℕ}

/-- A prescribed parity is realized by the two raw coordinates. -/
def Fits (p x y : Switch → Bool) : Prop :=
  ∀ i, Bool.xor (x i) (y i) = p i

/-- Later switch i makes earlier switch j benign whenever i is even. -/
def Naked (clash : Switch → Switch → Prop) (x y : Switch → Bool) : Prop :=
  ∀ i j, clash i j →
    ((x i || y i) || x j) = true ∧
    ((!x i || !y i) || x j) = true ∧
    ((x i || y i) || !y j) = true ∧
    ((!x i || !y i) || !y j) = true

def Consistent (clash : Switch → Switch → Prop) (p : Switch → Bool) : Prop :=
  ∀ i j, clash i j → p i = false → p j = true

def Hits (group : Switch → Fin m) (p : Switch → Bool) : Prop :=
  ∀ k, ∃ i, group i = k ∧ p i = false

/-- Once the source guard is false, each switch connects two successive
stage positions if both raw bits of the switch are equal. -/
def Chain (group : Switch → Fin m) (x y : Switch → Bool) (stage : ℕ → Bool) : Prop :=
  stage 0 = true ∧ stage m = false ∧
    ∀ i, (stage (group i).val = true → x i = true) ∧
      (y i = true → stage ((group i).val + 1) = true)

def HasLift (clash : Switch → Switch → Prop) (group : Switch → Fin m)
    (p : Switch → Bool) (sourceParity download : Bool) : Prop :=
  ∃ a₀ a₁ : Bool, ∃ x y : Switch → Bool, ∃ stage : ℕ → Bool,
    Bool.xor a₀ a₁ = sourceParity ∧ Fits p x y ∧ Naked clash x y ∧
      (a₀ = true → Chain group x y stage) ∧
      (download = true → (a₀ || a₁) = true)

private theorem xor_false_iff (x y : Bool) : Bool.xor x y = false ↔ x = y := by
  cases x <;> cases y <;> decide

theorem naked_iff {clash : Switch → Switch → Prop} {x y : Switch → Bool} :
    Naked clash x y ↔ ∀ i j, clash i j → x i = y i → x j = true ∧ y j = false := by
  constructor
  · intro h i j hij heq
    have clauses := h i j hij
    cases hx : x i <;> cases hy : y i <;> simp_all
  · intro h i j hij
    cases hx : x i <;> cases hy : y i
    · have hj := h i j hij (hx.trans hy.symm)
      simp [hj.1, hj.2]
    · simp
    · simp
    · have hj := h i j hij (hx.trans hy.symm)
      simp [hj.1, hj.2]

theorem consistent_of_naked {clash : Switch → Switch → Prop} {p x y : Switch → Bool}
    (fit : Fits p x y) (naked : Naked clash x y) : Consistent clash p := by
  intro i j hij hi
  have heq := (xor_false_iff (x i) (y i)).mp ((fit i).trans hi)
  obtain ⟨hx, hy⟩ := naked_iff.mp naked i j hij heq
  rw [← fit j, hx, hy]
  decide

private def first (group : Switch → Fin m) (p : Switch → Bool) (stage : ℕ → Bool)
    (i : Switch) : Bool :=
  if p i then true else stage (group i).val

private def second (group : Switch → Fin m) (p : Switch → Bool) (stage : ℕ → Bool)
    (i : Switch) : Bool :=
  if p i then false else stage (group i).val

private theorem chosen_fits (group : Switch → Fin m) (p : Switch → Bool)
    (stage : ℕ → Bool) : Fits p (first group p stage) (second group p stage) := by
  intro i
  cases h : p i <;> simp [first, second, h]

private theorem chosen_naked {clash : Switch → Switch → Prop} {p : Switch → Bool}
    (consistent : Consistent clash p) (group : Switch → Fin m) (stage : ℕ → Bool) :
    Naked clash (first group p stage) (second group p stage) := by
  apply naked_iff.mpr
  intro i j hij heq
  have hi : p i = false :=
    (chosen_fits group p stage i).symm.trans ((xor_false_iff _ _).mpr heq)
  have hj := consistent i j hij hi
  simp [first, second, hj]

theorem no_hits_of_chain {group : Switch → Fin m} {p x y : Switch → Bool}
    {stage : ℕ → Bool} (fit : Fits p x y) (chain : Chain group x y stage) : ¬ Hits group p := by
  intro hits
  have reach : ∀ k ≤ m, stage k = true := by
    intro k
    induction k with
    | zero => exact fun _ => chain.1
    | succ k ih =>
      intro hk
      obtain ⟨i, hg, hi⟩ := hits ⟨k, by omega⟩
      have hg' : (group i).val = k := congrArg Fin.val hg
      have hstep := chain.2.2 i
      rw [hg'] at hstep
      have hx : x i = true := hstep.1 (ih (by omega))
      have hxy := (xor_false_iff (x i) (y i)).mp ((fit i).trans hi)
      exact hstep.2 (hxy.symm.trans hx)
  exact Bool.noConfusion ((reach m le_rfl).symm.trans chain.2.1)

private def stageAt (gap : Fin m) (k : ℕ) : Bool := decide (k ≤ gap.val)

private theorem chosen_chain {group : Switch → Fin m} {p : Switch → Bool}
    (gap : Fin m) (empty : ∀ i, group i = gap → p i = true) :
    Chain group (first group p (stageAt gap)) (second group p (stageAt gap)) (stageAt gap) := by
  have hbound := gap.isLt
  refine ⟨by simp [stageAt], by simp [stageAt, show ¬ m ≤ gap.val by omega], ?_⟩
  intro i
  cases hp : p i
  · have hne : (group i).val ≠ gap.val := by
      intro hv
      exact Bool.noConfusion (hp.symm.trans (empty i (Fin.ext hv)))
    constructor
    · simp [first, hp]
    · simp only [second, hp, Bool.false_eq_true, ↓reduceIte, stageAt, decide_eq_true_eq]
      omega
  · simp [first, second, hp]

theorem old_iff {clash : Switch → Switch → Prop} {group : Switch → Fin m}
    {p : Switch → Bool} {sourceParity : Bool} :
    HasLift clash group p sourceParity false ↔ Consistent clash p := by
  constructor
  · rintro ⟨_, _, _, _, _, _, fit, naked, _, _⟩
    exact consistent_of_naked fit naked
  · intro consistent
    let stage : ℕ → Bool := fun _ => false
    refine ⟨false, sourceParity, first group p stage, second group p stage, stage, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · exact chosen_fits group p stage
    · exact chosen_naked consistent group stage
    · simp
    · simp

theorem new_even_iff {clash : Switch → Switch → Prop} {group : Switch → Fin m}
    {p : Switch → Bool} :
    HasLift clash group p false true ↔ Consistent clash p ∧ ¬ Hits group p := by
  constructor
  · rintro ⟨a₀, a₁, x, y, stage, source, fit, naked, guard, downloaded⟩
    have ha := (xor_false_iff _ _).mp source
    have htrue : a₀ = true := by simpa [← ha] using downloaded rfl
    exact ⟨consistent_of_naked fit naked, no_hits_of_chain fit (guard htrue)⟩
  · rintro ⟨consistent, miss⟩
    classical
    obtain ⟨gap, empty⟩ : ∃ gap : Fin m, ∀ i, group i = gap → p i = true := by
      by_contra! h
      apply miss
      intro k
      obtain ⟨i, hg, hp⟩ := h k
      exact ⟨i, hg, by cases hv : p i <;> simp_all⟩
    let stage := stageAt gap
    refine ⟨true, true, first group p stage, second group p stage, stage, rfl, ?_, ?_, ?_, ?_⟩
    · exact chosen_fits group p stage
    · exact chosen_naked consistent group stage
    · exact fun _ => chosen_chain gap empty
    · simp

/-- Exactly the even control slice with a consistent hitting set is deleted. -/
theorem deletion_iff {clash : Switch → Switch → Prop} {group : Switch → Fin m}
    {p : Switch → Bool} {sourceParity : Bool} :
    HasLift clash group p sourceParity false ∧ ¬ HasLift clash group p sourceParity true ↔
      sourceParity = false ∧ Consistent clash p ∧ Hits group p := by
  classical
  cases sourceParity
  · rw [old_iff, new_even_iff]
    tauto
  · have hnew : HasLift clash group p true true ↔ Consistent clash p := by
      constructor
      · rintro ⟨_, _, _, _, _, _, fit, naked, _, _⟩
        exact consistent_of_naked fit naked
      · intro consistent
        let stage : ℕ → Bool := fun _ => false
        refine ⟨false, true, first group p stage, second group p stage, stage, rfl, ?_, ?_, ?_, ?_⟩
        · exact chosen_fits group p stage
        · exact chosen_naked consistent group stage
        · simp
        · simp
    rw [old_iff, hnew]
    simp

end RetainedWidthDeletion

#print axioms RetainedWidthDeletion.naked_iff
#print axioms RetainedWidthDeletion.old_iff
#print axioms RetainedWidthDeletion.new_even_iff
#print axioms RetainedWidthDeletion.deletion_iff
