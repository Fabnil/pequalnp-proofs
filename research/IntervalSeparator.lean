import CbEssentialSupport

namespace PEqualNP.ResolutionCover.SliceComparator.IntervalSeparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {ι : Type} {s : ℕ}

abbrev Word (ι : Type) := ι → Bool
abbrev Ports (ι : Type) := Word (ι ⊕ ι)

def low (x : Ports ι) : Word ι := fun i => x (.inl i)
def high (x : Ports ι) : Word ι := fun i => x (.inr i)
def join (a b : Word ι) : Ports ι := Sum.elim a b
def diagonal (x : Word ι) : Ports ι := join x x

def Positive (P : Word ι → Prop) (x : Ports ι) : Prop :=
  ∃ z, low x ≤ z ∧ z ≤ high x ∧ P z

def Negative (Q : Word ι → Prop) (x : Ports ι) : Prop :=
  ∃ z, high x ≤ z ∧ z ≤ low x ∧ Q z

def Separates {I : Type} (P Q : Word I → Prop) (D : Word I → Bool) : Prop :=
  (∀ x, P x → D x = true) ∧ (∀ x, Q x → D x = false)

theorem disjoint_iff (P Q : Word ι → Prop) :
    (∀ x, Positive P x → ¬ Negative Q x) ↔ ∀ z, P z → ¬ Q z := by
  constructor
  · intro disjoint z positive negative
    exact disjoint (diagonal z) ⟨z, le_rfl, le_rfl, positive⟩ ⟨z, le_rfl, le_rfl, negative⟩
  · rintro disjoint x ⟨z, lo, hi, pos⟩ ⟨w, hi', lo', neg⟩
    have same : z = w := le_antisymm (hi.trans hi') (lo'.trans lo)
    exact disjoint z pos (same ▸ neg)

theorem restrict_separator {P Q : Word ι → Prop} {D : Ports ι → Bool}
    (valid : Separates (Positive P) (Negative Q) D) :
    Separates P Q (fun x => D (diagonal x)) :=
  ⟨fun x positive => valid.1 _ ⟨x, le_rfl, le_rfl, positive⟩,
    fun x negative => valid.2 _ ⟨x, le_rfl, le_rfl, negative⟩⟩

theorem cb_restrict {D : Ports ι → Bool} (compiled : Cb (ι ⊕ ι) s D) :
    Cb ι s (fun x => D (diagonal x)) := by
  apply Cb.congr (Cmp.sel (Sum.elim id id) compiled)
  intro x
  congr 1
  funext j
  cases j <;> rfl

/-- An ordered change in one coordinate, fixing every other coordinate. -/
structure BitStep (i : ι) (x y : Word ι) : Prop where
  before : x i = false
  after : y i = true
  fixed : ∀ j, j ≠ i → x j = y j

theorem BitStep.le {i : ι} {x y : Word ι} (step : BitStep i x y) : x ≤ y := by
  intro j
  by_cases same : j = i
  · subst j
    simp [step.before, step.after]
  · rw [step.fixed j same]

def Binate (F : Word ι → Bool) : Prop :=
  ∀ i, (∃ x y, BitStep i x y ∧ F x = false ∧ F y = true) ∧
    (∃ x y, BitStep i x y ∧ F x = true ∧ F y = false)

/-- An increasing step forces the upper copy to be read. A decreasing step
forces the lower copy to be read. Both conclusions hold for every separator. -/
theorem cb_budget_ge_of_binate [Fintype ι] {F : Word ι → Bool} {D : Ports ι → Bool}
    (binate : Binate F)
    (valid : Separates (Positive fun x => F x = true) (Negative fun x => F x = false) D)
    (compiled : Cb (ι ⊕ ι) s D) : 2 * Fintype.card ι ≤ s+1 := by
  obtain ⟨A, count, depends⟩ := cb_essential_support compiled
  have all (j : ι ⊕ ι) : j ∈ A := by
    by_contra missing
    cases j with
    | inl i =>
      obtain ⟨x,y,step,t,f⟩ := (binate i).2
      have first := valid.1 (diagonal x) ⟨x, le_rfl, le_rfl, t⟩
      have second := valid.2 (join y x) ⟨y, step.le, le_rfl, f⟩
      have agree : ∀ j ∈ A, diagonal x j = join y x j := by
        intro j member
        cases j with
        | inr k => rfl
        | inl k =>
          have other : k ≠ i := fun eq => missing (eq ▸ member)
          exact step.fixed k other
      exact Bool.noConfusion (first.symm.trans ((depends _ _ agree).trans second))
    | inr i =>
      obtain ⟨x,y,step,f,t⟩ := (binate i).1
      have first := valid.2 (diagonal x) ⟨x, le_rfl, le_rfl, f⟩
      have second := valid.1 (join x y) ⟨y, step.le, le_rfl, t⟩
      have agree : ∀ j ∈ A, diagonal x j = join x y j := by
        intro j member
        cases j with
        | inl k => rfl
        | inr k =>
          have other : k ≠ i := fun eq => missing (eq ▸ member)
          exact step.fixed k other
      exact Bool.noConfusion (first.symm.trans ((depends _ _ agree).trans second))
  classical
  have full : A = Finset.univ := Finset.eq_univ_of_forall all
  rw [full, Finset.card_univ, Fintype.card_sum, ← two_mul] at count
  exact count

end PEqualNP.ResolutionCover.SliceComparator.IntervalSeparator
