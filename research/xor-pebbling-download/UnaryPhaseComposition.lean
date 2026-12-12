import Mathlib

namespace UnaryPhaseComposition

private theorem bool_support_cases (A : Set Bool) (hA : A.Nonempty) :
    A = Set.univ ∨ ∃ b, A = {b} := by
  obtain ⟨b, hb⟩ := hA
  cases b with
  | false =>
    by_cases ht : true ∈ A
    · left
      ext c
      cases c <;> simp [hb, ht]
    · right
      refine ⟨false, ?_⟩
      ext c
      cases c <;> simp [hb, ht]
  | true =>
    by_cases hf : false ∈ A
    · left
      ext c
      cases c <;> simp [hb, hf]
    · right
      refine ⟨true, ?_⟩
      ext c
      cases c <;> simp [hb, hf]

private theorem support_eq_singleton_not (A : Set Bool) (hA : A.Nonempty) (b : Bool)
    (h : b ∉ A) : A = {!b} := by
  rcases bool_support_cases A hA with hu | ⟨a, ha⟩
  · exact (h (by simp [hu])).elim
  · rw [ha]
    have hne : a ≠ b := by
      intro hab
      exact h (by simp [ha, hab])
    cases a <;> cases b <;> simp_all

/-- Nonempty supports sharing one cut variable fail to meet only through opposed singleton
demands. A fixed pin is represented by a nonempty allowed set. -/
theorem common_cut_conflict {ι : Type*} (A : ι → Set Bool) (pin : Set Bool)
    (hA : ∀ i, (A i).Nonempty) (hpin : pin.Nonempty) :
    (¬ ∃ b ∈ pin, ∀ i, b ∈ A i) ↔
      (∃ i b, A i = {b} ∧ b ∉ pin) ∨
      ∃ i j, i ≠ j ∧ A i = {false} ∧ A j = {true} := by
  classical
  constructor
  · intro h
    have excluded (b : Bool) (hb : b ∈ pin) : ∃ i, b ∉ A i := by
      by_contra! hi
      exact h ⟨b, hb, hi⟩
    rcases bool_support_cases pin hpin with hu | ⟨b, hb⟩
    · obtain ⟨i, hi⟩ := excluded true (by simp [hu])
      obtain ⟨j, hj⟩ := excluded false (by simp [hu])
      have hi' : A i = {false} := support_eq_singleton_not (A i) (hA i) true hi
      have hj' : A j = {true} := support_eq_singleton_not (A j) (hA j) false hj
      refine Or.inr ⟨i, j, ?_, hi', hj'⟩
      intro he
      subst j
      exact hi (by simp [hj'])
    · obtain ⟨i, hi⟩ := excluded b (by simp [hb])
      refine Or.inl ⟨i, !b, support_eq_singleton_not (A i) (hA i) b hi, ?_⟩
      cases b <;> simp [hb]
  · intro h
    rintro ⟨b, hb, hmem⟩
    rcases h with ⟨i, a, hi, ha⟩ | ⟨i, j, -, hi, hj⟩
    · have he : b = a := by simpa [hi] using hmem i
      exact ha (he ▸ hb)
    · have hf : b = false := by simpa [hi] using hmem i
      have ht : b = true := by simpa [hj] using hmem j
      simp_all

section

variable {ι α : Type*} {φ : ι → Type*}

def CanForce (A : ∀ i, φ i → Set Bool) (i : ι) (b : Bool) : Prop :=
  ∃ p, A i p = {b}

def Capable (A : ∀ i, φ i → Set Bool) (i : ι) : Prop :=
  ∃ b, CanForce A i b

/-- For independent child phases with nonempty supports, testing all possible child phases
is equivalent to testing every advertised singleton demand. Attachments may coincide.
`admissible` can include all fixed internal phases and any additional boundary pin. -/
theorem requests_iff [∀ i, Nonempty (φ i)] (A : ∀ i, φ i → Set Bool)
    (port : ι → α) (admissible : (α → Bool) → Prop)
    (hA : ∀ i p, (A i p).Nonempty) :
    (∀ p : (i : ι) → φ i, ∃ x, admissible x ∧ ∀ i, x (port i) ∈ A i (p i)) ↔
    (∀ d : ι → Bool, (∀ i, Capable A i → CanForce A i (d i)) →
      ∃ x, admissible x ∧ ∀ i, Capable A i → x (port i) = d i) := by
  classical
  constructor
  · intro h d hd
    have select (i : ι) : ∃ p : φ i, Capable A i → A i p = {d i} := by
      by_cases hc : Capable A i
      · obtain ⟨p, hp⟩ := hd i hc
        exact ⟨p, fun _ => hp⟩
      · exact ⟨Classical.choice (inferInstance : Nonempty (φ i)), fun h => (hc h).elim⟩
    choose p hp using select
    obtain ⟨x, hx, hmem⟩ := h p
    refine ⟨x, hx, fun i hc => ?_⟩
    simpa [hp i hc] using hmem i
  · intro h p
    have select (i : ι) : ∃ b, (Capable A i → CanForce A i b) ∧ b ∈ A i (p i) := by
      rcases bool_support_cases (A i (p i)) (hA i (p i)) with hu | ⟨b, hb⟩
      · by_cases hc : Capable A i
        · obtain ⟨b, hb⟩ := hc
          exact ⟨b, fun _ => hb, by simp [hu]⟩
        · exact ⟨false, fun h => (hc h).elim, by simp [hu]⟩
      · exact ⟨b, fun _ => ⟨p i, hb⟩, by simp [hb]⟩
    choose d hd using select
    obtain ⟨x, hx, hfit⟩ := h d (fun i => (hd i).1)
    refine ⟨x, hx, fun i => ?_⟩
    by_cases hc : Capable A i
    · simpa only [hfit i hc] using (hd i).2
    · rcases bool_support_cases (A i (p i)) (hA i (p i)) with hu | ⟨b, hb⟩
      · simp [hu]
      · exact (hc ⟨b, p i, hb⟩).elim

end

end UnaryPhaseComposition
