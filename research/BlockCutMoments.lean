import Mathlib

open Finset

namespace BlockCutMoments

variable {I L R : Type*} [Fintype I] [LinearOrder I] [LinearOrder L]
variable [AddCommGroup R]

def eligible (allowed : I → L → Prop) (f : I → L) (a b : L) (i : I) : Prop :=
  allowed i a ∧ allowed i b ∧ (f i = a ∨ f i = b)

noncomputable def patch
    (allowed : I → L → Prop) (f : I → L) (a b : L) (z : I → Bool) (i : I) : L := by
  classical
  exact if eligible allowed f a b i then if z i then b else a else f i

def lexLess {α : Type*} [LT α] (f₁ f₂ : I → α) : Prop :=
  ∃ i, f₁ i < f₂ i ∧ ∀ j < i, f₁ j = f₂ j

noncomputable def pay
    (feature : I → L → R) (allowed : I → L → Prop)
    (f : I → L) (a b : L) (z : I → Bool) : R := by
  classical
  exact ∑ i, if eligible allowed f a b i ∧ z i = true then feature i b - feature i a else 0

omit [Fintype I] [LinearOrder I] [LinearOrder L] in
private lemma patch_allowed
    (allowed : I → L → Prop) (f : I → L) (a b : L) (z : I → Bool)
    (hf : ∀ i, allowed i (f i)) (i : I) :
    allowed i (patch allowed f a b z i) := by
  classical
  unfold patch
  split
  · rename_i he
    cases h : z i
    · simpa only [h, Bool.false_eq_true, ite_false] using he.1
    · simpa only [h, ite_true] using he.2.1
  · exact hf i

omit [Fintype I] [LinearOrder I] in
private lemma patch_original
    (allowed : I → L → Prop) (f : I → L) {a b : L} (hab : a < b) (i : I) :
    patch allowed f a b (fun j => decide (f j = b)) i = f i := by
  classical
  unfold patch
  split
  · rename_i he
    rcases he.2.2 with ha | hb
    · simp [ha, hab.ne]
    · simp [hb]
  · rfl

omit [LinearOrder I] [LinearOrder L] in
private lemma patch_pay
    (feature : I → L → R) (allowed : I → L → Prop)
    (f : I → L) (a b : L) (z : I → Bool) :
    (∑ i, feature i (patch allowed f a b z i)) =
      (∑ i, feature i (patch allowed f a b (fun _ => false) i)) +
        pay feature allowed f a b z := by
  classical
  rw [pay, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases he : eligible allowed f a b i
  · cases h : z i <;> simp [patch, he, h]
  · simp [patch, he]

/-- The bit of a feasible lexicographic minimizer on one eligible pair cannot
be replaced by a lexicographically smaller assignment of the same pair moments. -/
theorem lex_min_pair
    (feature : I → L → R) (allowed : I → L → Prop)
    (f : I → L) (hf : ∀ i, allowed i (f i))
    (hmin : ∀ g, (∀ i, allowed i (g i)) →
      (∑ i, feature i (g i)) = (∑ i, feature i (f i)) → ¬ lexLess g f)
    {a b : L} (hab : a < b) (z : I → Bool)
    (hs : pay feature allowed f a b z =
      pay feature allowed f a b (fun j => decide (f j = b))) :
    ¬ ∃ i, eligible allowed f a b i ∧ z i = false ∧ f i = b ∧
      ∀ j < i, eligible allowed f a b j → z j = decide (f j = b) := by
  classical
  rintro ⟨i, hei, hzi, hfi, hprefix⟩
  let g := patch allowed f a b z
  have hsum : (∑ j, feature j (g j)) = (∑ j, feature j (f j)) := by
    unfold g
    rw [patch_pay, hs, ← patch_pay]
    simp_rw [patch_original allowed f hab]
  apply hmin g (patch_allowed allowed f a b z hf) hsum
  refine ⟨i, ?_, ?_⟩
  · simpa [g, patch, hei, hzi, hfi] using hab
  · intro j hj
    by_cases he : eligible allowed f a b j
    · have hz := hprefix j hj he
      simpa [g, patch, he, hz] using patch_original allowed f hab j
    · simp [g, patch, he]

omit [Fintype I] [LinearOrder I] [LinearOrder L] [AddCommGroup R] in
/-- Duel edges off the chosen pair can be arbitrary. The chosen label defeats
every other feasible label, so it is the unique feasible universal winner. -/
theorem feasible_winner {L : Type*} (allowed : L → Prop) (chosen : L)
    (win : L → L → Bool) (hallowed : allowed chosen)
    (hasym : ∀ a b, a ≠ b → win b a = !(win a b))
    (hchosen : ∀ b, allowed b → chosen ≠ b → win chosen b = true)
    (a : L) :
    (allowed a ∧ ∀ b, allowed b → a ≠ b → win a b = true) ↔ a = chosen := by
  constructor
  · rintro ⟨ha, hw⟩
    by_contra hne
    have hrev : chosen ≠ a := fun he => hne he.symm
    have h := hasym chosen a hrev
    rw [hchosen a ha hrev, hw chosen hallowed hne] at h
    contradiction
  · rintro rfl
    exact ⟨hallowed, hchosen⟩

end BlockCutMoments
