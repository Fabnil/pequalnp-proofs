import Mathlib.Combinatorics.SimpleGraph.Basic

namespace PEqualNP.GirthParallel

variable {P L T : Type*}

/-- Retain all incidences, add the edges of `K` between lines, and leave points independent. -/
def augment (I : P → L → Prop) (K : SimpleGraph L) : SimpleGraph (P ⊕ L) where
  Adj u v :=
    match u, v with
    | .inl _, .inl _ => False
    | .inl p, .inr l => I p l
    | .inr l, .inl p => I p l
    | .inr l, .inr m => K.Adj l m
  symm := ⟨by
    intro a b hab
    cases a <;> cases b
    · exact hab
    · exact hab
    · exact hab
    · exact K.adj_symm hab⟩
  loopless := ⟨by
    intro a haa
    cases a
    · exact haa
    · exact K.irrefl haa⟩

variable {I : P → L → Prop} {K : SimpleGraph L} {tag : L → T}

/-- Lines in a class meet at a point only if they are the same line. -/
def SeparatedClasses (I : P → L → Prop) (tag : L → T) : Prop :=
  ∀ {p l m}, I p l → I p m → tag l = tag m → l = m

/-- All added line edges stay within one class. -/
def WithinClasses (K : SimpleGraph L) (tag : L → T) : Prop :=
  ∀ {l m}, K.Adj l m → tag l = tag m

theorem augment_triangleFree
    (separated : SeparatedClasses I tag) (within : WithinClasses K tag)
    (triangleK : ∀ a b c, K.Adj a b → K.Adj b c → ¬ K.Adj c a) :
    ∀ a b c, (augment I K).Adj a b → (augment I K).Adj b c → ¬ (augment I K).Adj c a := by
  have mixed {p : P} {l m : L} (hpl : I p l) (hlm : K.Adj l m) (hpm : I p m) : False :=
    K.ne_of_adj hlm (separated hpl hpm (within hlm))
  intro a b c hab hbc hca
  cases a <;> cases b <;> cases c
  · exact hab
  · exact hab
  · exact hca
  · exact mixed hab hbc hca
  · exact hbc
  · exact mixed hbc hca hab
  · exact mixed hca hab hbc
  · exact triangleK _ _ _ hab hbc hca

/-- Every four-edge closed walk repeats one of its opposite vertices. -/
theorem augment_noFourCycle
    (separated : SeparatedClasses I tag) (within : WithinClasses K tag)
    (fourI : ∀ (p q : P) (l m : L), I p l → I q l → I q m → I p m → p = q ∨ l = m)
    (fourK : ∀ a b c d, K.Adj a b → K.Adj b c → K.Adj c d → K.Adj d a → a = c ∨ b = d) :
    ∀ a b c d, (augment I K).Adj a b → (augment I K).Adj b c →
      (augment I K).Adj c d → (augment I K).Adj d a → a = c ∨ b = d := by
  have mixed {p : P} {l m n : L} (hpl : I p l) (hlm : K.Adj l m)
      (hmn : K.Adj m n) (hpn : I p n) : l = n :=
    separated hpl hpn ((within hlm).trans (within hmn))
  intro a b c d hab hbc hcd hda
  cases a <;> cases b <;> cases c <;> cases d
  · exact False.elim hab
  · exact False.elim hab
  · exact False.elim hab
  · exact False.elim hab
  · exact False.elim hcd
  · rcases fourI _ _ _ _ hab hbc hcd hda with h | h
    · exact Or.inl (congrArg Sum.inl h)
    · exact Or.inr (congrArg Sum.inr h)
  · exact False.elim hda
  · exact Or.inr (congrArg Sum.inr (mixed hab hbc hcd hda))
  · exact False.elim hbc
  · exact False.elim hbc
  · rcases fourI _ _ _ _ hab hda hcd hbc with h | h
    · exact Or.inr (congrArg Sum.inl h)
    · exact Or.inl (congrArg Sum.inr h)
  · exact Or.inl (congrArg Sum.inr (mixed hbc hcd hda hab).symm)
  · exact False.elim hcd
  · exact Or.inr (congrArg Sum.inr (mixed hcd hda hab hbc).symm)
  · exact Or.inl (congrArg Sum.inr (mixed hda hab hbc hcd))
  · rcases fourK _ _ _ _ hab hbc hcd hda with h | h
    · exact Or.inl (congrArg Sum.inr h)
    · exact Or.inr (congrArg Sum.inr h)

end PEqualNP.GirthParallel
