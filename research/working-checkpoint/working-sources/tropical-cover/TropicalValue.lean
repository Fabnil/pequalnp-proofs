import PerfectCoverMonotoneArithmetic

namespace PEqualNP.ResolutionCover.NewtonFlow

open scoped BigOperators Pointwise

variable {V : Type} {s : Nat} [Fintype V]

/-- Sum the exponents of the selected variables. -/
def score (p : V →₀ ℕ) (mask : V → Bool) : ℕ :=
  ∑ i : V, if mask i then p i else 0

/-- A maximum score includes a witness from the support. -/
def MaxFor (A : Set (V →₀ ℕ)) (mask : V → Bool) (m : ℕ) : Prop :=
  (∀ p ∈ A, score p mask ≤ m) ∧ ∃ p ∈ A, score p mask = m

theorem score_add (p q : V →₀ ℕ) (mask : V → Bool) :
    score (p+q) mask = score p mask + score q mask := by
  unfold score
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases mask i <;> simp [Finsupp.add_apply]

private theorem maxFor_unique {A : Set (V →₀ ℕ)} {mask : V → Bool} {m n : ℕ}
    (hm : MaxFor A mask m) (hn : MaxFor A mask n) : m = n := by
  obtain ⟨p,hp,eqp⟩ := hm.2
  obtain ⟨q,hq,eqq⟩ := hn.2
  exact le_antisymm (eqp ▸ hn.1 p hp) (eqq ▸ hm.1 q hq)

private theorem maxFor_union {A B : Set (V →₀ ℕ)} {mask : V → Bool} {m n : ℕ}
    (hm : MaxFor A mask m) (hn : MaxFor B mask n) : MaxFor (A ∪ B) mask (max m n) := by
  constructor
  · rintro p (hp | hp)
    · exact (hm.1 p hp).trans (le_max_left _ _)
    · exact (hn.1 p hp).trans (le_max_right _ _)
  · rcases le_total m n with ordered | ordered
    · obtain ⟨p,hp,eq⟩ := hn.2
      exact ⟨p,Or.inr hp,eq.trans (max_eq_right ordered).symm⟩
    · obtain ⟨p,hp,eq⟩ := hm.2
      exact ⟨p,Or.inl hp,eq.trans (max_eq_left ordered).symm⟩

private theorem maxFor_setAdd {A B : Set (V →₀ ℕ)} {mask : V → Bool} {m n : ℕ}
    (hm : MaxFor A mask m) (hn : MaxFor B mask n) : MaxFor (A+B) mask (m+n) := by
  constructor
  · rintro _ ⟨p,hp,q,hq,rfl⟩
    rw [score_add]
    exact Nat.add_le_add (hm.1 p hp) (hn.1 q hq)
  · obtain ⟨p,hp,eqp⟩ := hm.2
    obtain ⟨q,hq,eqq⟩ := hn.2
    exact ⟨p+q,Set.add_mem_add hp hq,by rw [score_add,eqp,eqq]⟩

/-- Bottom represents an empty support. All other values are natural scores. -/
def tropicalValue (C : Circuit V s) (mask : V → Bool) (g : Fin s) : WithBot ℕ :=
  match C.gates g with
  | .zero => ⊥
  | .monomial p => (score p mask : WithBot ℕ)
  | .add l r => max (tropicalValue C mask (child g l)) (tropicalValue C mask (child g r))
  | .mul l r => tropicalValue C mask (child g l) + tropicalValue C mask (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private def valueSpec (A : Set (V →₀ ℕ)) (mask : V → Bool) : WithBot ℕ → Prop
  | none => A = ∅
  | some m => MaxFor A mask m

private theorem valueSpec_union {A B : Set (V →₀ ℕ)} {mask : V → Bool} {a b : WithBot ℕ}
    (left : valueSpec A mask a) (right : valueSpec B mask b) :
    valueSpec (A ∪ B) mask (max a b) := by
  cases a with
  | bot =>
    change A = ∅ at left
    subst A
    simpa only [Set.empty_union,max_bot_left] using right
  | coe m =>
    cases b with
    | bot =>
      change B = ∅ at right
      subst B
      rw [Set.union_empty,max_bot_right]
      exact left
    | coe n => exact maxFor_union left right

private theorem valueSpec_setAdd {A B : Set (V →₀ ℕ)} {mask : V → Bool} {a b : WithBot ℕ}
    (left : valueSpec A mask a) (right : valueSpec B mask b) :
    valueSpec (A+B) mask (a+b) := by
  cases a with
  | bot =>
    change A = ∅ at left
    subst A
    rw [WithBot.bot_add]
    change (∅+B : Set (V →₀ ℕ)) = ∅
    exact Set.empty_add
  | coe m =>
    cases b with
    | bot =>
      change B = ∅ at right
      subst B
      rw [WithBot.add_bot]
      change (A+∅ : Set (V →₀ ℕ)) = ∅
      exact Set.add_empty
    | coe n => exact maxFor_setAdd left right

private theorem tropicalValue_spec (C : Circuit V s) (mask : V → Bool) (g : Fin s) :
    valueSpec (C.monomials g) mask (tropicalValue C mask g) := by
  rw [Circuit.monomials,tropicalValue]
  cases C.gates g with
  | zero => rfl
  | monomial p =>
    change MaxFor {p} mask (score p mask)
    exact ⟨fun q hq => by rw [Set.mem_singleton_iff.mp hq],p,rfl,rfl⟩
  | add l r =>
    exact valueSpec_union (tropicalValue_spec C mask (child g l))
      (tropicalValue_spec C mask (child g r))
  | mul l r =>
    exact valueSpec_setAdd (tropicalValue_spec C mask (child g l))
      (tropicalValue_spec C mask (child g r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem tropicalValue_eq_iff_maxFor (C : Circuit V s) (mask : V → Bool) (g : Fin s) (m : ℕ) :
    tropicalValue C mask g = (m : WithBot ℕ) ↔ MaxFor (C.monomials g) mask m := by
  have sound := tropicalValue_spec C mask g
  cases value : tropicalValue C mask g with
  | bot =>
    have empty : C.monomials g = ∅ := by simpa only [value,valueSpec] using sound
    change (⊥ : WithBot ℕ) = (m : WithBot ℕ) ↔ _
    simp [empty,MaxFor]
  | coe m₀ =>
    have optimal : MaxFor (C.monomials g) mask m₀ := by simpa only [value,valueSpec] using sound
    change Option.some m₀ = Option.some m ↔ _
    exact ⟨fun same => Option.some.inj same ▸ optimal,
      fun another => congrArg Option.some (maxFor_unique optimal another)⟩

theorem tropicalValue_eq_bot_iff_empty (C : Circuit V s) (mask : V → Bool) (g : Fin s) :
    tropicalValue C mask g = ⊥ ↔ C.monomials g = ∅ := by
  have sound := tropicalValue_spec C mask g
  cases value : tropicalValue C mask g with
  | bot =>
    have empty : C.monomials g = ∅ := by simpa only [value,valueSpec] using sound
    change (⊥ : WithBot ℕ) = ⊥ ↔ _
    simp [empty]
  | coe m =>
    have optimal : MaxFor (C.monomials g) mask m := by simpa only [value,valueSpec] using sound
    obtain ⟨p,hp,_⟩ := optimal.2
    have nonempty : C.monomials g ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨p,hp⟩
    change (m : WithBot ℕ) = ⊥ ↔ _
    simp [nonempty]

end PEqualNP.ResolutionCover.NewtonFlow
