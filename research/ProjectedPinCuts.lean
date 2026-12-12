import Mathlib

namespace ProjectedPinCuts

variable {V A : Type*}

def Cut (E : V → V → Prop) (S T : V → Prop) (f : V → Bool) : Prop :=
  (∀ v, S v → f v = true) ∧
  (∀ v, T v → f v = false) ∧
  (∀ u v, E u v → f u = true → f v = true)

def Separates (pi : V → A) (S T : V → Prop) (f : A → Bool) : Prop :=
  (∀ v, S v → f (pi v) = true) ∧
  (∀ v, T v → f (pi v) = false)

theorem lifted_cut
    (E : V → V → Prop) (pi : V → A) (S T : V → Prop) (f : A → Bool)
    (hE : ∀ u v, E u v → pi u = pi v)
    (hf : Separates pi S T f) :
    Cut E S T (f ∘ pi) := by
  exact ⟨hf.1, hf.2, fun u v he hv => (congrArg f (hE u v he)).symm.trans hv⟩

lemma forward_along (E : V → V → Prop) (S T : V → Prop) (f : V → Bool)
    (hf : Cut E S T f) {u v : V} (path : Relation.ReflTransGen E u v)
    (hu : f u = true) : f v = true := by
  induction path with
  | refl => exact hu
  | tail _ step ih => exact hf.2.2 _ _ step ih

theorem projected_separator
    (E : V → V → Prop) (pi : V → A) (probe : A → V)
    (S T : V → Prop) (f : V → Bool) (hf : Cut E S T f)
    (hstart : ∀ v, S v → Relation.ReflTransGen E v (probe (pi v)))
    (hstop : ∀ v, T v → Relation.ReflTransGen E (probe (pi v)) v) :
    Separates pi S T (f ∘ probe) := by
  constructor
  · intro v hs
    exact forward_along E S T f hf (hstart v hs) (hf.1 v hs)
  · intro v ht
    change f (probe (pi v)) = false
    cases eq : f (probe (pi v))
    · rfl
    · have reached := forward_along E S T f hf (hstop v ht) eq
      rw [hf.2.1 v ht] at reached
      contradiction

theorem hasCut_iff_hasSeparator
    (E : V → V → Prop) (pi : V → A) (probe : A → V)
    (S T : V → Prop)
    (hE : ∀ u v, E u v → pi u = pi v)
    (hstart : ∀ v, S v → Relation.ReflTransGen E v (probe (pi v)))
    (hstop : ∀ v, T v → Relation.ReflTransGen E (probe (pi v)) v) :
    (∃ f, Cut E S T f) ↔ (∃ f, Separates pi S T f) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f ∘ probe, projected_separator E pi probe S T f hf hstart hstop⟩
  · rintro ⟨f, hf⟩
    exact ⟨f ∘ pi, lifted_cut E pi S T f hE hf⟩

end ProjectedPinCuts
