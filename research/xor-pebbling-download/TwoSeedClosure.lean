import Mathlib

namespace TwoSeedClosure

open Relation

def Derivable {V : Type*} (edge : V → V → Prop) (seed : V → Prop) (v : V) : Prop :=
  ∃ u, seed u ∧ ReflTransGen edge u v

def Models {V : Type*} (edge : V → V → Prop) (seed : V → Prop)
    (forbidden : V → V → Prop) (value : V → Prop) : Prop :=
  (∀ v, seed v → value v) ∧
  (∀ u v, edge u v → value u → value v) ∧
  (∀ u v, forbidden u v → ¬(value u ∧ value v))

theorem derived_in_every_model {V : Type*} {edge : V → V → Prop} {seed value : V → Prop}
    {forbidden : V → V → Prop} (model : Models edge seed forbidden value)
    {v : V} (derived : Derivable edge seed v) : value v := by
  obtain ⟨u, hu, path⟩ := derived
  induction path with
  | refl => exact model.1 u hu
  | tail _ step previous => exact model.2.1 _ _ step previous

theorem has_model_iff_no_derived_conflict {V : Type*} (edge : V → V → Prop)
    (seed : V → Prop) (forbidden : V → V → Prop) :
    (∃ value, Models edge seed forbidden value) ↔
      ∀ u v, forbidden u v → ¬(Derivable edge seed u ∧ Derivable edge seed v) := by
  constructor
  · rintro ⟨value, model⟩ u v blocked ⟨hu, hv⟩
    exact model.2.2 u v blocked
      ⟨derived_in_every_model model hu, derived_in_every_model model hv⟩
  · intro noConflict
    refine ⟨Derivable edge seed, ?_, ?_, noConflict⟩
    · exact fun v hv => ⟨v, hv, ReflTransGen.refl⟩
    · rintro _ _ step ⟨start, present, path⟩
      exact ⟨start, present, path.tail step⟩

theorem extra_positive_clause {V : Type*} (edge : V → V → Prop)
    (seed : V → Prop) (forbidden : V → V → Prop) (a b : V) :
    (∃ value, Models edge seed forbidden value ∧ (value a ∨ value b)) ↔
      (∃ value, Models edge (fun u => seed u ∨ u = a) forbidden value) ∨
      (∃ value, Models edge (fun u => seed u ∨ u = b) forbidden value) := by
  constructor
  · rintro ⟨value, model, ha | hb⟩
    · exact Or.inl ⟨value, fun u hu => hu.elim (model.1 u) (fun h => h.symm ▸ ha),
        model.2⟩
    · exact Or.inr ⟨value, fun u hu => hu.elim (model.1 u) (fun h => h.symm ▸ hb),
        model.2⟩
  · rintro (⟨value, model⟩ | ⟨value, model⟩)
    · exact ⟨value, ⟨fun u hu => model.1 u (Or.inl hu), model.2⟩,
        Or.inl (model.1 a (Or.inr rfl))⟩
    · exact ⟨value, ⟨fun u hu => model.1 u (Or.inl hu), model.2⟩,
        Or.inr (model.1 b (Or.inr rfl))⟩

theorem path_rank_nondecreasing {V : Type*} {edge : V → V → Prop} {rank : V → ℕ}
    (increasing : ∀ u v, edge u v → rank u < rank v) {u v : V}
    (path : ReflTransGen edge u v) : rank u ≤ rank v := by
  induction path with
  | refl => exact le_rfl
  | tail _ step previous => exact previous.trans (increasing _ _ step).le

/-- Once all active cursors at the minimum-ranked vertex move, no active cursor
    is still low enough to reach the processed vertex. -/
theorem no_late_visit {V K : Type*} {edge : V → V → Prop} {rank : V → ℕ}
    (increasing : ∀ u v, edge u v → rank u < rank v) (injective : Function.Injective rank)
    {now next : K → Option V} {pivot : V}
    (minimum : ∀ i u, now i = some u → rank pivot ≤ rank u)
    (move : ∀ i w, next i = some w →
      (now i = some pivot ∧ edge pivot w) ∨ (now i = some w ∧ w ≠ pivot))
    {i : K} {w : V} (active : next i = some w) : ¬ ReflTransGen edge w pivot := by
  intro path
  have strictlyAfter : rank pivot < rank w := by
    rcases move i w active with ⟨_, step⟩ | ⟨previous, different⟩
    · exact increasing _ _ step
    · exact lt_of_le_of_ne (minimum i w previous) (fun h => different (injective h).symm)
  exact (not_le_of_gt strictlyAfter) (path_rank_nondecreasing increasing path)

end TwoSeedClosure

#print axioms TwoSeedClosure.has_model_iff_no_derived_conflict
#print axioms TwoSeedClosure.extra_positive_clause
#print axioms TwoSeedClosure.no_late_visit
