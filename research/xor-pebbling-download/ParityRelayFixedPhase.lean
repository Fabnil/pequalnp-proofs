import Mathlib

namespace ParityRelayFixedPhase

def Lift {V : Type*} (edge : V → V → Prop) (input phase a b : V → Bool) : Prop :=
  (∀ v, (a v ^^ b v) = phase v) ∧
  (∀ v, input v = true → a v = true) ∧
  ∀ u v, edge u v → b u = true → a v = true

def Forced {V : Type*} (edge : V → V → Prop) (input phase : V → Bool) (v : V) : Prop :=
  ∃ u, input u = true ∧ phase u = false ∧
    Relation.ReflTransGen (fun x y => edge x y ∧ phase y = false) u v

theorem forced_even {V : Type*} {edge : V → V → Prop} {input phase : V → Bool} {v : V}
    (h : Forced edge input phase v) : phase v = false := by
  obtain ⟨u, _, hu, path⟩ := h
  cases path with
  | refl => exact hu
  | tail _ step => exact step.2

theorem forced_in_every_lift {V : Type*} {edge : V → V → Prop} {input phase a b : V → Bool}
    (hLift : Lift edge input phase a b) {v : V} (h : Forced edge input phase v) : b v = true := by
  have agree (w : V) (even : phase w = false) : a w = b w := by
    have parity := (hLift.1 w).trans even
    cases ha : a w <;> cases hb : b w <;> simp_all
  obtain ⟨u, hu, heven, path⟩ := h
  induction path with
  | refl => exact (agree u heven).symm.trans (hLift.2.1 u hu)
  | tail _ step ih =>
    rw [← agree _ step.2]
    exact hLift.2.2 _ _ step.1 ih

theorem minimal_lift {V : Type*} (edge : V → V → Prop) (input phase : V → Bool) :
    ∃ a b, Lift edge input phase a b ∧ ∀ v, b v = true ↔ Forced edge input phase v := by
  classical
  let b (v : V) : Bool := decide (Forced edge input phase v)
  let a (v : V) : Bool := phase v || b v
  have exactB (v : V) : b v = true ↔ Forced edge input phase v := by simp [b]
  refine ⟨a, b, ⟨?_, ?_, ?_⟩, exactB⟩
  · intro v
    cases hp : phase v
    · cases hb : b v <;> simp [a, hp, hb]
    · have hb : b v = false := by
        cases h : b v
        · rfl
        · have := forced_even ((exactB v).mp h)
          simp_all
      simp [a, hp, hb]
  · intro v hv
    cases hp : phase v
    · have hb := (exactB v).mpr ⟨v, hv, hp, Relation.ReflTransGen.refl⟩
      simp [a, hp, hb]
    · simp [a, hp]
  · intro u v step hu
    cases hp : phase v
    · obtain ⟨s, hs, hEven, path⟩ := (exactB u).mp hu
      have hb := (exactB v).mpr ⟨s, hs, hEven, path.tail ⟨step, hp⟩⟩
      simp [a, hp, hb]
    · simp [a, hp]

theorem root_zero_iff {V : Type*} (edge : V → V → Prop) (input phase : V → Bool) (root : V) :
    (∃ a b, Lift edge input phase a b ∧ b root = false) ↔ ¬ Forced edge input phase root := by
  constructor
  · rintro ⟨a, b, hLift, hRoot⟩ hForced
    have hb := forced_in_every_lift hLift hForced
    simp_all
  · intro notForced
    obtain ⟨a, b, hLift, exactB⟩ := minimal_lift edge input phase
    refine ⟨a, b, hLift, ?_⟩
    cases hb : b root
    · rfl
    · exact (notForced ((exactB root).mp hb)).elim

theorem cap_iff {V : Type*} (edge : V → V → Prop) (input phase : V → Bool) (root : V) (cap : Bool) :
    (∃ a b, Lift edge input phase a b ∧ (b root = true → cap = true)) ↔
      (Forced edge input phase root → cap = true) := by
  constructor
  · rintro ⟨a, b, hLift, hCap⟩ hForced
    exact hCap (forced_in_every_lift hLift hForced)
  · intro h
    obtain ⟨a, b, hLift, exactB⟩ := minimal_lift edge input phase
    exact ⟨a, b, hLift, fun hb => h ((exactB root).mp hb)⟩

theorem root_one_iff {V : Type*} (edge : V → V → Prop) (input phase : V → Bool) (root : V)
    (sink : ∀ v, ¬ edge root v) :
    (∃ a b, Lift edge input phase a b ∧ b root = true) ↔
      phase root = false ∨ (input root = false ∧ ∀ u, edge u root → ¬ Forced edge input phase u) := by
  classical
  constructor
  · rintro ⟨a, b, hLift, hRoot⟩
    cases hp : phase root
    · exact Or.inl rfl
    · have ha : a root = false := by
        have h := hLift.1 root
        cases hA : a root <;> simp_all
      refine Or.inr ⟨?_, ?_⟩
      · cases h : input root
        · rfl
        · have := hLift.2.1 root h
          simp [ha] at this
      · intro u step hForced
        have h := hLift.2.2 u root step (forced_in_every_lift hLift hForced)
        simp [ha] at h
  · intro h
    cases hp : phase root
    · refine ⟨fun _ => true, fun v => !phase v, ⟨?_, ?_, ?_⟩, by simp [hp]⟩
      · intro v
        change (true ^^ !phase v) = phase v
        simp
      · intro _ _
        rfl
      · intro _ _ _ _
        rfl
    · obtain ⟨hInput, hPre⟩ := h.resolve_left (by simp [hp])
      obtain ⟨a, b, hLift, exactB⟩ := minimal_lift edge input phase
      have preZero (u : V) (he : edge u root) : b u = false := by
        cases hb : b u
        · rfl
        · exact (hPre u he ((exactB u).mp hb)).elim
      refine ⟨Function.update a root false, Function.update b root true, ⟨?_, ?_, ?_⟩, by simp⟩
      · intro v
        by_cases e : v = root
        · simp [e, hp]
        · simpa [Function.update_of_ne e] using hLift.1 v
      · intro v hv
        have e : v ≠ root := by
          rintro rfl
          simp_all
        simpa [Function.update_of_ne e] using hLift.2.1 v hv
      · intro u v step hb
        have hu : u ≠ root := by
          rintro rfl
          exact sink v step
        have atU : b u = true := by simpa [Function.update_of_ne hu] using hb
        by_cases hv : v = root
        · subst v
          simp [preZero u step] at atU
        · simpa [Function.update_of_ne hv] using hLift.2.2 u v step atU

theorem cap_iff_closed {V : Type*} (edge : V → V → Prop)
    (input phase : V → Bool) (root : V) (cap : Bool) :
    (∃ a b : V → Bool,
      (∀ v, (a v ^^ b v) = phase v) ∧
      (∀ v, input v = true → a v = true) ∧
      (∀ u v, edge u v → b u = true → a v = true) ∧
      (b root = true → cap = true)) ↔
    ((∃ u, input u = true ∧ phase u = false ∧
      Relation.ReflTransGen (fun x y => edge x y ∧ phase y = false) u root) → cap = true) := by
  simpa only [Lift, Forced, and_assoc] using cap_iff edge input phase root cap

end ParityRelayFixedPhase

#print axioms ParityRelayFixedPhase.root_zero_iff
#print axioms ParityRelayFixedPhase.cap_iff
#print axioms ParityRelayFixedPhase.root_one_iff
#print axioms ParityRelayFixedPhase.cap_iff_closed
