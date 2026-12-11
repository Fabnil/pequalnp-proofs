import Mathlib

namespace ParityPairWeight

/-- Four raw implications put both inner bits between the two outer bits. -/
def Between (u₀ u₁ v₀ v₁ : Bool) : Prop :=
  (v₀ = true → u₀ = true) ∧ (v₀ = true → u₁ = true) ∧
    (u₀ = true → v₁ = true) ∧ (u₁ = true → v₁ = true)

def lift (u p : Bool) : Bool × Bool := (u && !p, u || p)

theorem lift_iff (u₀ u₁ p : Bool) (v : Bool × Bool) :
    (Between u₀ u₁ v.1 v.2 ∧ Bool.xor v.1 v.2 = p) ↔
      (u₀ = u₁ ∨ p = true) ∧ v = lift u₀ p := by
  obtain ⟨v₀, v₁⟩ := v
  unfold Between lift
  cases u₀ <;> cases u₁ <;> cases v₀ <;> cases v₁ <;> cases p <;> decide

theorem unique_lift (u₀ u₁ p : Bool) :
    (∃! v : Bool × Bool, Between u₀ u₁ v.1 v.2 ∧ Bool.xor v.1 v.2 = p) ↔
      u₀ = u₁ ∨ p = true := by
  constructor
  · rintro ⟨v, hv, _⟩
    exact ((lift_iff u₀ u₁ p v).mp hv).1
  · intro h
    exact ⟨lift u₀ p, (lift_iff u₀ u₁ p _).mpr ⟨h, rfl⟩,
      fun v hv => ((lift_iff u₀ u₁ p v).mp hv).2⟩

/-- Negating the second inner bit shifts which inner parity can have an even outer lift. -/
theorem signed_lift_iff (u₀ u₁ sign p : Bool) (v : Bool × Bool) :
    (Between u₀ (Bool.xor u₁ sign) v.1 v.2 ∧ Bool.xor v.1 v.2 = p) ↔
      (Bool.xor u₀ u₁ = sign ∨ p = true) ∧ v = lift u₀ p := by
  rw [lift_iff]
  have h : u₀ = Bool.xor u₁ sign ↔ Bool.xor u₀ u₁ = sign := by
    cases u₀ <;> cases u₁ <;> cases sign <;> decide
  simp only [h]

/-- The same construction is equality in the even mode and imposes no equality in the odd mode. -/
theorem equality_switch (x y p : Bool) :
    (∃ r₀ r₁, Between x y r₀ r₁ ∧ Bool.xor r₀ r₁ = p) ↔
      p = true ∨ x = y := by
  constructor
  · rintro ⟨r₀, r₁, hr, hp⟩
    exact (((lift_iff x y p (r₀, r₁)).mp ⟨hr, hp⟩).1).symm
  · intro h
    have hw := (lift_iff x y p (lift x p)).mpr ⟨h.symm, rfl⟩
    exact ⟨(lift x p).1, (lift x p).2, hw⟩

/-- Independent copies admit one joint lift precisely for the allowed target phase vectors. -/
theorem many_signed_lifts {I : Type*} (u₀ u₁ sign : Bool) (p : I → Bool) :
    (∃! v : I → Bool × Bool, ∀ i,
      Between u₀ (Bool.xor u₁ sign) (v i).1 (v i).2 ∧ Bool.xor (v i).1 (v i).2 = p i) ↔
      ∀ i, Bool.xor u₀ u₁ = sign ∨ p i = true := by
  constructor
  · rintro ⟨v, hv, _⟩ i
    exact ((signed_lift_iff u₀ u₁ sign (p i) (v i)).mp (hv i)).1
  · intro h
    refine ⟨fun i => lift u₀ (p i), ?_, ?_⟩
    · intro i
      exact (signed_lift_iff u₀ u₁ sign (p i) _).mpr ⟨h i, rfl⟩
    · intro v hv
      funext i
      exact ((signed_lift_iff u₀ u₁ sign (p i) (v i)).mp (hv i)).2

theorem phase_vector_count (I : Type*) [Fintype I] [DecidableEq I] (u₀ u₁ sign : Bool) :
    ((Finset.univ : Finset (I → Bool)).filter
      (fun p => ∀ i, Bool.xor u₀ u₁ = sign ∨ p i = true)).card =
      if Bool.xor u₀ u₁ = sign then 2 ^ Fintype.card I else 1 := by
  by_cases hs : Bool.xor u₀ u₁ = sign
  · simp [hs]
  · have allTrue : (Finset.univ.filter (fun p : I → Bool => ∀ i,
        Bool.xor u₀ u₁ = sign ∨ p i = true)) = {fun _ => true} := by
      ext p
      simp [hs, funext_iff]
    rw [allTrue]
    simp [hs]

end ParityPairWeight

#print axioms ParityPairWeight.lift_iff
#print axioms ParityPairWeight.unique_lift
#print axioms ParityPairWeight.signed_lift_iff
#print axioms ParityPairWeight.equality_switch
#print axioms ParityPairWeight.many_signed_lifts
#print axioms ParityPairWeight.phase_vector_count
