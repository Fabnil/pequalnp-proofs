import Mathlib

namespace PhasePromise

def InInterval (left right bit : Bool) : Prop :=
  (left = true → bit = true) ∧ (bit = true → right = true)

/-- For each index there are four implication clauses placing the input bit
and the output bit between the two raw rails. -/
def RawModel {I : Type} (input : I → Bool) (output : Bool) (left right : I → Bool) : Prop :=
  ∀ i, InInterval (left i) (right i) (input i) ∧ InInterval (left i) (right i) output

private theorem equal_of_closed (a b x t : Bool) :
    (a ^^ b) = false ∧ InInterval a b x ∧ InInterval a b t → x = t := by
  unfold InInterval
  cases a <;> cases b <;> cases x <;> cases t <;> decide

/-- Free intervals have phase one. Phase zero forces the endpoint and both
bits to agree, and this is the only condition on the public bits. -/
theorem rawModel_iff {I : Type} (input phase : I → Bool) (output : Bool) :
    (∃ left right : I → Bool, RawModel input output left right ∧
      ∀ i, (left i ^^ right i) = phase i) ↔ ∀ i, phase i = false → input i = output := by
  constructor
  · rintro ⟨left, right, model, hphase⟩ i hi
    exact equal_of_closed _ _ _ _ ⟨(hphase i).trans hi, model i⟩
  · intro h
    let left (i : I) := if phase i then false else input i
    let right (i : I) := if phase i then true else input i
    refine ⟨left, right, ?_, ?_⟩
    · intro i
      cases hp : phase i with
      | false => simp [left, right, hp, InInterval, ← h i hp]
      | true => simp [left, right, hp, InInterval]
    · intro i
      cases hp : phase i <;> simp [left, right, hp]

/-- A unique zero in the phase word makes the raw construction a total and
deterministic multiplexer on its entire Boolean state space. -/
theorem unique_zero_iff {I : Type} (input phase : I → Bool) (output : Bool) (j : I)
    (unique : ∀ i, phase i = false ↔ i = j) :
    (∃ left right : I → Bool, RawModel input output left right ∧
      ∀ i, (left i ^^ right i) = phase i) ↔ output = input j := by
  rw [rawModel_iff]
  constructor
  · intro h
    exact (h j ((unique j).2 rfl)).symm
  · intro h i hi
    rw [(unique i).1 hi, h]

end PhasePromise

#print axioms PhasePromise.rawModel_iff
#print axioms PhasePromise.unique_zero_iff
