import Mathlib
import PEqualNP.Defs.ProofComplexity

namespace IntervalPairSwitch

open PEqualNP.ProofComplexity

def clausesHold (guard a b c d x₀ x₁ y₀ y₁ : Bool) : Prop :=
  (guard = true ∨ b = true ∨ x₁ = true) ∧
  (guard = true ∨ c = false ∨ y₁ = true) ∧
  (guard = true ∨ x₀ = false ∨ y₀ = true) ∧
  (guard = true ∨ x₀ = true ∨ y₀ = false) ∧
  (guard = true ∨ x₁ = true ∨ y₁ = true) ∧
  (x₀ = true ∨ x₁ = true ∨ d = true) ∧
  (y₀ = true ∨ y₁ = true ∨ a = false)

def feasible (guard a b c d px py : Bool) : Prop :=
  ∃ x₀ x₁ y₀ y₁ : Bool, (x₀ ^^ x₁) = px ∧ (y₀ ^^ y₁) = py ∧
    clausesHold guard a b c d x₀ x₁ y₀ y₁

theorem old_full (a b c d px py : Bool) : feasible true a b c d px py := by
  refine ⟨true, !px, true, !py, ?_, ?_, ?_⟩
  · cases px <;> decide
  · cases py <;> decide
  · simp [clausesHold]

private theorem xor_eq_rephase (u v p : Bool) : (u ^^ v) = p ↔ v = (u ^^ p) := by
  cases u <;> cases v <;> cases p <;> decide

private theorem two_orientations (a b c d px py : Bool) : feasible false a b c d px py ↔
    clausesHold false a b c d false px false py ∨ clausesHold false a b c d true (!px) true (!py) := by
  constructor
  · rintro ⟨x₀, x₁, y₀, y₁, hx, hy, h⟩
    have h₁ := h.2.2.1
    have h₂ := h.2.2.2.1
    have he : x₀ = y₀ := by cases x₀ <;> cases y₀ <;> simp_all
    rw [(xor_eq_rephase _ _ _).mp hx, (xor_eq_rephase _ _ _).mp hy, ← he] at h
    cases h₀ : x₀
    · exact Or.inl (by simpa [h₀] using h)
    · exact Or.inr (by simpa [h₀] using h)
  · rintro (h | h)
    · exact ⟨false, px, false, py, by simp, by simp, h⟩
    · exact ⟨true, !px, true, !py, by simp, by simp, h⟩

theorem new_response : ∀ a b c d px py : Bool,
    (c = true → a = true) → (d = true → b = true) →
    (feasible false a b c d px py ↔
      if px = py then True else if px then a = false ∨ b = true else c = false ∨ d = true) := by
  intro a b c d px py
  rw [two_orientations]
  unfold clausesHold
  cases a <;> cases b <;> cases c <;> cases d <;> cases px <;> cases py <;> decide

theorem excluded_cut : ∀ a b c d px py : Bool,
    (c = true → a = true) → (d = true → b = true) →
    (¬ feasible false a b c d px py ↔
      (px = true ∧ py = false ∧ a = true ∧ b = false) ∨
      (px = false ∧ py = true ∧ c = true ∧ d = false)) := by
  intro a b c d px py h₁ h₂
  rw [new_response _ _ _ _ _ _ h₁ h₂]
  cases a <;> cases b <;> cases c <;> cases d <;> cases px <;> cases py <;> decide

inductive Vertex where
  | control | leftFirst | rightFirst | leftSecond | rightSecond | x | y
  deriving DecidableEq

abbrev Bit := Vertex × Bool

def raw (vertex : Vertex) (k s : Bool) : Literal Bit := ((vertex, k), s)

def guardLiteral : Literal Bit := raw .control false false

def configuration : Set (Clause Bit) :=
  { {guardLiteral, raw .rightFirst false true, raw .x true true},
    {guardLiteral, raw .leftSecond false false, raw .y true true},
    {guardLiteral, raw .x false false, raw .y false true},
    {guardLiteral, raw .x false true, raw .y false false},
    {guardLiteral, raw .x true true, raw .y true true},
    {raw .x false true, raw .x true true, raw .rightSecond false true},
    {raw .y false true, raw .y true true, raw .leftFirst false false} }

private theorem clauseSat_three (f : Bit → Bool) (P Q R : Literal Bit) :
    ClauseSat f {P, Q, R} ↔ f P.1 = P.2 ∨ f Q.1 = Q.2 ∨ f R.1 = R.2 := by
  simp [ClauseSat, or_and_right, exists_or]

theorem configuration_sat_iff (f : Bit → Bool) :
    Satisfies f configuration ↔ clausesHold (!(f (.control, false)))
      (f (.leftFirst, false)) (f (.rightFirst, false)) (f (.leftSecond, false)) (f (.rightSecond, false))
      (f (.x, false)) (f (.x, true)) (f (.y, false)) (f (.y, true)) := by
  simp [configuration, Satisfies, clauseSat_three, clausesHold, guardLiteral, raw, or_imp, forall_and]

structure Endpoints where
  leftFirst : Bool
  rightFirst : Bool
  leftSecond : Bool
  rightSecond : Bool

def contains (e : Endpoints) (chooseFirst : Bool) : Prop :=
  if chooseFirst then e.leftFirst = true ∧ e.rightFirst = false
  else e.leftSecond = true ∧ e.rightSecond = false

theorem coverage_iff_all_cuts_excluded (ends : I → U → Endpoints)
    (hleft : ∀ i u, (ends i u).leftSecond = true → (ends i u).leftFirst = true)
    (hright : ∀ i u, (ends i u).rightSecond = true → (ends i u).rightFirst = true) :
    (∃ choice : I → Bool, ∀ u : U, ∃ i : I, contains (ends i u) (choice i)) ↔
      ∃ px py : I → Bool, ∀ u : U, ∃ i : I,
        ¬ feasible false (ends i u).leftFirst (ends i u).rightFirst
          (ends i u).leftSecond (ends i u).rightSecond (px i) (py i) := by
  constructor
  · rintro ⟨choice, h⟩
    refine ⟨choice, fun i => !(choice i), ?_⟩
    intro u
    obtain ⟨i, hi⟩ := h u
    refine ⟨i, (excluded_cut _ _ _ _ _ _ (hleft i u) (hright i u)).mpr ?_⟩
    cases hc : choice i <;> simp [contains, hc] at hi ⊢ <;> exact hi
  · rintro ⟨px, py, h⟩
    refine ⟨px, ?_⟩
    intro u
    obtain ⟨i, hi⟩ := h u
    obtain ⟨hx, _, ha, hb⟩ | ⟨hx, _, hc, hd⟩ :=
      (excluded_cut _ _ _ _ _ _ (hleft i u) (hright i u)).mp hi
    · exact ⟨i, by simp [contains, hx, ha, hb]⟩
    · exact ⟨i, by simp [contains, hx, hc, hd]⟩

#print axioms old_full
#print axioms new_response
#print axioms excluded_cut
#print axioms configuration_sat_iff
#print axioms coverage_iff_all_cuts_excluded

end IntervalPairSwitch
