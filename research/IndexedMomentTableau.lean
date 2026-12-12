import Mathlib

open Finset

namespace IndexedMomentTableau

def orient (positive : Bool) (x : ℝ) : ℝ :=
  if positive then x else 1 - x

def inUnit (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def tagTotal (positive : Bool) (k : ℕ) (h : ℝ) : ℝ :=
  if positive then h else k + 1 - h

def residue {ι : Type*} (s : Finset ι) (X : ι → ℝ)
    (positive : Bool) (h : ℝ) : ℝ :=
  tagTotal positive s.card h - ∑ v ∈ s, orient positive (X v)

theorem oriented_residue {ι : Type*} (s : Finset ι) (X : ι → ℝ)
    (positive : Bool) (h : ℝ) :
    residue s X positive h = orient positive (h - ∑ v ∈ s, X v) := by
  cases positive
  · simp [residue, tagTotal, orient, sum_sub_distrib]
    ring
  · simp [residue, tagTotal, orient]

theorem interval_orient (positive : Bool) (x : ℝ) :
    inUnit (orient positive x) ↔ inUnit x := by
  cases positive <;> simp [orient, inUnit]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

/-- The two shared-axis tests force exact agreement even for fractional labels. -/
theorem two_tag_tests {ι : Type*} (s : Finset ι) (X : ι → ℝ)
    (sign₀ sign₁ : Bool) :
    (inUnit (residue s X sign₀ 1) ∧ inUnit (residue s X sign₁ 2)) ↔
      ∑ v ∈ s, X v = 1 := by
  rw [oriented_residue, oriented_residue, interval_orient, interval_orient]
  unfold inUnit
  constructor
  · rintro ⟨⟨h, _⟩, ⟨_, g⟩⟩
    linarith
  · intro h
    rw [h]
    norm_num

theorem singleton_pin (positive value : Bool) (x : ℝ) (hx : inUnit x) :
    inUnit (orient positive ((if value then 2 else 0) - x)) ↔
      x = (if value then 1 else 0) := by
  rw [interval_orient]
  unfold inUnit at *
  cases value <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    constructor
    · rintro ⟨h, g⟩
      linarith
    · intro h
      rw [h]
      norm_num

section Ports

variable {V : Type*}

theorem port_forced (p : Bool → Bool → V) (x : Bool → V)
    (shared : ∀ b i j, p b i = p b j)
    (mux : ∀ i, p i i = x i) (b i : Bool) : p b i = x b :=
  (shared b i b).trans (mux b)

theorem hypercube_port {I : Type*} [DecidableEq I] (j : I)
    (p : Bool → (I → Bool) → V) (x : (I → Bool) → V)
    (shared : ∀ b a a', (∀ k, k ≠ j → a k = a' k) → p b a = p b a')
    (mux : ∀ a, p (a j) a = x a) (b : Bool) (a : I → Bool) :
    p b a = x (Function.update a j b) := by
  have h := shared b a (Function.update a j b) (by
    intro k hk
    simp [Function.update_of_ne hk])
  rw [h]
  simpa using mux (Function.update a j b)

end Ports

/-- A flag vector is a probability distribution on the four inputs.
Its output is the probability of the OR. -/
def gate (x y z h00 h01 h10 h11 : ℝ) : Prop :=
  0 ≤ h00 ∧ 0 ≤ h01 ∧ 0 ≤ h10 ∧ 0 ≤ h11 ∧
  h00 + h01 + h10 + h11 = 1 ∧ h10 + h11 = x ∧ h01 + h11 = y ∧ h00 + z = 1

theorem gate_integral_inputs (x y z h00 h01 h10 h11 : ℝ)
    (g : gate x y z h00 h01 h10 h11)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    h00 = (1-x)*(1-y) ∧ h01 = (1-x)*y ∧
      h10 = x*(1-y) ∧ h11 = x*y ∧ z = 1-(1-x)*(1-y) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := g
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  all_goals exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Effective even if the disabled branch still contains fractional state. -/
theorem gate_first_clamped (y z h00 h01 h10 h11 : ℝ)
    (g : gate 1 y z h00 h01 h10 h11) : z = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := g
  linarith

theorem gate_second_clamped (x z h00 h01 h10 h11 : ℝ)
    (g : gate x 1 z h00 h01 h10 h11) : z = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := g
  linarith

theorem gate_first_zero (y z h00 h01 h10 h11 : ℝ)
    (g : gate 0 y z h00 h01 h10 h11) : z = y := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := g
  linarith

theorem gate_second_zero (x z h00 h01 h10 h11 : ℝ)
    (g : gate x 0 z h00 h01 h10 h11) : z = x := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := g
  linarith

def isOr (x y z : ℝ) : Prop :=
  ∃ a b c d, gate x y z a b c d

def isAnd (x y z : ℝ) : Prop :=
  isOr (1-x) (1-y) (1-z)

theorem mux_exact (control : Bool) (x y p q z : ℝ)
    (hp : isAnd (if control then 1 else 0) x p)
    (hq : isAnd (if control then 0 else 1) y q)
    (hz : isOr p q z) : z = if control then x else y := by
  obtain ⟨a, b, c, d, ha⟩ := hp
  obtain ⟨e, f, g, h, he⟩ := hq
  obtain ⟨i, j, k, l, hi⟩ := hz
  cases control <;> norm_num at ha he ⊢
  · have hp0 : p = 0 := by linarith only [gate_first_clamped _ _ _ _ _ _ ha]
    have hqy : q = y := by linarith only [gate_first_zero _ _ _ _ _ _ he]
    rw [hp0, hqy] at hi
    exact gate_first_zero _ _ _ _ _ _ hi
  · have hpx : p = x := by linarith only [gate_first_zero _ _ _ _ _ _ ha]
    have hq0 : q = 0 := by linarith only [gate_first_clamped _ _ _ _ _ _ he]
    rw [hpx, hq0] at hi
    exact gate_second_zero _ _ _ _ _ _ hi

/-- The switch is off in every integral assignment. In a half-integral
assignment it can disable the computation without affecting any pin. -/
theorem half_switch (x b : ℝ) (hx : x = 0 ∨ x = 1) (hb : inUnit b)
    (he : x + x + (1-b) = 1) : x = 0 ∧ b = 0 := by
  unfold inUnit at hb
  rcases hx with rfl | rfl
  · exact ⟨rfl, by linarith⟩
  · exfalso
    linarith

theorem switch_relaxed :
    inUnit (1/2) ∧ (1/2 : ℝ) + 1/2 + (1 - 1) = 1 := by
  norm_num [inUnit]

end IndexedMomentTableau
