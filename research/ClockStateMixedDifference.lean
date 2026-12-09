import Mathlib

namespace PEqualNP.Research.ClockStateMixedDifference

/-- The mixed difference of the four corners of a rectangle. -/
def rectangle {A B G : Type*} [AddCommGroup G] (f : A → B → G)
    (x₀ x₁ : A) (y₀ y₁ : B) : G :=
  f x₁ y₁ - f x₁ y₀ - f x₀ y₁ + f x₀ y₀

/-- Terms involving at most one of the two state coordinates cancel. -/
theorem rectangle_separable {A B G : Type*} [AddCommGroup G]
    (q : A → B → G) (a : A → G) (b : B → G) (c : G)
    (x₀ x₁ : A) (y₀ y₁ : B) :
    rectangle (fun x y => q x y + a x + b y + c) x₀ x₁ y₀ y₁ =
      rectangle q x₀ x₁ y₀ y₁ := by
  simp only [rectangle, sub_eq_add_neg, neg_add_rev]
  abel

/-- A shared two-coordinate term gives the same mixed state difference at every clock value. -/
theorem rectangle_independent_of_clock {T A B G : Type*} [AddCommGroup G]
    (q : A → B → G) (a : T → A → G) (b : T → B → G) (c : T → G)
    (t t' : T) (x₀ x₁ : A) (y₀ y₁ : B) :
    rectangle (fun x y => q x y + a t x + b t y + c t) x₀ x₁ y₀ y₁ =
      rectangle (fun x y => q x y + a t' x + b t' y + c t') x₀ x₁ y₀ y₁ := by
  rw [rectangle_separable, rectangle_separable]

/-- One separable clock fibre certifies zero mixed difference at all clock values. -/
theorem rectangle_zero_from_one_fibre {T A B G : Type*} [AddCommGroup G]
    (q : A → B → G) (a : T → A → G) (b : T → B → G) (c : T → G)
    (t₀ : T) (a₀ : A → G) (b₀ : B → G)
    (h : ∀ x y, q x y + a t₀ x + b t₀ y + c t₀ = a₀ x + b₀ y)
    (t : T) (x₀ x₁ : A) (y₀ y₁ : B) :
    rectangle (fun x y => q x y + a t x + b t y + c t) x₀ x₁ y₀ y₁ = 0 := by
  rw [rectangle_independent_of_clock q a b c t t₀]
  unfold rectangle
  simp only [h]
  abel

end PEqualNP.Research.ClockStateMixedDifference
