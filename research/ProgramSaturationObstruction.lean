import Mathlib

namespace PEqualNP.Research.ProgramSaturationObstruction

open scoped Classical

theorem rising_prefix_subsingleton {ι σ : Type*} [LinearOrder ι]
    (row : ι → σ → Bool)
    (horder : ∀ {i j}, i < j → ∀ a b, row i a ≤ row j b) :
    {i | (∃ a, row i a = false) ∧ (∃ b, row i b = true)}.Subsingleton := by
  intro i hi j hj
  rcases hi with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases hj with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h := horder hij b c
    rw [hb, hc] at h
    exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) h)
  · rfl
  · have h := horder hji d a
    rw [hd, ha] at h
    exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) h)

def highestCubic (row : Fin 8 → Bool) : Bool :=
  xor (xor (xor (row 0) (row 1)) (xor (row 2) (row 3)))
    (xor (xor (row 4) (row 5)) (xor (row 6) (row 7)))

private theorem cubic_crosses (row : Fin 8 → Bool) (h : highestCubic row = true) :
    (∃ a, row a = false) ∧ (∃ b, row b = true) := by
  constructor
  · by_contra hzero
    have hconstant (i : Fin 8) : row i = true := by
      cases heq : row i
      · exact False.elim (hzero ⟨i, heq⟩)
      · rfl
    simp [highestCubic, hconstant] at h
  · by_contra hone
    have hconstant (i : Fin 8) : row i = false := by
      cases heq : row i
      · rfl
      · exact False.elim (hone ⟨i, heq⟩)
    simp [highestCubic, hconstant] at h

theorem cubic_prefix_subsingleton {ι : Type*} [LinearOrder ι]
    (row : ι → Fin 8 → Bool)
    (horder : ∀ {i j}, i < j → ∀ a b, row i a ≤ row j b) :
    {i | highestCubic (row i) = true}.Subsingleton := by
  intro i hi j hj
  exact rising_prefix_subsingleton row horder (cubic_crosses (row i) hi)
    (cubic_crosses (row j) hj)

private theorem affine_square_zero (c a b : ZMod 2)
    (h : ∀ x y x' y' : ZMod 2,
      c + a * x + b * y = 1 → c + a * x' + b * y' = 1 → (x, y) = (x', y')) :
    ∀ x y : ZMod 2, c + a * x + b * y = 0 := by
  have hfinite : ∀ c' a' b' : ZMod 2,
      (∀ x y x' y' : ZMod 2,
        c' + a' * x + b' * y = 1 → c' + a' * x' + b' * y' = 1 → (x, y) = (x', y')) →
      ∀ x y : ZMod 2, c' + a' * x + b' * y = 0 := by decide
  exact hfinite c a b h

theorem coefficient_constant_below_saturation {κ : Type*} (base : κ → ZMod 2)
    (a b top : ZMod 2)
    (h : ∀ z (x y x' y' : ZMod 2),
      base z + a * x + b * y + top = 1 →
      base z + a * x' + b * y' + top = 1 → (x, y) = (x', y')) :
    ∀ z x y, base z + a * x + b * y = top := by
  intro z x y
  have hz := affine_square_zero (base z + top) a b
    (by
      intro x₁ y₁ x₂ y₂ h₁ h₂
      exact h z x₁ y₁ x₂ y₂ (by simpa [add_assoc, add_comm, add_left_comm] using h₁)
        (by simpa [add_assoc, add_comm, add_left_comm] using h₂)) x y
  have htwo : (2 : ZMod 2) = 0 := by decide
  linear_combination hz - top * htwo

theorem card_varying_prefixes {ι σ : Type*} [LinearOrder ι] [Fintype ι]
    (code : ι → σ → Nat) (lower upper : Nat)
    (hb : ∀ i a, lower ≤ code i a ∧ code i a ≤ upper)
    (horder : ∀ {i j}, i < j → ∀ a b, code i a ≤ code j b) :
    (Finset.univ.filter (fun i => ∃ a b, code i a < code i b)).card ≤ upper - lower := by
  classical
  let s := Finset.univ.filter (fun i => ∃ a b, code i a < code i b)
  change s.card ≤ upper - lower
  have existsPair (i : s) : ∃ a b, code i a < code i b :=
    (Finset.mem_filter.mp i.property).2
  let lo (i : s) := Classical.choose (existsPair i)
  let hi (i : s) := Classical.choose (Classical.choose_spec (existsPair i))
  have hlt (i : s) : code i (lo i) < code i (hi i) :=
    Classical.choose_spec (Classical.choose_spec (existsPair i))
  let embed (i : s) : Fin (upper - lower) := ⟨code i (lo i) - lower, by
    have hl := (hb i (lo i)).1
    have hu := (hb i (hi i)).2
    have hli := hlt i
    omega⟩
  have hmono : ∀ i j : s, i.val < j.val → embed i < embed j := by
    intro i j hij
    change code i (lo i) - lower < code j (lo j) - lower
    have hij' := horder hij (hi i) (lo j)
    have hli := hlt i
    have hl := (hb i (lo i)).1
    omega
  have hinj : Function.Injective embed := by
    intro i j he
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with hij | h | hji
    · exact False.elim ((ne_of_lt (hmono i j hij)) he)
    · exact h
    · exact False.elim ((ne_of_gt (hmono j i hji)) he)
  simpa using Fintype.card_le_of_injective embed hinj

theorem affine_cube_zero_of_small_support (c a b d : ZMod 2)
    (h : (Finset.univ.filter fun x : ZMod 2 × ZMod 2 × ZMod 2 =>
      c + a * x.1 + b * x.2.1 + d * x.2.2 = 1).card ≤ 3) :
    ∀ x y z : ZMod 2, c + a * x + b * y + d * z = 0 := by
  have hfinite : ∀ c' a' b' d' : ZMod 2,
      (Finset.univ.filter fun x : ZMod 2 × ZMod 2 × ZMod 2 =>
        c' + a' * x.1 + b' * x.2.1 + d' * x.2.2 = 1).card ≤ 3 →
      ∀ x y z : ZMod 2, c' + a' * x + b' * y + d' * z = 0 := by decide
  exact hfinite c a b d h

#print axioms rising_prefix_subsingleton
#print axioms cubic_prefix_subsingleton
#print axioms coefficient_constant_below_saturation
#print axioms card_varying_prefixes
#print axioms affine_cube_zero_of_small_support

end PEqualNP.Research.ProgramSaturationObstruction
