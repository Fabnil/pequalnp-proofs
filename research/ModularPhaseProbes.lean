import Mathlib

namespace PEqualNP.Research.ModularPhaseProbes

open scoped BigOperators

section Phase

variable {R X Y I J Ω A : Type*} [CommRing R] [Fintype I] [Fintype J]

def phase (probe : Ω → J → Y) (weight : J → R) (u : I → X → R) (v : I → Y → R)
    (χ : R → A) (ω : Ω) (x : X) : A :=
  χ (∑ j, weight j * ∑ i, u i x * v i (probe ω j))

def signature (probe : Ω → J → Y) (weight : J → R) (v : I → Y → R)
    (ω : Ω) (i : I) : R :=
  ∑ j, weight j * v i (probe ω j)

def decode (u : I → X → R) (χ : R → A) (code : I → R) (x : X) : A :=
  χ (∑ i, u i x * code i)

theorem phase_factorization (probe : Ω → J → Y) (weight : J → R)
    (u : I → X → R) (v : I → Y → R) (χ : R → A) :
    phase probe weight u v χ = decode u χ ∘ signature probe weight v := by
  funext ω x
  simp only [phase, Function.comp_apply, decode, signature, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

open scoped Classical in
/-- All the phase functions of the free input factor through one residue per summand. -/
theorem phase_image_card_le [Fintype Ω] [Fintype R]
    (probe : Ω → J → Y) (weight : J → R)
    (u : I → X → R) (v : I → Y → R) (χ : R → A) :
    (Finset.univ.image (phase probe weight u v χ)).card ≤
      Fintype.card R ^ Fintype.card I := by
  rw [phase_factorization, ← Finset.image_image]
  calc
    _ ≤ (Finset.univ.image (signature probe weight v)).card := Finset.card_image_le
    _ ≤ Fintype.card (I → R) := Finset.card_le_univ _
    _ = _ := by simp

end Phase

#print axioms phase_image_card_le

end PEqualNP.Research.ModularPhaseProbes
