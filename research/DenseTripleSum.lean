import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

namespace PEqualNP.Research

/-- An affinely generating half of a finite group of exponent two is a
three-fold additive basis. Pair sums generate the direction of its affine hull. -/
theorem exists_three_mem_sum_eq_of_half_card
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h₂ : ∀ x : G, x + x = 0) (S : Finset G)
    (dense : Fintype.card G ≤ 2 * S.card)
    (generates : AddSubgroup.closure {u | ∃ a ∈ S, ∃ b ∈ S, a + b = u} = ⊤)
    (z : G) : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = z := by
  by_contra absent
  have cancelTwice (x u : G) : x + u + u = x := by
    rw [add_assoc, h₂, add_zero]
  have equalCompl (a : G) (ha : a ∈ S) :
      S.image (fun x => x + (z + a)) = Sᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_compl.mpr
      intro hc
      apply absent
      refine ⟨a, ha, b, hb, b + (z + a), hc, ?_⟩
      calc
        _ = z + (a + a) + (b + b) := by abel
        _ = z := by rw [h₂, h₂, add_zero, add_zero]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
      have hc := Finset.card_add_card_compl S
      omega
  have flipMem (a : G) (ha : a ∈ S) (x : G) :
      x + (z + a) ∈ S ↔ x ∉ S := by
    rw [← Finset.mem_compl, ← equalCompl a ha, Finset.mem_image]
    constructor
    · intro h
      exact ⟨x + (z + a), h, cancelTwice x (z + a)⟩
    · rintro ⟨b, hb, heq⟩
      rwa [← heq, cancelTwice]
  let periods : AddSubgroup G :=
    { carrier := {u | ∀ x : G, x + u ∈ S ↔ x ∈ S}
      zero_mem' := fun x => by rw [add_zero]
      add_mem' := by
        intro u v hu hv x
        rw [← add_assoc, hv (x + u), hu x]
      neg_mem' := by
        intro u hu x
        have h := (hu (x + -u)).symm
        simpa [add_assoc] using h }
  have pairPeriods : {u | ∃ a ∈ S, ∃ b ∈ S, a + b = u} ⊆ periods := by
    rintro _ ⟨a, ha, b, hb, rfl⟩ x
    have twiceFlip := (flipMem b hb (x + (z + a))).trans
      (not_congr (flipMem a ha x))
    have commute : x + (z + a) + (z + b) = x + (a + b) := by
      calc
        _ = x + (a + b) + (z + z) := by abel
        _ = _ := by rw [h₂, add_zero]
    simpa [commute] using twiceFlip
  have allPeriods : (⊤ : AddSubgroup G) ≤ periods := by
    rw [← generates]
    exact (AddSubgroup.closure_le periods).mpr pairPeriods
  have groupPositive : 0 < Fintype.card G := Fintype.card_pos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hPeriod : z + a ∈ periods := allPeriods (by trivial)
  have hz : z ∈ S := by
    have port : a + (z + a) ∈ S := (hPeriod a).mpr ha
    have eq : a + (z + a) = z := by
      rw [add_left_comm, h₂, add_zero]
    rwa [eq] at port
  exact absent ⟨z, hz, a, ha, a, ha, cancelTwice z a⟩

end PEqualNP.Research

#print axioms PEqualNP.Research.exists_three_mem_sum_eq_of_half_card
