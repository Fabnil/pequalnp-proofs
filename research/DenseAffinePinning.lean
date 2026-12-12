import Mathlib

namespace PEqualNP.Research.DenseAffinePinning

theorem constant_of_more_than_half {V : Type*} [AddCommGroup V] [Fintype V]
    (linear : V →+ ZMod 2) (value : ZMod 2) (points : Finset V)
    (dense : Fintype.card V < 2 * points.card)
    (fixed : ∀ x ∈ points, linear x = value) :
    ∀ x, linear x = value := by
  classical
  have zero (v : V) : linear v = 0 := by
    by_contra nz
    let shifted := points.image (fun x => x + v)
    have count : shifted.card = points.card := by
      apply Finset.card_image_of_injective
      intro a b same
      exact add_right_cancel same
    have apart : Disjoint points shifted := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
      have same : value + linear v = value := by
        calc
          value + linear v = linear y + linear v := by rw [fixed y hy]
          _ = linear (y + v) := (map_add linear y v).symm
          _ = value := fixed (y + v) hx
      exact nz (add_left_cancel (same.trans (add_zero value).symm))
    have card := Finset.card_le_univ (points ∪ shifted)
    rw [Finset.card_union_of_disjoint apart, count] at card
    omega
  have nonempty : points.Nonempty := by
    by_contra no
    have empty := Finset.not_nonempty_iff_eq_empty.mp no
    simp [empty] at dense
  obtain ⟨x, hx⟩ := nonempty
  intro v
  rw [zero v, ← fixed x hx, zero x]

#print axioms constant_of_more_than_half

end PEqualNP.Research.DenseAffinePinning
