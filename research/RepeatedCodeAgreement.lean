import DistanceCode

namespace PEqualNP.PaddedClique.DistanceCode

/-- Repeating each coordinate equally preserves the relative disagreement bound. -/
theorem repeated_agreement_le {m : ℕ} {J : Type} [Fintype J] (x y : Fin m → Bool)
    (apart : m≤4*distance x y) :
    4*(Finset.univ.filter (fun i : Fin m × J => x i.1 = y i.1)).card ≤
      3*Fintype.card (Fin m × J) := by
  classical
  let agreement := (Finset.univ : Finset (Fin m)).filter (fun i => x i = y i)
  have partition : agreement.card + distance x y = m := by
    simpa [agreement, distance] using
      Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin m))) (fun i => x i=y i)
  have fraction : 4*agreement.card ≤ 3*m := by omega
  have mask : Finset.univ.filter (fun i : Fin m × J => x i.1 = y i.1) =
      agreement.product Finset.univ := by
    ext i
    simp [Finset.mem_product, agreement]
  have productCard : (agreement.product (Finset.univ : Finset J)).card =
      agreement.card*(Finset.univ : Finset J).card := Finset.card_product _ _
  rw [mask, productCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (Fintype.card J) fraction

end PEqualNP.PaddedClique.DistanceCode
