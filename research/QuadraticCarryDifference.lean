import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.QuadraticCarryDifference

/-- Comparing two fixed low-bit slices of a quadratic leaves an affine expression
in the high bits. The high function contains the pure high terms, and the mixed
function gives the coefficients of the high/low cross terms. -/
theorem sliceDifference {I B K : Type*} [Fintype I] [Ring K]
    (high : (I → K) → K) (low : B → K) (mixed : I → B → K)
    (h : I → K) (b₀ b₁ : B) :
    (high h + low b₁ + ∑ i, mixed i b₁ * h i) -
        (high h + low b₀ + ∑ i, mixed i b₀ * h i) =
      low b₁ - low b₀ + ∑ i, (mixed i b₁ - mixed i b₀) * h i := by
  rw [show (∑ i, (mixed i b₁ - mixed i b₀) * h i) =
      (∑ i, mixed i b₁ * h i) - (∑ i, mixed i b₀ * h i) by
    simp only [sub_mul, Finset.sum_sub_distrib]]
  abel

/-- A common high/low quadratic part makes the high-state slope of the carry
difference independent of the clock. -/
theorem carrySlopeClockInvariant {T I B K : Type*} [Fintype I] [Ring K]
    (high : T → (I → K) → K) (low : T → B → K) (mixed : I → B → K)
    (t₀ t₁ : T) (h₀ h₁ : I → K) (b₀ b₁ : B)
    (f : T → (I → K) → B → K)
    (hf : ∀ t h b, f t h b = high t h + low t b + ∑ i, mixed i b * h i) :
    (f t₀ h₁ b₁ - f t₀ h₁ b₀) - (f t₀ h₀ b₁ - f t₀ h₀ b₀) =
      (f t₁ h₁ b₁ - f t₁ h₁ b₀) - (f t₁ h₀ b₁ - f t₁ h₀ b₀) := by
  simp only [hf, sliceDifference]
  abel

/-- Two nonzero affine coefficients cannot give only two values when one of
them has nonzero double. This is used in odd characteristic on the highest
still-unchecked output bit of an ordered adjacent pair. -/
theorem fourCornersNotTwo {G : Type*} [AddCommGroup G]
    (a b c p q : G) (ha : a ≠ 0) (hb : b ≠ 0) (h2 : a + a ≠ 0)
    (hc : c = p ∨ c = q) (hca : c + a = p ∨ c + a = q)
    (hcb : c + b = p ∨ c + b = q)
    (hcab : c + a + b = p ∨ c + a + b = q) : False := by
  have other (x y : G) (hx : x = p ∨ x = q) (hy : y = p ∨ y = q)
      (hxc : x ≠ c) (hyc : y ≠ c) : x = y := by
    rcases hc with hcp | hcq
    · have hxq := hx.resolve_left (fun hxp => hxc (hxp.trans hcp.symm))
      have hyq := hy.resolve_left (fun hyp => hyc (hyp.trans hcp.symm))
      exact hxq.trans hyq.symm
    · have hxp := hx.resolve_right (fun hxq => hxc (hxq.trans hcq.symm))
      have hyp := hy.resolve_right (fun hyq => hyc (hyq.trans hcq.symm))
      exact hxp.trans hyp.symm
  have hac : c + a ≠ c := by
    intro h
    exact ha (add_left_cancel (show c + a = c + 0 by simpa using h))
  have hbc : c + b ≠ c := by
    intro h
    exact hb (add_left_cancel (show c + b = c + 0 by simpa using h))
  have hab : a = b := add_left_cancel (other _ _ hca hcb hac hbc)
  subst b
  have hsumc : c + a + a ≠ c := by
    intro h
    exact h2 (add_left_cancel (show c + (a + a) = c + 0 by
      simpa [add_assoc] using h))
  have hsum : c + a + a = c + a := other _ _ hcab hca hsumc hac
  exact ha (add_left_cancel (show (c + a) + a = (c + a) + 0 by simpa using hsum))

end PEqualNP.Research.QuadraticCarryDifference

#print axioms PEqualNP.Research.QuadraticCarryDifference.sliceDifference
#print axioms PEqualNP.Research.QuadraticCarryDifference.carrySlopeClockInvariant
#print axioms PEqualNP.Research.QuadraticCarryDifference.fourCornersNotTwo
