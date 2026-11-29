import RelativeColorRobustMatching

namespace PEqualNP.ResolutionCover.MonotoneReal

open scoped BigOperators

variable {U : Type} {r : ℕ}

/-- The conjunction of the input bits read by an ordered tuple. -/
def tupleBits (x : U → Bool) (u : Fin r → U) : Bool :=
  decide (∀ i, x (u i) = true)

@[simp] theorem tupleBits_true (x : U → Bool) (u : Fin r → U) :
    tupleBits x u = true ↔ ∀ i, x (u i) = true := by
  simp [tupleBits]

theorem bitValue_tupleBits (x : U → Bool) (u : Fin r → U) :
    bitValue (tupleBits x u) = ∏ i, bitValue (x (u i)) := by
  classical
  by_cases all : ∀ i, x (u i) = true
  · simp [tupleBits, all, bitValue]
  · obtain ⟨i, bit⟩ := not_forall.mp all
    have off : x (u i) = false := Bool.eq_false_iff.mpr bit
    have zero : (∏ j, bitValue (x (u j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bitValue, off])
    rw [zero]
    simp [tupleBits, bitValue, all]

end PEqualNP.ResolutionCover.MonotoneReal
