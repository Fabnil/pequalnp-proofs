import RoundedBandNegationUpper

namespace PEqualNP.ResolutionCover.SliceComparator

/-- Exact arity of the binary recursive-majority construction with a fresh
copy of a u-input seed at every internal vertex and leaf. -/
def amplificationArity (u t : ℕ) : ℕ := u*(2^(t+1)-1)

theorem rounded_band_amplification_parameters (u t : ℕ) (positive : 0 < u) :
    amplificationArity u t/(2*u) = 2^t-1 ∧
      roundedBandSize (amplificationArity u t) (2*u) = 2*amplificationArity u t-1 := by
  let m := amplificationArity u t
  have two : 0 < 2*u := by omega
  have power : 0 < (2 : ℕ)^t := pow_pos (by decide) _
  have odd : 2^(t+1)-1 = 2*(2^t-1)+1 := by rw [pow_succ]; omega
  have split : m = u+(2*u)*(2^t-1) := by dsimp [m,amplificationArity]; rw [odd]; ring
  have small : u < 2*u := by omega
  have quotient : m/(2*u) = 2^t-1 := calc
    _ = (u+2*u*(2^t-1))/(2*u) := by rw [← split]
    _ = u/(2*u)+(2^t-1) := Nat.add_mul_div_left _ _ two
    _ = _ := by rw [Nat.div_eq_of_lt small, Nat.zero_add]
  refine ⟨quotient,?_⟩
  change roundedBandSize m (2*u) = 2*m-1
  rw [roundedBandSize_eq m (2*u) two, quotient]
  omega

/-- At the arity of recursive-majority amplification, the band adds
fewer than m bits and keeps the exact NOT budget used by the lower bound. -/
theorem rounded_band_amplification_lower {u t a L : ℕ} (positive : 0 < u)
    {f : (Fin (amplificationArity u t) → Bool) → Bool}
    {F : (Fin (roundedBandSize (amplificationArity u t) (2*u)) → Bool) → Bool}
    (hard : ∀ s, NegationComputes s t f → L ≤ s) (compiled : MonotoneComputes a F)
    (correct : ∀ Y, OnHammingBand (2*u*(amplificationArity u t/(2*u))) (2*u-1) Y →
      F Y = roundedBandLift (2*u) f Y) :
    L ≤ a+amplificationArity u t*(amplificationArity u t-1)+4*(2^t-1) := by
  obtain ⟨quotient,_⟩ := rounded_band_amplification_parameters u t positive
  have power : 0 < (2 : ℕ)^t := pow_pos (by decide) _
  have cap : amplificationArity u t/(2*u) < 2^t := by rw [quotient]; omega
  have bound := rounded_band_monotone_lower (by omega : 0 < 2*u) cap hard compiled correct
  simpa only [quotient] using bound

end PEqualNP.ResolutionCover.SliceComparator
