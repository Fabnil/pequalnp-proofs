import Std

namespace FreshHighFeedback

def lowStep (ell : Bool) (r : Nat) : Nat :=
  let u := r.testBit 1
  let v := r.testBit 0
  (if ell then u || v else u && v).toNat

def firstOne (ell : Bool) : Nat :=
  if ell then 1 else 3

theorem lowThreshold (ell : Bool) (r : Fin 4) :
    lowStep ell r.val = 1 ↔ firstOne ell ≤ r.val := by
  revert r ell
  decide +kernel

def update (ell : Nat → Bool) (x : Nat) : Nat :=
  2 * (x / 4) + lowStep (ell (x / 4)) (x % 4)

theorem oddThreshold (ell : Nat → Bool) (m x : Nat) :
    2 * m + 1 ≤ update ell x ↔ 4 * m + firstOne (ell m) ≤ x := by
  have low_bound : lowStep (ell (x / 4)) (x % 4) ≤ 1 := by
    unfold lowStep
    exact Bool.toNat_le _
  have first_bound : 1 ≤ firstOne (ell m) ∧ firstOne (ell m) ≤ 3 := by
    unfold firstOne
    split <;> decide
  unfold update
  by_cases less : x / 4 < m
  · have hleft : ¬ 2 * m + 1 ≤ 2 * (x / 4) + lowStep (ell (x / 4)) (x % 4) := by omega
    have hright : ¬ 4 * m + firstOne (ell m) ≤ x := by omega
    simp [hleft, hright]
  · by_cases greater : m < x / 4
    · have hleft : 2 * m + 1 ≤ 2 * (x / 4) + lowStep (ell (x / 4)) (x % 4) := by omega
      have hright : 4 * m + firstOne (ell m) ≤ x := by omega
      simp [hleft, hright]
    · have eq_block : x / 4 = m := by omega
      rw [eq_block] at low_bound ⊢
      have hlocal := lowThreshold (ell m) (⟨x % 4, Nat.mod_lt x (by decide)⟩ : Fin 4)
      change lowStep (ell m) (x % 4) = 1 ↔ firstOne (ell m) ≤ x % 4 at hlocal
      constructor
      · intro h
        have hv : lowStep (ell m) (x % 4) = 1 := by omega
        have hz := hlocal.mp hv
        omega
      · intro h
        have hv : firstOne (ell m) ≤ x % 4 := by omega
        have hz := hlocal.mpr hv
        omega

end FreshHighFeedback

#print axioms FreshHighFeedback.lowThreshold
#print axioms FreshHighFeedback.oddThreshold
