import Mathlib

namespace PEqualNP.Research.TaggedDegreeMass

inductive ReaderShape where
  | leaf
  | split (zero one : ReaderShape)

def depth : ReaderShape → ℕ
  | .leaf => 0
  | .split zero one => max (depth zero) (depth one) + 1

/-- Triangle-inequality envelope for each homogeneous coefficient mass
in the read-tree expansion `p = p₀ + x (p₁ - p₀)`. -/
def slice : ReaderShape → ℕ → ℕ
  | .leaf, 0 => 1
  | .leaf, _ + 1 => 0
  | .split zero _, 0 => slice zero 0
  | .split zero one, r + 1 => slice zero (r + 1) + slice zero r + slice one r

theorem slice_bound (reader : ReaderShape) (d r : ℕ) (fits : depth reader ≤ d) :
    slice reader r ≤ 2 ^ r * Nat.choose d r := by
  induction d generalizing reader r with
  | zero =>
    cases reader with
    | leaf => cases r <;> simp [slice]
    | split left right => simp [depth] at fits
  | succ d ih =>
    cases reader with
    | leaf => cases r <;> simp [slice]
    | split left right =>
      have leftFits : depth left ≤ d := by
        have h := le_max_left (depth left) (depth right)
        simp only [depth] at fits
        omega
      have rightFits : depth right ≤ d := by
        have h := le_max_right (depth left) (depth right)
        simp only [depth] at fits
        omega
      cases r with
      | zero => simpa [slice] using ih left 0 leftFits
      | succ r =>
        calc
          slice (.split left right) (r + 1) ≤
              2 ^ (r + 1) * Nat.choose d (r + 1) +
                2 ^ r * Nat.choose d r + 2 ^ r * Nat.choose d r :=
            Nat.add_le_add (Nat.add_le_add (ih left (r + 1) leftFits)
              (ih left r leftFits)) (ih right r rightFits)
          _ = 2 ^ (r + 1) * Nat.choose (d + 1) (r + 1) := by
            rw [Nat.choose_succ_succ, pow_succ]
            ring

/-- An odd barycentric support cannot lie in both parts of a partition
of an affine frame. -/
theorem odd_subframe_support_disjoint {I : Type*} (left right : Set I)
    (disjoint : Disjoint left right) (coords : Finset I) (odd : Odd coords.card)
    (inLeft : (coords : Set I) ⊆ left) (inRight : (coords : Set I) ⊆ right) : False := by
  have positive : 0 < coords.card := by obtain ⟨r, hr⟩ := odd; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp positive
  exact Set.disjoint_left.mp disjoint (inLeft hi) (inRight hi)

end PEqualNP.Research.TaggedDegreeMass

#print axioms PEqualNP.Research.TaggedDegreeMass.slice_bound
#print axioms PEqualNP.Research.TaggedDegreeMass.odd_subframe_support_disjoint
