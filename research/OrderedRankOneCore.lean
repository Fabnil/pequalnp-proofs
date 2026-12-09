import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.OrderedRankOneCore

/-- A nonexpansive map preserving the width of an interval is a translation there. -/
theorem same_shift_of_exact_span (f : ℕ → ℕ)
    (contract : ∀ x y, x ≤ y → f y + x ≤ f x + y)
    (l u x z : ℕ) (hx : l ≤ x ∧ x ≤ u) (hz : l ≤ z ∧ z ≤ u)
    (span : f u + l = f l + u) :
    f x + z = f z + x := by
  have hx₁ := contract l x hx.1
  have hx₂ := contract x u hx.2
  have hz₁ := contract l z hz.1
  have hz₂ := contract z u hz.2
  omega

def follow (letters : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => letters t (follow letters t x)

private theorem monotone_follow (letters : ℕ → ℕ → ℕ)
    (mono : ∀ i, Monotone (letters i)) (t : ℕ) : Monotone (follow letters t) := by
  induction t with
  | zero => exact monotone_id
  | succ t ih => exact (mono t).comp ih

private theorem contract_follow (letters : ℕ → ℕ → ℕ)
    (mono : ∀ i, Monotone (letters i))
    (contract : ∀ i x y, x ≤ y → letters i y + x ≤ letters i x + y)
    (t x y : ℕ) (h : x ≤ y) : follow letters t y + x ≤ follow letters t x + y := by
  induction t with
  | zero => simp [follow, Nat.add_comm]
  | succ t ih =>
    have next := contract t (follow letters t x) (follow letters t y)
      (monotone_follow letters mono t h)
    simp only [follow]
    omega

private theorem follow_within (letters : ℕ → ℕ → ℕ) (N : ℕ)
    (within : ∀ i x, x ≤ N → letters i x ≤ N) (t x : ℕ) (hx : x ≤ N) :
    follow letters t x ≤ N := by
  induction t with
  | zero => exact hx
  | succ t ih => exact within t _ ih

/-- On a chain losing at most one edge, the trajectory from any interior
state is exactly the sum of the letters' displacements at that fixed state. -/
theorem interior_displacement_eq_sum (letters : ℕ → ℕ → ℕ) (N T z : ℕ)
    (mono : ∀ i, Monotone (letters i))
    (contract : ∀ i x y, x ≤ y → letters i y + x ≤ letters i x + y)
    (within : ∀ i x, x ≤ N → letters i x ≤ N)
    (oneLoss : ∀ t ≤ T, follow letters t 0 + N ≤ follow letters t N + 1)
    (interior : 0 < z ∧ z < N) :
    (follow letters T z : ℤ) = (z : ℤ) +
      ∑ i ∈ Finset.range T, ((letters i z : ℤ) - (z : ℤ)) := by
  induction T with
  | zero => simp [follow]
  | succ t ih =>
    have prior := ih (fun j hj => oneLoss j (by omega))
    have hleft := monotone_follow letters mono t (show 0 ≤ z by omega)
    have hright := monotone_follow letters mono t (show z ≤ N by omega)
    have hbounds := follow_within letters N within t N (le_refl N)
    have old := oneLoss t (by omega)
    have oldContract := contract_follow letters mono contract t 0 N (Nat.zero_le N)
    have same : letters t (follow letters t z) + z =
        letters t z + follow letters t z := by
      by_cases intact : follow letters t 0 + N = follow letters t N
      · have hl : follow letters t 0 = 0 := by omega
        have hu : follow letters t N = N := by omega
        have left := contract_follow letters mono contract t 0 z (Nat.zero_le z)
        have right := contract_follow letters mono contract t z N (by omega)
        have atZ : follow letters t z = z := by omega
        simp [atZ]
      · have flat : follow letters t N + 1 = follow letters t 0 + N := by omega
        have newBound := oneLoss (t + 1) (le_refl _)
        have newContract := contract t (follow letters t 0) (follow letters t N)
          (le_trans hleft hright)
        simp only [follow] at newBound
        have preserveWidth : letters t (follow letters t N) + follow letters t 0 =
            letters t (follow letters t 0) + follow letters t N := by omega
        exact same_shift_of_exact_span (letters t) (contract t)
          (follow letters t 0) (follow letters t N) (follow letters t z) z
          ⟨hleft, hright⟩ ⟨by omega, by omega⟩ preserveWidth
    rw [Finset.sum_range_succ]
    simp only [follow]
    omega

/-- The final span suffices because a nonexpansive step cannot restore lost width. -/
theorem interior_displacement_of_final_span (letters : ℕ → ℕ → ℕ) (N T z : ℕ)
    (mono : ∀ i, Monotone (letters i))
    (contract : ∀ i x y, x ≤ y → letters i y + x ≤ letters i x + y)
    (within : ∀ i x, x ≤ N → letters i x ≤ N)
    (oneLoss : follow letters T 0 + N ≤ follow letters T N + 1)
    (interior : 0 < z ∧ z < N) :
    (follow letters T z : ℤ) = (z : ℤ) +
      ∑ i ∈ Finset.range T, ((letters i z : ℤ) - (z : ℤ)) := by
  have prefixes : ∀ k, follow letters k 0 + N ≤ follow letters k N + 1 →
      ∀ t ≤ k, follow letters t 0 + N ≤ follow letters t N + 1 := by
    intro k
    induction k with
    | zero =>
      intro span t ht
      simpa [show t = 0 by omega] using span
    | succ k ih =>
      intro span t ht
      by_cases last : t = k + 1
      · simpa only [last] using span
      · have step := contract k (follow letters k 0) (follow letters k N)
          (monotone_follow letters mono k (Nat.zero_le N))
        simp only [follow] at span
        exact ih (by omega) t (by omega)
  exact interior_displacement_eq_sum letters N T z mono contract within
    (prefixes T oneLoss) interior

/-- Cap if the first group has no hit, then shift up if the second has a hit. -/
def orPrefix (N : ℕ) (b₁ b₂ : Bool) (x : ℕ) : ℕ :=
  let y := if b₁ then x else min x (N - 1)
  if b₂ then min (y + 1) N else y

/-- Undo the upward shift and cap if the first group has a hit. -/
def orSuffix (N : ℕ) (b₁ b₂ : Bool) (x : ℕ) : ℕ :=
  let y := if b₂ then x - 1 else x
  if b₁ then min y (N - 1) else y

theorem or_probe_eq (N : ℕ) (positive : 1 ≤ N) (b₁ b₂ : Bool) :
    orPrefix N b₁ b₂ N = if b₁ || b₂ then N else N - 1 := by
  cases b₁ <;> cases b₂ <;> simp [orPrefix]
  omega

theorem or_product_cap (N : ℕ) (positive : 1 ≤ N) (b₁ b₂ : Bool) (x : ℕ) :
    orSuffix N b₁ b₂ (orPrefix N b₁ b₂ x) = min x (N - 1) := by
  cases b₁ <;> cases b₂ <;> simp [orPrefix, orSuffix] <;> omega

/-- The first group selects a lower-image map; a miss in the second group shifts up. -/
def norPrefix (N : ℕ) (b₁ b₂ : Bool) (x : ℕ) : ℕ :=
  let y := if b₁ then x - 1 else min x (N - 1)
  if b₂ then y else min (y + 1) N

def norSuffix (N : ℕ) (b₁ b₂ : Bool) (x : ℕ) : ℕ :=
  let y := if b₂ then x else x - 1
  if b₁ then min (y + 1) N else y

theorem nor_prefix_probe (N : ℕ) (two : 2 ≤ N) (b₁ b₂ : Bool) :
    N ≤ norPrefix N b₁ b₂ (N - 1) ↔ (b₁ || b₂) = false := by
  cases b₁ <;> cases b₂ <;> simp [norPrefix] <;> omega

theorem nor_suffix_probe (N : ℕ) (positive : 1 ≤ N) (b₁ b₂ : Bool) :
    norSuffix N b₁ b₂ N = if b₁ || b₂ then N else N - 1 := by
  cases b₁ <;> cases b₂ <;> simp [norSuffix]
  omega

theorem nor_product (N : ℕ) (positive : 1 ≤ N) (b₁ b₂ : Bool) (x : ℕ) (inside : x ≤ N) :
    norSuffix N b₁ b₂ (norPrefix N b₁ b₂ x) =
      if b₁ then max x 1 else min x (N - 1) := by
  cases b₁ <;> cases b₂ <;> simp [norPrefix, norSuffix] <;> omega

end PEqualNP.Research.OrderedRankOneCore

#print axioms PEqualNP.Research.OrderedRankOneCore.same_shift_of_exact_span
#print axioms PEqualNP.Research.OrderedRankOneCore.interior_displacement_eq_sum
#print axioms PEqualNP.Research.OrderedRankOneCore.interior_displacement_of_final_span
#print axioms PEqualNP.Research.OrderedRankOneCore.or_probe_eq
#print axioms PEqualNP.Research.OrderedRankOneCore.or_product_cap
#print axioms PEqualNP.Research.OrderedRankOneCore.nor_prefix_probe
#print axioms PEqualNP.Research.OrderedRankOneCore.nor_suffix_probe
#print axioms PEqualNP.Research.OrderedRankOneCore.nor_product
