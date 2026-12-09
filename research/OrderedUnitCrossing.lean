import Mathlib

namespace PEqualNP.Research.OrderedUnitCrossing

/-- Two up steps enclosing a walk of net height k-2 in its smallest possible
band are exactly the certificates for an upcrossing of height at least k. -/
theorem upcrossing_iff_inner_walk (height : ℕ → ℤ) (horizon : ℕ) (k : ℤ)
    (two : 2 ≤ k)
    (unit : ∀ i < horizon, |height (i + 1) - height i| ≤ 1) :
    (∃ a b, a < b ∧ b ≤ horizon ∧ k ≤ height b - height a) ↔
      ∃ a b, a + 1 < b ∧ b ≤ horizon ∧
        height (a + 1) = height a + 1 ∧ height b = height (b - 1) + 1 ∧
        height (b - 1) - height (a + 1) = k - 2 ∧
        ∀ i, a < i → i < b →
          height (a + 1) ≤ height i ∧ height i ≤ height (b - 1) := by
  classical
  constructor
  · rintro ⟨a, b, ab, within, crossing⟩
    let crossesIn (length : ℕ) : Prop :=
      ∃ i, 0 < length ∧ i + length ≤ horizon ∧ k ≤ height (i + length) - height i
    have candidate : ∃ length, crossesIn length := by
      refine ⟨b - a, a, by omega, ?_, ?_⟩
      · omega
      · rwa [show a + (b - a) = b by omega]
    let length := Nat.find candidate
    obtain ⟨i, positive, bound, hit⟩ : crossesIn length := Nat.find_spec candidate
    let j := i + length
    change j ≤ horizon at bound
    change k ≤ height j - height i at hit
    have length_eq : j = i + length := rfl
    have noShorter {u v : ℕ} (uv : u < v) (vh : v ≤ horizon) (short : v - u < length) :
        height v - height u < k := by
      by_contra! h
      have hs : crossesIn (v - u) := by
        refine ⟨u, by omega, by omega, ?_⟩
        rwa [show u + (v - u) = v by omega]
      have least : length ≤ v - u := Nat.find_min' candidate hs
      omega
    have firstStep := (abs_le.mp (unit i (by omega))).2
    have long : i + 1 < j := by
      by_contra! h
      have eq : j = i + 1 := by omega
      rw [eq] at hit
      omega
    have lastStep := (abs_le.mp (unit (j - 1) (by omega))).2
    rw [show j - 1 + 1 = j by omega] at lastStep
    have firstShort := noShorter long bound (by omega)
    have lastShort := noShorter (show i < j - 1 by omega) (by omega) (by omega)
    have firstUp : height (i + 1) = height i + 1 := by omega
    have lastUp : height j = height (j - 1) + 1 := by omega
    have exactHit : height j - height i = k := by omega
    refine ⟨i, j, long, bound, firstUp, lastUp, by omega, ?_⟩
    intro u iu uj
    have leftShort := noShorter iu (by omega) (by omega)
    have rightShort := noShorter uj bound (by omega)
    omega
  · rintro ⟨a, b, ab, within, first, last, inside, _⟩
    exact ⟨a, b, by omega, within, by omega⟩

end PEqualNP.Research.OrderedUnitCrossing

#print axioms PEqualNP.Research.OrderedUnitCrossing.upcrossing_iff_inner_walk
