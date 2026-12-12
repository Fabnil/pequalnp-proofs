import Mathlib

namespace PEqualNP.Research.OrderedRetainingBlock

theorem retainedPrefixInjective
    {n m : ℕ} (upper : Fin n → Fin m) (low : Fin n → Bool → Bool)
    (ordered : ∀ a b, a < b → upper a = upper b →
      (low a true).toNat ≤ (low b false).toNat) :
    Set.InjOn upper {a | low a false = false ∧ low a true = true} := by
  intro a ha b hb same
  rcases lt_trichotomy a b with before | equal | after
  · have bad := ordered a b before same
    change low a false = false ∧ low a true = true at ha
    change low b false = false ∧ low b true = true at hb
    simp [ha.2, hb.1] at bad
  · exact equal
  · have bad := ordered b a after same.symm
    change low a false = false ∧ low a true = true at ha
    change low b false = false ∧ low b true = true at hb
    simp [hb.2, ha.1] at bad

private theorem gain (length : ℕ) (f : ℕ → ℕ)
    (ordered : ∀ i j, i < j → j < length → f i < f j)
    (i k : ℕ) (valid : i + k < length) :
    f i + k ≤ f (i + k) := by
  induction k with
  | zero => simp
  | succ k inductionHypothesis =>
    have earlier : i + k < length := by omega
    have step := ordered (i + k) (i + (k + 1)) (by omega) (by omega)
    have bound := inductionHypothesis earlier
    omega

theorem alignedBlockPreservesIndex (length base : ℕ) (f : ℕ → ℕ)
    (ordered : ∀ i j, i < j → j < length → f i < f j)
    (inside : ∀ i < length, base ≤ f i ∧ f i < base + length)
    (i : ℕ) (valid : i < length) :
    f i = base + i := by
  have low := inside 0 (by omega)
  have fromFirst := gain length f ordered 0 i (by simpa using valid)
  simp only [Nat.zero_add] at fromFirst
  have high := inside (length - 1) (by omega)
  have toLast := gain length f ordered i (length - 1 - i) (by omega)
  have index_eq : i + (length - 1 - i) = length - 1 := by omega
  rw [index_eq] at toLast
  omega

theorem matchesTemplateIff (length : ℕ) (step : ℕ → Bool → Bool)
    (path template : ℕ → Bool)
    (recurrence : ∀ t < length, path (t + 1) = step t (path t)) :
    (∀ t ≤ length, path t = template t) ↔
      path 0 = template 0 ∧ ∀ t < length, step t (template t) = template (t + 1) := by
  constructor
  · intro equal
    refine ⟨equal 0 (Nat.zero_le length), ?_⟩
    intro t valid
    rw [← equal t (by omega), ← recurrence t valid]
    exact equal (t + 1) (by omega)
  · rintro ⟨first, closed⟩ t valid
    induction t with
    | zero => exact first
    | succ t previous =>
      have before : t < length := by omega
      rw [recurrence t before, previous (by omega)]
      exact closed t before

end PEqualNP.Research.OrderedRetainingBlock

#print axioms PEqualNP.Research.OrderedRetainingBlock.retainedPrefixInjective
#print axioms PEqualNP.Research.OrderedRetainingBlock.alignedBlockPreservesIndex
#print axioms PEqualNP.Research.OrderedRetainingBlock.matchesTemplateIff
