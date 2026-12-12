import PEqualNP.MetaComplexity.Helpers.Hardwire

namespace PEqualNP.DenseTableauDiagonal

open PEqualNP.MetaComplexity (HasCircuitSize)
open PEqualNP.MetaComplexity.Helpers (hardwire_max hasCircuitSize_mono)

/-- Fixing a suffix of the input to the first function gives the second function.
The fixed suffix and the number of free bits can vary between slices. -/
def SuffixRestriction {m n : ℕ} (source : (Fin m → Bool) → Bool)
    (target : (Fin n → Bool) → Bool) : Prop :=
  ∃ k : ℕ, ∃ width : n + k = m, ∃ suffix : Fin k → Bool,
    ∀ x : Fin n → Bool, source (fun i => Fin.append x suffix (Fin.cast width.symm i)) = target x

theorem not_hasCircuitSize_of_hard_suffix {m n s t : ℕ}
    {source : (Fin m → Bool) → Bool} {target : (Fin n → Bool) → Bool}
    (hsuffix : SuffixRestriction source target) (positive : 0 < s) (hle : s ≤ t)
    (hard : ¬ HasCircuitSize n target t) : ¬ HasCircuitSize m source s := by
  rintro hsize
  obtain ⟨k, width, suffix, hval⟩ := hsuffix
  subst m
  have hfun : (fun x => source (Fin.append x suffix)) = target := by
    funext x
    simpa using hval x
  have h := hardwire_max n k source suffix s hsize
  rw [hfun, max_eq_left positive] at h
  exact hard (hasCircuitSize_mono hle h)

/-- A potentially different hard slice at each sufficiently long source length
forces hardness at every such length, even when the slices have no uniform selector. -/
theorem hard_at_every_length_of_dense_suffixes
    (stretch rate start : ℕ) (stretch_pos : 0 < stretch)
    (oracle : (m : ℕ) → (Fin m → Bool) → Bool)
    (hexposes : ∀ m, start ≤ m →
      ∃ n width : ℕ, m ≤ stretch * (n + 1) ∧
        ∃ target : (Fin width → Bool) → Bool,
          SuffixRestriction (oracle m) target ∧
            ¬ HasCircuitSize width target (2 ^ (rate * (n + 1)))) :
    ∀ m, start ≤ m →
      ¬ HasCircuitSize m (oracle m) (2 ^ (m * rate / stretch)) := by
  intro m large
  obtain ⟨n, width, hstretch, target, hproj, hhard⟩ := hexposes m large
  refine not_hasCircuitSize_of_hard_suffix hproj (by positivity) ?_ hhard
  apply Nat.pow_le_pow_right (by decide)
  calc
    m * rate / stretch ≤ (stretch * (n + 1) * rate) / stretch :=
      Nat.div_le_div_right (Nat.mul_le_mul_right rate hstretch)
    _ = (stretch * (rate * (n + 1))) / stretch := by
      rw [Nat.mul_assoc, Nat.mul_comm (n + 1) rate]
    _ = rate * (n + 1) := Nat.mul_div_cancel_left _ stretch_pos

end PEqualNP.DenseTableauDiagonal
