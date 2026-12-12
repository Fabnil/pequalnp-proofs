import Mathlib

namespace ShiftSlotRigidity

theorem many_disjoint_increases (f : Nat → Nat) (hmono : Monotone f) (m : Nat)
    (hpairs : ∀ i < m, f (2 * i) < f (2 * i + 1)) :
    ∀ i < m, i + 1 ≤ f (2 * i + 1) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h := hpairs 0 hi
    omega
  | succ i ih =>
    intro hi
    have h := ih (show i < m by omega)
    have hle := hmono (show 2 * i + 1 ≤ 2 * (i + 1) by omega)
    have hstep := hpairs (i + 1) hi
    omega

theorem no_increase_in_every_pair (f : Nat → Nat) (hmono : Monotone f) (m : Nat)
    (hm : 0 < m) (hbounded : ∀ i < 2 * m, f i < m) :
    ¬ (∀ i < m, f (2 * i) < f (2 * i + 1)) := by
  intro hpairs
  have h := many_disjoint_increases f hmono m hpairs (m - 1) (by omega)
  have h' := hbounded (2 * (m - 1) + 1) (by omega)
  omega

theorem strictly_increasing_segment_eq (f : Nat → Nat) (m : Nat)
    (hbounded : ∀ i < m, f i < m)
    (hsteps : ∀ i, i + 1 < m → f i < f (i + 1)) :
    ∀ i < m, f i = i := by
  have hf (start gap : Nat) (h : start + gap < m) : f start + gap ≤ f (start + gap) := by
    induction gap with
    | zero => simp
    | succ gap ih =>
      have he := ih (by omega)
      have hstep : f (start + gap) < f (start + (gap + 1)) := by
        simpa [Nat.add_assoc] using hsteps (start + gap) (by omega)
      omega
  intro i hi
  have hlow := hf 0 i (by omega)
  simp only [Nat.zero_add] at hlow
  have hhigh := hf i (m - 1 - i) (by omega)
  have hlast := hbounded (i + (m - 1 - i)) (by omega)
  omega

theorem active_block_identity (f : Nat → Nat) (hmono : Monotone f) (half : Nat)
    (hbounded : ∀ i < 2 * half, f i < 2 * half)
    (heven : ∀ i < half, f (2 * i) % 2 = 0)
    (hpairs : ∀ i < half, f (2 * i + 1) = f (2 * i) + 1) :
    ∀ i < 2 * half, f i = i := by
  apply strictly_increasing_segment_eq f (2 * half) hbounded
  intro i hi
  by_cases hpar : i % 2 = 0
  · have h := hpairs (i / 2) (by omega)
    rw [show 2 * (i / 2) = i by omega] at h
    omega
  · have h := hpairs (i / 2) (by omega)
    have hfirst := heven (i / 2) (by omega)
    have hsecond := heven ((i + 1) / 2) (by omega)
    rw [show 2 * (i / 2) + 1 = i by omega] at h
    rw [show 2 * ((i + 1) / 2) = i + 1 by omega] at hsecond
    have hle := hmono (show i ≤ i + 1 by omega)
    omega

theorem active_lower_forces_constant_upper (f : Nat → Nat) (hmono : Monotone f)
    (half : Nat) (hpos : 0 < half)
    (hbounded : ∀ i < 4 * half, f i < 2 * half)
    (heven : ∀ i < half, f (2 * i) % 2 = 0)
    (hpairs : ∀ i < half, f (2 * i + 1) = f (2 * i) + 1) :
    (∀ i < 2 * half, f i = i) ∧ (∀ i, 2 * half ≤ i → i < 4 * half → f i = 2 * half - 1) := by
  have hbounded' : ∀ i < 2 * half, f i < 2 * half := by
    intro i hi
    exact hbounded i (by omega)
  have hleft := active_block_identity f hmono half hbounded' heven hpairs
  refine ⟨hleft, ?_⟩
  intro i hlo hhi
  have h := hleft (2 * half - 1) (by omega)
  have hle := hmono (show 2 * half - 1 ≤ i by omega)
  have hh := hbounded i hhi
  omega

theorem active_upper_forces_constant_lower (f : Nat → Nat) (hmono : Monotone f)
    (half : Nat) (hpos : 0 < half)
    (hbounded : ∀ i < 4 * half, f i < 2 * half)
    (heven : ∀ i < half, f (2 * half + 2 * i) % 2 = 0)
    (hpairs : ∀ i < half, f (2 * half + (2 * i + 1)) = f (2 * half + 2 * i) + 1) :
    (∀ i < 2 * half, f i = 0) ∧ (∀ i < 2 * half, f (2 * half + i) = i) := by
  let tail (i : Nat) := f (2 * half + i)
  have htailmono : Monotone tail := fun a b hab => hmono (Nat.add_le_add_left hab _)
  have htailbounded : ∀ i < 2 * half, tail i < 2 * half := by
    intro i hi
    exact hbounded (2 * half + i) (by omega)
  have htail := active_block_identity tail htailmono half htailbounded heven hpairs
  refine ⟨?_, htail⟩
  intro i hi
  have h := htail 0 (by omega)
  have hle := hmono (show i ≤ 2 * half + 0 by omega)
  unfold tail at h
  omega

#print axioms many_disjoint_increases
#print axioms no_increase_in_every_pair
#print axioms active_block_identity
#print axioms active_lower_forces_constant_upper
#print axioms active_upper_forces_constant_lower

end ShiftSlotRigidity
