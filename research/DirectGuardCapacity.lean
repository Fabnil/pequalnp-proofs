import Mathlib

namespace DirectGuardCapacity

def Retains (f : Nat → Nat) (x : Nat) : Prop :=
  f (2 * x) % 2 ≠ f (2 * x + 1) % 2

theorem retains_at_most_once (f upper : Nat → Nat) (hmono : Monotone f)
    (hupper : ∀ x, f (2 * x) / 2 = upper x ∧ f (2 * x + 1) / 2 = upper x)
    {x y : Nat} (hx : Retains f x) (hy : Retains f y) (hxy : upper x = upper y) :
    x = y := by
  have hxorder := hmono (show 2 * x ≤ 2 * x + 1 by omega)
  have hyorder := hmono (show 2 * y ≤ 2 * y + 1 by omega)
  obtain ⟨hxzero, hxone⟩ := hupper x
  obtain ⟨hyzero, hyone⟩ := hupper y
  unfold Retains at hx hy
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have h := hmono (show 2 * x + 1 ≤ 2 * y by omega)
    omega
  · exact heq
  · have h := hmono (show 2 * y + 1 ≤ 2 * x by omega)
    omega

theorem fibre_capacity {ι : Type*} [Fintype ι] (s : Finset Nat) (f upper : ι → Nat → Nat)
    (hmono : ∀ i, Monotone (f i))
    (hupper : ∀ i x, f i (2 * x) / 2 = upper i x ∧ f i (2 * x + 1) / 2 = upper i x)
    (hcover : ∀ x ∈ s, ∃ i, Retains (f i) x) :
    s.card ≤ ∑ i, (s.image (upper i)).card := by
  classical
  let retained (i : ι) : Finset Nat := s.filter (Retains (f i))
  have hsubset : s ⊆ Finset.univ.biUnion retained := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion retained).card := Finset.card_le_card hsubset
    _ ≤ ∑ i, (retained i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, (s.image (upper i)).card := by
      apply Finset.sum_le_sum
      intro i _
      have hinj : Set.InjOn (upper i) (retained i) := by
        intro x hx y hy hxy
        exact retains_at_most_once _ _ (hmono i) (hupper i)
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

theorem double_step_span (f : Nat → Nat) (a : Nat)
    (h : ∀ x, x + 1 < a → f x / 2 < f (x + 1) / 2) :
    2 * a - 3 ≤ f (a - 1) - f 0 := by
  have hwalk (k : Nat) (hk : k < a) : f 0 / 2 + k ≤ f k / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := h k hk
      have hbefore := ih (by omega)
      omega
  by_cases ha : 0 < a
  · have hh := hwalk (a - 1) (by omega)
    omega
  · omega

theorem small_quarter_spans (a s₀ s₁ s₂ s₃ : Nat)
    (hsum : s₀ + s₁ + s₂ + s₃ ≤ 4 * a - 1)
    (hbase : s₀ = 2 * a - 2) (hnext : 2 * a - 3 ≤ s₁) :
    s₂ + s₃ ≤ 4 := by omega

theorem disjoint_channels (a b c : Bool)
    (hab : ¬ (a = true ∧ b = true)) (hac : ¬ (a = true ∧ c = true))
    (hbc : ¬ (b = true ∧ c = true)) :
    a = (xor a b && xor a c) ∧
    b = (xor a b && !(xor a c)) ∧
    c = (!(xor a b) && xor a c) := by
  cases a <;> cases b <;> cases c <;> simp_all

def quarterShift (a j x : Nat) : Nat :=
  if x < a then 2 * x
  else if x < j * a then 2 * a - 1
  else if x < (j + 1) * a then 2 * a + 2 * (x - j * a)
  else 4 * a - 1

def Eligible (a j x : Nat) : Prop := x < a ∨ (j * a ≤ x ∧ x < (j + 1) * a)

theorem quarterShift_mono (a j : Nat) (hj₀ : 1 ≤ j) (hj₁ : j ≤ 3) :
    Monotone (quarterShift a j) := by
  intro x y hxy
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
    unfold quarterShift <;> norm_num <;> (repeat' split) <;> omega

theorem quarterShift_lt (a j x : Nat) (hj₀ : 1 ≤ j) (hj₁ : j ≤ 3) (hx : x < 4 * a) :
    quarterShift a j x < 4 * a := by
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
    unfold quarterShift <;> norm_num <;> (repeat' split) <;> omega

theorem quarterShift_eligible_strict (a j x y : Nat) (hj₀ : 1 ≤ j) (hj₁ : j ≤ 3)
    (hxy : x < y) (hsome : Eligible a j x ∨ Eligible a j y) :
    quarterShift a j x < quarterShift a j y := by
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
    unfold quarterShift Eligible at * <;> norm_num at * <;> (repeat' split) <;> omega

def quarterUpdate (a j : Nat) (enable : Nat → Bool) (word : Nat) : Nat :=
  2 * quarterShift a j (word / 2) + (if enable (word / 2) then word % 2 else 0)

theorem quarterUpdate_mono (a j : Nat) (enable : Nat → Bool) (hj₀ : 1 ≤ j) (hj₁ : j ≤ 3)
    (hen : ∀ x, enable x = true → Eligible a j x) :
    Monotone (quarterUpdate a j enable) := by
  intro x y hxy
  have hle : x / 2 ≤ y / 2 := by omega
  unfold quarterUpdate
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hhigh := quarterShift_mono a j hj₀ hj₁ hle
    cases hb₀ : enable (x / 2) <;> cases enable (y / 2) <;> simp
    · omega
    · omega
    · have hstrict := quarterShift_eligible_strict a j (x / 2) (y / 2) hj₀ hj₁ hlt
        (Or.inl (hen _ hb₀))
      omega
    · have hstrict := quarterShift_eligible_strict a j (x / 2) (y / 2) hj₀ hj₁ hlt
        (Or.inl (hen _ hb₀))
      omega
  · rw [heq]
    cases enable (y / 2) <;> simp
    omega

def compressedShift (a x : Nat) : Nat :=
  if x < a then 2 * x else 2 * a + (x - a) / 2

def parityGuard (q : Bool) (word : Nat) : Nat :=
  if (word / 2) % 2 = 0 then
    if q then 0 else word % 2
  else
    if q then word % 2 else 1

def compressedGuard (a : Nat) (q : Bool) (word : Nat) : Nat :=
  2 * compressedShift a (word / 2) + parityGuard q word

theorem compressedGuard_mono (a : Nat) (ha : a % 2 = 0) (q : Bool) :
    Monotone (compressedGuard a q) := by
  intro x y hxy
  cases q <;> unfold compressedGuard compressedShift parityGuard <;> (repeat' split) <;> omega

theorem compressedShift_lt (a x : Nat) (hx : x < 4 * a) :
    compressedShift a x < 4 * a := by
  unfold compressedShift
  split <;> omega

#print axioms retains_at_most_once
#print axioms fibre_capacity
#print axioms double_step_span
#print axioms small_quarter_spans
#print axioms disjoint_channels
#print axioms quarterShift_mono
#print axioms quarterShift_lt
#print axioms quarterShift_eligible_strict
#print axioms quarterUpdate_mono
#print axioms compressedGuard_mono
#print axioms compressedShift_lt

end DirectGuardCapacity
