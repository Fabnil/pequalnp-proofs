namespace PEqualNP.Outside.L_meta_59651

abbrev Input := Fin 8 → Bool

def increasing (H : Input → Bool → Bool) : Prop :=
  ∀ (x y : Input) (a b : Bool), (∀ i, x i ≤ y i) → a ≤ b → H x a ≤ H y b

def mask (k : ℕ) : Input := fun i => k.testBit i.val

def edges : List ℕ :=
  [9, 10, 17, 20, 34, 36, 40, 65, 66, 72, 80, 96, 129, 132, 136, 144, 160, 192]

def maximalIndependent : List ℕ := [7, 33, 18, 130, 12, 68, 24, 48]

private theorem rows_edges : ∀ k ∈ edges, target (mask k) = true := by decide +kernel

private theorem rows_independent : ∀ k ∈ maximalIndependent, target (mask k) = false := by
  decide +kernel

set_option maxRecDepth 23000 in
set_option maxHeartbeats 1000000 in
private theorem positive_seed : ∀ x : Input, target x = true →
    ∃ k ∈ edges, ∀ i, mask k i ≤ x i := by decide +kernel

set_option maxRecDepth 23000 in
set_option maxHeartbeats 1000000 in
private theorem negative_seed : ∀ x : Input, target x = false →
    ∃ k ∈ maximalIndependent, ∀ i, x i ≤ mask k i := by decide +kernel

theorem replacement_correct (h r : Input → Bool) (H : Input → Bool → Bool)
    (monoH : increasing H) (monor : ∀ x y, (∀ i, x i ≤ y i) → r x ≤ r y)
    (correct : ∀ x, H x (!h x) = target x)
    (pos : ∀ k ∈ edges, (!h (mask k)) ≤ r (mask k))
    (neg : ∀ k ∈ maximalIndependent, r (mask k) ≤ (!h (mask k))) :
    ∀ x, H x (r x) = target x := by
  intro x
  cases val : target x
  · obtain ⟨k, hk, below⟩ := negative_seed x val
    have le := monoH x (mask k) (r x) (!h (mask k)) below
      (le_trans (monor x (mask k) below) (neg k hk))
    rw [correct, rows_independent k hk] at le
    cases eq : H x (r x)
    · rfl
    · rw [eq] at le
      exact ((by decide : ¬ (true : Bool) ≤ false) le).elim
  · obtain ⟨k, hk, below⟩ := positive_seed x val
    have le := monoH (mask k) x (!h (mask k)) (r x) below
      (le_trans (pos k hk) (monor (mask k) x below))
    rw [correct, rows_edges k hk] at le
    cases eq : H x (r x)
    · rw [eq] at le
      exact ((by decide : ¬ (true : Bool) ≤ false) le).elim
    · rfl

def upperPair (x : Input) : Bool := x 6 || x 7

def middleTriple (x : Input) : Bool := x 3 || x 4 || x 5

private theorem or_le {a b c d : Bool} (h : a ≤ c) (h' : b ≤ d) :
    (a || b) ≤ (c || d) := by
  revert a b c d
  decide +kernel

private theorem upper_mono (x y : Input) (le : ∀ i, x i ≤ y i) :
    upperPair x ≤ upperPair y := by
  exact or_le (le 6) (le 7)

private theorem middle_mono (x y : Input) (le : ∀ i, x i ≤ y i) :
    middleTriple x ≤ middleTriple y := by
  exact or_le (or_le (le 3) (le 4)) (le 5)

theorem replace_not_upper_pair (H : Input → Bool → Bool) (monoH : increasing H)
    (correct : ∀ x, H x (!upperPair x) = target x) :
    ∀ x, H x (middleTriple x) = target x :=
  replacement_correct upperPair middleTriple H monoH middle_mono correct
    (by decide +kernel) (by decide +kernel)

theorem replace_not_middle_triple (H : Input → Bool → Bool) (monoH : increasing H)
    (correct : ∀ x, H x (!middleTriple x) = target x) :
    ∀ x, H x (upperPair x) = target x :=
  replacement_correct middleTriple upperPair H monoH upper_mono correct
    (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_59651
