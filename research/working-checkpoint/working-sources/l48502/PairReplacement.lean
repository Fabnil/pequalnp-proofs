import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48502.PairReplacement

abbrev Input := Fin 6 → Bool

def target (x : Input) : Bool :=
  Nat.testBit (4276677320 * 2 ^ 32 + 3940608128)
    (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def mask (k : ℕ) : Input := fun i => k.testBit i.val

def positiveMasks : List ℕ := [7, 11, 13, 14, 21, 22, 25, 35, 38, 41, 58, 60]

def negativeMasks : List ℕ := [6, 9, 19, 26, 28, 37, 42, 44, 49, 50, 52, 56]

def Increasing (H : Input → Bool → Bool) : Prop :=
  ∀ x y a b, (∀ i, x i ≤ y i) → a ≤ b → H x a ≤ H y b

def Separates (h r : Input → Bool) : Prop :=
  (∀ k ∈ positiveMasks, (!h (mask k)) ≤ r (mask k)) ∧
  (∀ k ∈ negativeMasks, r (mask k) ≤ (!h (mask k)))

private theorem positive_rows : ∀ k ∈ positiveMasks, target (mask k) = true := by
  decide +kernel

private theorem negative_rows : ∀ k ∈ negativeMasks, target (mask k) = false := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem positive_seed : ∀ x : Input, target x = true →
    ∃ k ∈ positiveMasks, ∀ i, mask k i ≤ x i := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem negative_seed : ∀ x : Input, target x = false →
    ∃ k ∈ negativeMasks, ∀ i, x i ≤ mask k i := by
  decide +kernel

theorem replacement_correct (h r : Input → Bool) (H : Input → Bool → Bool)
    (monoH : Increasing H) (monor : Monotone r)
    (correct : ∀ x, H x (!h x) = target x) (separates : Separates h r) :
    ∀ x, H x (r x) = target x := by
  intro x
  cases val : target x
  · obtain ⟨k, hk, below⟩ := negative_seed x val
    have le := monoH x (mask k) (r x) (!h (mask k)) below
      (le_trans (monor below) (separates.2 k hk))
    rw [correct, negative_rows k hk] at le
    cases eq : H x (r x)
    · rfl
    · rw [eq] at le
      exact ((by decide : ¬ (true : Bool) ≤ false) le).elim
  · obtain ⟨k, hk, below⟩ := positive_seed x val
    have le := monoH (mask k) x (!h (mask k)) (r x) below
      (le_trans (separates.1 k hk) (monor below))
    rw [correct, positive_rows k hk] at le
    cases eq : H x (r x)
    · rw [eq] at le
      exact ((by decide : ¬ (true : Bool) ≤ false) le).elim
    · rfl

def pair (isAnd : Bool) (i j : Fin 6) (x : Input) : Bool :=
  if isAnd then x i && x j else x i || x j

def corePair (isAnd : Bool) (i j : Fin 4) : Input → Bool :=
  pair isAnd (Fin.castLE (by decide) i) (Fin.castLE (by decide) j)

private theorem pair_le : ∀ (isAnd a b c d : Bool), a ≤ c → b ≤ d →
    (if isAnd then a && b else a || b) ≤ (if isAnd then c && d else c || d) := by
  decide +kernel

theorem pair_mono (isAnd : Bool) (i j : Fin 6) : Monotone (pair isAnd i j) := by
  intro x y hxy
  exact pair_le isAnd _ _ _ _ (hxy i) (hxy j)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem core_complement_separates : ∀ (isAnd : Bool) (i j k l : Fin 4),
    [i, j, k, l].Nodup → Separates (corePair isAnd i j) (corePair (!isAnd) k l) := by
  unfold Separates
  decide +kernel

theorem replace_not_core_pair (isAnd : Bool) (i j k l : Fin 4)
    (distinct : [i, j, k, l].Nodup) (H : Input → Bool → Bool) (monoH : Increasing H)
    (correct : ∀ x, H x (!corePair isAnd i j x) = target x) :
    ∀ x, H x (corePair (!isAnd) k l x) = target x :=
  replacement_correct _ _ H monoH (pair_mono _ _ _) correct
    (core_complement_separates isAnd i j k l distinct)

abbrev PairChoice := Bool × Fin 6 × Fin 6 × Fin 6 × Fin 6

def source : PairChoice → Input → Bool
  | (isAnd, i, j, _, _) => pair isAnd i j

def replacement : PairChoice → Input → Bool
  | (isAnd, _, _, k, l) => pair (!isAnd) k l

def extraChoices : List PairChoice :=
  [(false, 0, 4, 1, 2), (false, 0, 5, 1, 2), (false, 1, 4, 0, 3),
   (false, 2, 5, 0, 3), (true, 1, 5, 0, 2), (true, 2, 4, 0, 1)]

theorem extra_separates : ∀ b ∈ extraChoices, Separates (source b) (replacement b) := by
  unfold Separates
  decide +kernel

theorem replace_not_extra_pair (b : PairChoice) (allowed : b ∈ extraChoices)
    (H : Input → Bool → Bool) (monoH : Increasing H)
    (correct : ∀ x, H x (!source b x) = target x) :
    ∀ x, H x (replacement b x) = target x := by
  have mono : Monotone (replacement b) := by
    obtain ⟨isAnd, i, j, k, l⟩ := b
    exact pair_mono (!isAnd) k l
  exact replacement_correct _ _ H monoH mono correct (extra_separates b allowed)

end PEqualNP.Outside.L_meta_48502.PairReplacement

#print axioms PEqualNP.Outside.L_meta_48502.PairReplacement.replace_not_core_pair
#print axioms PEqualNP.Outside.L_meta_48502.PairReplacement.replace_not_extra_pair
