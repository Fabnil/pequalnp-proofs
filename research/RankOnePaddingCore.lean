import Mathlib

namespace PEqualNP.Research.RankOnePadding

open scoped BigOperators

variable {α β ρ κ : Type*}

/-- The signed sum of a chosen rectangle, allowing either side to be empty. -/
def score (A : α → β → ℤ) (X : Finset α) (Y : Finset β) : ℤ :=
  ∑ i ∈ X, ∑ j ∈ Y, A i j

def bit (value : Bool) : ℤ := if value then 1 else 0

def sign (value : Bool) : ℤ := 2 * bit value - 1

noncomputable def rectangle (X : Finset α) (Y : Finset β) (i : α) (j : β) : Bool := by
  classical
  exact decide (i ∈ X ∧ j ∈ Y)

def weight [Fintype α] [Fintype β] (A : α → β → Bool) : ℤ :=
  ∑ i, ∑ j, bit (A i j)

def distance [Fintype α] [Fintype β] (A B : α → β → Bool) : ℤ :=
  ∑ i, ∑ j, if A i j = B i j then 0 else 1

/-- Hamming distance to an outer-product support is weight minus signed score. -/
theorem distance_rectangle [Fintype α] [Fintype β] (A : α → β → Bool)
    (X : Finset α) (Y : Finset β) :
    distance A (rectangle X Y) = weight A - score (fun i j => sign (A i j)) X Y := by
  classical
  have row_sum (i : α) :
      (∑ j : β, if i ∈ X ∧ j ∈ Y then sign (A i j) else 0) =
        if i ∈ X then ∑ j ∈ Y, sign (A i j) else 0 := by
    by_cases hi : i ∈ X
    · simp only [hi, true_and, ite_true]
      rw [← Finset.sum_filter]
      have h : Finset.univ.filter (fun j : β => j ∈ Y) = Y := by ext j; simp
      rw [h]
    · simp [hi]
  have rect_sum :
      (∑ i : α, ∑ j : β, if i ∈ X ∧ j ∈ Y then sign (A i j) else 0) =
        score (fun i j => sign (A i j)) X Y := by
    simp only [row_sum]
    rw [← Finset.sum_filter]
    have h : Finset.univ.filter (fun i : α => i ∈ X) = X := by ext i; simp
    rw [h]
    rfl
  calc
    distance A (rectangle X Y) =
        ∑ i : α, ∑ j : β,
          (bit (A i j) - (if i ∈ X ∧ j ∈ Y then sign (A i j) else 0)) := by
      unfold distance
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i ∈ X ∧ j ∈ Y <;> cases hA : A i j <;>
        simp [rectangle, h, bit, sign]
    _ = _ := by simp only [Finset.sum_sub_distrib, weight, rect_sum]

private theorem score_le_area {A : α → β → ℤ} (upper : ∀ i j, A i j ≤ 1)
    (X : Finset α) (Y : Finset β) :
    score A X Y ≤ (X.card : ℤ) * Y.card := by
  calc
    score A X Y ≤ ∑ i ∈ X, ∑ _j ∈ Y, (1 : ℤ) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => upper i j))
    _ = _ := by simp [Finset.sum_const]

/-- Cross blocks of -1 force the best score to use only one diagonal block. -/
theorem diagonal_le_max (r₁ r₂ c₁ c₂ : ℕ) (x y : ℤ)
    (hx : x ≤ (r₁ : ℤ) * c₁) (hy : y ≤ (r₂ : ℤ) * c₂) :
    x + y - ((r₁ : ℤ) * c₂ + (r₂ : ℤ) * c₁) ≤ max x y := by
  by_cases hr : r₁ ≤ r₂
  · have hr' : (r₁ : ℤ) ≤ r₂ := by exact_mod_cast hr
    have hpen : (r₁ : ℤ) * c₁ ≤ (r₂ : ℤ) * c₁ :=
      mul_le_mul_of_nonneg_right hr' (by positivity)
    have hpos : 0 ≤ (r₁ : ℤ) * c₂ := by positivity
    exact (show x + y - ((r₁ : ℤ) * c₂ + (r₂ : ℤ) * c₁) ≤ y by linarith).trans
      (le_max_right _ _)
  · have hr' : (r₂ : ℤ) ≤ r₁ := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hr))
    have hpen : (r₂ : ℤ) * c₂ ≤ (r₁ : ℤ) * c₂ :=
      mul_le_mul_of_nonneg_right hr' (by positivity)
    have hpos : 0 ≤ (r₂ : ℤ) * c₁ := by positivity
    exact (show x + y - ((r₁ : ℤ) * c₂ + (r₂ : ℤ) * c₁) ≤ x by linarith).trans
      (le_max_left _ _)

def optimalScore (A : α → β → ℤ) (z : ℤ) : Prop :=
  (∀ X Y, score A X Y ≤ z) ∧ ∃ X Y, score A X Y = z

/-- A rectangle in a block diagonal signed matrix, specified by its two pairs
of row and column subsets. -/
def diagonalScore (A : α → β → ℤ) (P : ρ → κ → ℤ)
    (X : Finset α) (Y : Finset β) (U : Finset ρ) (V : Finset κ) : ℤ :=
  score A X Y + score P U V - ((X.card : ℤ) * V.card + (U.card : ℤ) * Y.card)

theorem diagonal_optimal (A : α → β → ℤ) (P : ρ → κ → ℤ) (x y : ℤ)
    (hA : ∀ i j, A i j ≤ 1) (hP : ∀ i j, P i j ≤ 1)
    (hx : optimalScore A x) (hy : optimalScore P y) :
    (∀ X Y U V, diagonalScore A P X Y U V ≤ max x y) ∧
      ∃ X Y U V, diagonalScore A P X Y U V = max x y := by
  constructor
  · intro X Y U V
    exact (diagonal_le_max _ _ _ _ _ _
      (score_le_area hA X Y) (score_le_area hP U V)).trans
        (max_le_max (hx.1 X Y) (hy.1 U V))
  · by_cases hxy : x ≤ y
    · obtain ⟨U, V, h⟩ := hy.2
      refine ⟨∅, ∅, U, V, ?_⟩
      simpa [diagonalScore, score, max_eq_right hxy] using h
    · obtain ⟨X, Y, h⟩ := hx.2
      refine ⟨X, Y, ∅, ∅, ?_⟩
      simpa [diagonalScore, score, max_eq_left (le_of_not_ge hxy)] using h

/-- Scores in the anchored matrix, split by source and anchor indices.
Its two border matrices use the balanced sign vector s. -/
def anchorScore (A : α → β → ℤ) (s : ρ → ℤ)
    (X : Finset α) (Y : Finset β) (U V : Finset ρ) : ℤ :=
  score A X Y + (X.card : ℤ) * (∑ j ∈ V, s j) +
    (Y.card : ℤ) * (∑ i ∈ U, s i) + (U.card : ℤ) * V.card

private theorem fill_border [Fintype ρ] (s : ρ → ℤ) (slo : ∀ i, -1 ≤ s i)
    (r t : ℕ) (hrt : r ≤ t) (V : Finset ρ) :
    (r : ℤ) * (∑ j ∈ V, s j) + (t : ℤ) * V.card ≤
      (r : ℤ) * (∑ j, s j) + (t : ℤ) * Fintype.card ρ := by
  have hnonneg (i : ρ) : 0 ≤ (r : ℤ) * s i + t := by
    have h := mul_le_mul_of_nonneg_left (slo i) (show 0 ≤ (r : ℤ) by positivity)
    have h' : (r : ℤ) ≤ t := by exact_mod_cast hrt
    linarith
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V)
    (fun i _ _ => hnonneg i)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    mul_comm (V.card : ℤ) (t : ℤ), Finset.card_univ,
    mul_comm (Fintype.card ρ : ℤ) (t : ℤ)] using hsum

private theorem anchor_fill_cols [Fintype ρ] (A : α → β → ℤ)
    (s : ρ → ℤ) (slo : ∀ i, -1 ≤ s i) (X : Finset α) (Y : Finset β)
    (U V : Finset ρ) (hle : X.card ≤ U.card) :
    anchorScore A s X Y U V ≤ anchorScore A s X Y U Finset.univ := by
  unfold anchorScore
  simp only [Finset.card_univ]
  linarith [fill_border s slo _ _ hle V]

private theorem anchor_fill_rows [Fintype ρ] (A : α → β → ℤ)
    (s : ρ → ℤ) (slo : ∀ i, -1 ≤ s i) (X : Finset α) (Y : Finset β)
    (U V : Finset ρ) (hle : Y.card ≤ V.card) :
    anchorScore A s X Y U V ≤ anchorScore A s X Y Finset.univ V := by
  unfold anchorScore
  simp only [Finset.card_univ]
  nlinarith [fill_border s slo _ _ hle U]

private theorem anchor_le_area (A : α → β → ℤ) (s : ρ → ℤ)
    (ha : ∀ i j, A i j ≤ 1) (shi : ∀ i, s i ≤ 1)
    (X : Finset α) (Y : Finset β) (U V : Finset ρ) :
    anchorScore A s X Y U V ≤ ((X.card : ℤ) + U.card) * ((Y.card : ℤ) + V.card) := by
  have sign_sum (W : Finset ρ) : (∑ i ∈ W, s i) ≤ (W.card : ℤ) := calc
    _ ≤ ∑ _i ∈ W, (1 : ℤ) := Finset.sum_le_sum (fun i _ => shi i)
    _ = _ := by simp
  have hV := mul_le_mul_of_nonneg_left (sign_sum V) (show 0 ≤ (X.card : ℤ) by positivity)
  have hU := mul_le_mul_of_nonneg_left (sign_sum U) (show 0 ≤ (Y.card : ℤ) by positivity)
  unfold anchorScore
  nlinarith [score_le_area ha X Y]

/-- The all-positive anchor adds exactly its area to the optimum. -/
theorem anchor_optimal [Fintype α] [Fintype β] [Fintype ρ]
    (A : α → β → ℤ) (s : ρ → ℤ) (m : ℕ) (z : ℤ)
    (hα : Fintype.card α ≤ m) (hβ : Fintype.card β ≤ m)
    (width : 2 * m < Fintype.card ρ)
    (ha : ∀ i j, A i j ≤ 1) (slo : ∀ i, -1 ≤ s i) (shi : ∀ i, s i ≤ 1)
    (balanced : (∑ i, s i) = 0) (hz : optimalScore A z) :
    (∀ X Y U V, anchorScore A s X Y U V ≤ z + (Fintype.card ρ : ℤ)^2) ∧
      ∃ X Y U V, anchorScore A s X Y U V = z + (Fintype.card ρ : ℤ)^2 := by
  have fill (X : Finset α) (Y : Finset β) :
      anchorScore A s X Y Finset.univ Finset.univ =
        score A X Y + (Fintype.card ρ : ℤ)^2 := by
    simp [anchorScore, balanced, pow_two]
  constructor
  · intro X Y U V
    have hX := (Finset.card_le_univ X).trans hα
    have hY := (Finset.card_le_univ Y).trans hβ
    have hm : m ≤ Fintype.card ρ := by omega
    have hFull : anchorScore A s X Y Finset.univ Finset.univ ≤
        z + (Fintype.card ρ : ℤ)^2 := by
      rw [fill]
      linarith [hz.1 X Y]
    by_cases hU : m < U.card
    · have hcol := anchor_fill_cols A s slo X Y U V (hX.trans (Nat.le_of_lt hU))
      have hrow := anchor_fill_rows A s slo X Y U Finset.univ
        (by simpa using hY.trans hm)
      exact hcol.trans (hrow.trans hFull)
    · by_cases hV : m < V.card
      · have hrow := anchor_fill_rows A s slo X Y U V (hY.trans (Nat.le_of_lt hV))
        have hcol := anchor_fill_cols A s slo X Y Finset.univ V
          (by simpa using hX.trans hm)
        exact hrow.trans (hcol.trans hFull)
      · have hz0 : 0 ≤ z := by simpa [score] using hz.1 ∅ ∅
        have hLeft : (X.card : ℤ) + U.card ≤ Fintype.card ρ := by
          exact_mod_cast (show X.card + U.card ≤ Fintype.card ρ by omega)
        have hRight : (Y.card : ℤ) + V.card ≤ Fintype.card ρ := by
          exact_mod_cast (show Y.card + V.card ≤ Fintype.card ρ by omega)
        have hProd : ((X.card : ℤ) + U.card) * ((Y.card : ℤ) + V.card) ≤
            (Fintype.card ρ : ℤ)^2 := by
          simpa only [pow_two] using mul_le_mul hLeft hRight (by positivity)
            (show 0 ≤ (Fintype.card ρ : ℤ) by positivity)
        exact (anchor_le_area A s ha shi X Y U V).trans
          (hProd.trans (by linarith))
  · obtain ⟨X, Y, h⟩ := hz.2
    exact ⟨X, Y, Finset.univ, Finset.univ, by rw [fill, h]⟩

/-- Signed block matrix with all negative cross entries. -/
def diagonalMatrix (A : α → β → ℤ) (P : ρ → κ → ℤ) : α ⊕ ρ → β ⊕ κ → ℤ
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inr i, Sum.inr j => P i j
  | _, _ => -1

theorem score_diagonalMatrix (A : α → β → ℤ) (P : ρ → κ → ℤ)
    (X : Finset α) (Y : Finset β) (U : Finset ρ) (V : Finset κ) :
    score (diagonalMatrix A P) (X.disjSum U) (Y.disjSum V) =
      diagonalScore A P X Y U V := by
  simp [score, diagonalScore, diagonalMatrix, Finset.sum_add_distrib, Finset.sum_const]
  ring

theorem optimal_diagonalMatrix (A : α → β → ℤ) (P : ρ → κ → ℤ) (x y : ℤ)
    (hA : ∀ i j, A i j ≤ 1) (hP : ∀ i j, P i j ≤ 1)
    (hx : optimalScore A x) (hy : optimalScore P y) :
    optimalScore (diagonalMatrix A P) (max x y) := by
  classical
  obtain ⟨bound, X, Y, U, V, attained⟩ := diagonal_optimal A P x y hA hP hx hy
  refine ⟨?_, X.disjSum U, Y.disjSum V, ?_⟩
  · intro R C
    have h := bound R.toLeft C.toLeft R.toRight C.toRight
    rw [← score_diagonalMatrix, Finset.toLeft_disjSum_toRight,
      Finset.toLeft_disjSum_toRight] at h
    exact h
  · rw [score_diagonalMatrix, attained]

def anchorMatrix (A : α → β → ℤ) (s : ρ → ℤ) : α ⊕ ρ → β ⊕ ρ → ℤ
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inr i, Sum.inl _ => s i
  | Sum.inl _, Sum.inr j => s j
  | Sum.inr _, Sum.inr _ => 1

theorem score_anchorMatrix (A : α → β → ℤ) (s : ρ → ℤ)
    (X : Finset α) (Y : Finset β) (U V : Finset ρ) :
    score (anchorMatrix A s) (X.disjSum U) (Y.disjSum V) = anchorScore A s X Y U V := by
  simp [score, anchorScore, anchorMatrix, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_mul, mul_comm]
  ring

theorem optimal_anchorMatrix [Fintype α] [Fintype β] [Fintype ρ]
    (A : α → β → ℤ) (s : ρ → ℤ) (m : ℕ) (z : ℤ)
    (hα : Fintype.card α ≤ m) (hβ : Fintype.card β ≤ m)
    (width : 2 * m < Fintype.card ρ)
    (ha : ∀ i j, A i j ≤ 1) (slo : ∀ i, -1 ≤ s i) (shi : ∀ i, s i ≤ 1)
    (balanced : (∑ i, s i) = 0) (hz : optimalScore A z) :
    optimalScore (anchorMatrix A s) (z + (Fintype.card ρ : ℤ)^2) := by
  classical
  obtain ⟨bound, X, Y, U, V, attained⟩ :=
    anchor_optimal A s m z hα hβ width ha slo shi balanced hz
  refine ⟨?_, X.disjSum U, Y.disjSum V, ?_⟩
  · intro R C
    have h := bound R.toLeft C.toLeft R.toRight C.toRight
    rw [← score_anchorMatrix, Finset.toLeft_disjSum_toRight,
      Finset.toLeft_disjSum_toRight] at h
    exact h
  · rw [score_anchorMatrix, attained]

def anchorBinary (A : α → α → Bool) (s : ρ → Bool) : α ⊕ ρ → α ⊕ ρ → Bool
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inr i, Sum.inl _ => s i
  | Sum.inl _, Sum.inr j => s j
  | Sum.inr _, Sum.inr _ => true

def diagonalBinary (A : α → α → Bool) (P : κ → κ → Bool) : α ⊕ κ → α ⊕ κ → Bool
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inr i, Sum.inr j => P i j
  | _, _ => false

private theorem signed_anchor (A : α → α → Bool) (s : ρ → Bool) :
    (fun i j => sign (anchorBinary A s i j)) =
      anchorMatrix (fun i j => sign (A i j)) (fun i => sign (s i)) := by
  funext i j
  cases i <;> cases j <;> rfl

private theorem signed_diagonal (A : α → α → Bool) (P : κ → κ → Bool) :
    (fun i j => sign (diagonalBinary A P i j)) =
      diagonalMatrix (fun i j => sign (A i j)) (fun i j => sign (P i j)) := by
  funext i j
  cases i <;> cases j <;> rfl

theorem weight_diagonalBinary [Fintype α] [Fintype κ]
    (A : α → α → Bool) (P : κ → κ → Bool) :
    weight (diagonalBinary A P) = weight A + weight P := by
  have bitFalse : bit false = 0 := rfl
  simp only [weight, Fintype.sum_sum_type, diagonalBinary, bitFalse,
    Finset.sum_add_distrib]
  simp

theorem weight_anchorBinary [Fintype α] [Fintype ρ]
    (A : α → α → Bool) (s : ρ → Bool) (balance : (∑ i, sign (s i)) = 0) :
    weight (anchorBinary A s) = weight A +
      (Fintype.card α : ℤ) * Fintype.card ρ + (Fintype.card ρ : ℤ)^2 := by
  have halfBalance : 2 * (∑ i, bit (s i)) = (Fintype.card ρ : ℤ) := by
    simp only [sign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] at balance
    linarith
  have bitTrue : bit true = 1 := rfl
  simp only [weight, Fintype.sum_sum_type, anchorBinary, Finset.sum_add_distrib, bitTrue,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Finset.mul_sum]
  have scaled := congrArg (fun z : ℤ => (Fintype.card α : ℤ) * z) halfBalance
  nlinarith

def optimalDistance [Fintype α] [Fintype β] (A : α → β → Bool) (d : ℤ) : Prop :=
  (∀ X Y, d ≤ distance A (rectangle X Y)) ∧ ∃ X Y, distance A (rectangle X Y) = d

theorem optimalDistance_of_score [Fintype α] [Fintype β] (A : α → β → Bool) (z : ℤ)
    (h : optimalScore (fun i j => sign (A i j)) z) :
    optimalDistance A (weight A - z) := by
  constructor
  · intro X Y
    rw [distance_rectangle]
    linarith [h.1 X Y]
  · obtain ⟨X, Y, hXY⟩ := h.2
    exact ⟨X, Y, by rw [distance_rectangle, hXY]⟩

/-- Once the low-score padding matrix has the calibrated weight, the minimum
distance to a rectangle shifts by exactly D - d. -/
theorem exact_gap_of_calibration [Fintype α] [Fintype ρ] [Fintype κ]
    (A : α → α → Bool) (s : ρ → Bool) (P : κ → κ → Bool)
    (D d aScore pScore : ℤ)
    (anchorWidth : 2 * Fintype.card α < Fintype.card ρ)
    (balance : (∑ i, sign (s i)) = 0)
    (inputScore : optimalScore (fun i j => sign (A i j)) aScore)
    (paddingScore : optimalScore (fun i j => sign (P i j)) pScore)
    (paddingBelow : pScore ≤ (Fintype.card ρ : ℤ)^2)
    (calibrated : weight P = D - (Fintype.card α : ℤ) * Fintype.card ρ - d) :
    optimalDistance (diagonalBinary (anchorBinary A s) P)
      (D + (weight A - aScore) - d) := by
  have hi (b : Bool) : sign b ≤ 1 := by cases b <;> decide
  have lo (b : Bool) : -1 ≤ sign b := by cases b <;> decide
  have scoreAnchor : optimalScore (fun i j => sign (anchorBinary A s i j))
      (aScore + (Fintype.card ρ : ℤ)^2) := by
    rw [signed_anchor]
    exact optimal_anchorMatrix _ _ _ _ le_rfl le_rfl anchorWidth
      (fun i j => hi (A i j)) (fun i => lo (s i)) (fun i => hi (s i)) balance inputScore
  have aNonneg : 0 ≤ aScore := by simpa [score] using inputScore.1 ∅ ∅
  have hmax : max (aScore + (Fintype.card ρ : ℤ)^2) pScore =
      aScore + (Fintype.card ρ : ℤ)^2 := max_eq_left (by linarith)
  have scoreAll := optimal_diagonalMatrix _ _ _ _
    (fun i j => hi (anchorBinary A s i j)) (fun i j => hi (P i j)) scoreAnchor paddingScore
  rw [← signed_diagonal, hmax] at scoreAll
  have dist := optimalDistance_of_score _ _ scoreAll
  rw [weight_diagonalBinary, weight_anchorBinary A s balance, calibrated] at dist
  have hGap : weight A + (Fintype.card α : ℤ) * Fintype.card ρ + (Fintype.card ρ : ℤ)^2 +
      (D - (Fintype.card α : ℤ) * Fintype.card ρ - d) - (aScore + (Fintype.card ρ : ℤ)^2) =
        D + (weight A - aScore) - d := by ring
  rw [hGap] at dist
  exact dist

end PEqualNP.Research.RankOnePadding
