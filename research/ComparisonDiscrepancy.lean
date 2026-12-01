import PEqualNP.CircuitLowerBounds.Helpers.Lindsey

namespace PEqualNP.CircuitLowerBounds.ComparisonDiscrepancy

open scoped BigOperators

variable {X Y L : Type*} [Fintype L] [DecidableEq L]

private def labelFiber {V : Type*} (S : Finset V) (f : V → L) (l : L) : Finset V :=
  S.filter (fun v => f v = l)

/-- The signed sum on inputs whose two labels agree. -/
def comparisonSum (h : X → Y → ℝ) (a : X → L) (b : Y → L)
    (S : Finset X) (T : Finset Y) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T, if a x = b y then h x y else 0

private theorem comparisonSum_eq_fibers (h : X → Y → ℝ) (a : X → L) (b : Y → L)
    (S : Finset X) (T : Finset Y) :
    comparisonSum h a b S T =
      ∑ l, ∑ x ∈ labelFiber S a l, ∑ y ∈ labelFiber T b l, h x y := by
  unfold comparisonSum
  rw [← Finset.sum_fiberwise S a]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun x hx => ?_
  have label : a x = l := (Finset.mem_filter.mp hx).2
  simp only [labelFiber, Finset.sum_filter, label, eq_comm]

private theorem sum_card_labelFiber {V : Type*} (S : Finset V) (f : V → L) :
    ∑ l, ((labelFiber S f l).card : ℝ) = S.card := by
  have counts : ∑ l, (labelFiber S f l).card = S.card := by
    simpa [labelFiber] using Finset.sum_card_fiberwise_eq_card_filter S Finset.univ f
  exact_mod_cast counts

/-- A rectangle discrepancy bound transfers to equality of arbitrary local labels.
The number of possible labels does not affect the bound. -/
theorem abs_comparisonSum_le_of_rectangles (h : X → Y → ℝ) (K : ℝ)
    (nonneg : 0 ≤ K)
    (rectangles : ∀ (A : Finset X) (B : Finset Y),
      |∑ x ∈ A, ∑ y ∈ B, h x y| ≤ K * (Real.sqrt A.card * Real.sqrt B.card))
    (a : X → L) (b : Y → L) (S : Finset X) (T : Finset Y) :
    |comparisonSum h a b S T| ≤ K * (Real.sqrt S.card * Real.sqrt T.card) := by
  rw [comparisonSum_eq_fibers]
  calc
    |∑ l, ∑ x ∈ labelFiber S a l, ∑ y ∈ labelFiber T b l, h x y| ≤
        ∑ l, |∑ x ∈ labelFiber S a l, ∑ y ∈ labelFiber T b l, h x y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, K * (Real.sqrt (labelFiber S a l).card * Real.sqrt (labelFiber T b l).card) :=
      Finset.sum_le_sum fun l _ => rectangles (labelFiber S a l) (labelFiber T b l)
    _ ≤ K * (Real.sqrt S.card * Real.sqrt T.card) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ nonneg
      have cauchy := Real.sum_sqrt_mul_sqrt_le (ι := L)
        (f := fun l => ((labelFiber S a l).card : ℝ))
        (g := fun l => ((labelFiber T b l).card : ℝ))
        Finset.univ (fun _ => by positivity) (fun _ => by positivity)
      simpa only [sum_card_labelFiber] using cauchy

open Helpers in
/-- Lindsey's rectangle bound gives the same bound for an arbitrary equality gate. -/
theorem ip_abs_comparisonSum_le (n : ℕ) (a b : (Fin n → Bool) → L)
    (S T : Finset (Fin n → Bool)) :
    |comparisonSum (fun x y => (ipSign n x y : ℝ)) a b S T| ≤
      Real.sqrt ((2 : ℝ) ^ n) * (Real.sqrt S.card * Real.sqrt T.card) := by
  apply abs_comparisonSum_le_of_rectangles _ _ (Real.sqrt_nonneg _)
  intro A B
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (A.card : ℝ)), ← Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) ^ n)]
  apply Real.abs_le_sqrt
  have bound := lindsey n A B
  have castBound : (((∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2 : ℤ) : ℝ) ≤
      (((A.card : ℤ) * (B.card : ℤ) * 2 ^ n : ℤ) : ℝ) := by exact_mod_cast bound
  push_cast at castBound
  simpa [mul_comm] using castBound

open Classical Helpers in
/-- Under uniform Boolean inputs, a finite conjunction of comparisons has absolute
signed average at most `1 / sqrt(2 ^ n)`, independently of its arity. -/
theorem ip_abs_average_comparison_intersection_le (n : ℕ) {I : Type*} [Fintype I]
    {Label : I → Type*} [∀ i, Fintype (Label i)]
    (a b : (i : I) → (Fin n → Bool) → Label i) :
    |(∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        if ∀ i, a i x = b i y then (ipSign n x y : ℝ) else 0) / ((2 : ℝ) ^ n)^2| ≤
      1 / Real.sqrt ((2 : ℝ) ^ n) := by
  let N : ℝ := (2 : ℝ) ^ n
  have positive : 0 < N := by dsimp [N]; positivity
  let left (x : Fin n → Bool) (i : I) : Label i := a i x
  let right (y : Fin n → Bool) (i : I) : Label i := b i y
  have pointwise (x y : Fin n → Bool) : (∀ i, a i x = b i y) ↔ left x = right y :=
    ⟨fun h => funext h, fun h i => congrFun h i⟩
  have sums : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      if ∀ i, a i x = b i y then (ipSign n x y : ℝ) else 0) =
      comparisonSum (fun x y => (ipSign n x y : ℝ)) left right Finset.univ Finset.univ := by
    unfold comparisonSum
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [pointwise]
  have card : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = N := by
    norm_num [N, Fintype.card_fun]
  have bound := ip_abs_comparisonSum_le n left right Finset.univ Finset.univ
  rw [show ((2 : ℝ)^n) = N from rfl, card] at bound
  change |(_ : ℝ) / N^2| ≤ 1 / Real.sqrt N
  rw [sums, abs_div, abs_of_nonneg (sq_nonneg N)]
  calc
    |comparisonSum (fun x y => (ipSign n x y : ℝ)) left right Finset.univ Finset.univ| / N^2 ≤
        (Real.sqrt N * (Real.sqrt N * Real.sqrt N)) / N^2 :=
      div_le_div_of_nonneg_right bound (sq_nonneg N)
    _ = 1 / Real.sqrt N := by
      have rootPos := Real.sqrt_pos.2 positive
      have rootSq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt positive.le
      rw [rootSq]
      field_simp
      nlinarith

end PEqualNP.CircuitLowerBounds.ComparisonDiscrepancy
