import RankProbeRobust
import Mathlib.Algebra.Order.Floor.Semiring

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

/-- A fixed list approximates the target simultaneously on all promised inputs.
Each promised input incurs at most the floor of the relaxed expected count. -/
theorem exists_samples_of_pointwise_error_on {n : ℕ} {I : Type*} [Fintype I]
    (f : (Fin n → Bool) → Bool) (F : I → (Fin n → Bool) → Bool)
    (P : (Fin n → Bool) → Prop)
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1)
    (ε δ : ℝ) (δPos : 0 < δ) (δSmall : δ ≤ 1) (range : 0 ≤ ε+δ ∧ ε+δ ≤ 1)
    (errors : ∀ X, P X → (∑ i, if F i X = f X then 0 else mass i) ≤ ε)
    (L : ℕ) (room : (n : ℝ) < (L : ℝ)*δ^2/4) :
    ∃ sample : Fin L → I,
      (∀ X, P X → (Finset.univ.filter (fun j => F (sample j) X ≠ f X)).card ≤ ⌊(L : ℝ)*(ε+δ)⌋₊) ∧
      (⌊(L : ℝ)*(ε+δ)⌋₊ : ℝ) ≤ (L : ℝ)*(ε+δ) := by
  classical
  let mistake (X : Fin n → Bool) (i : I) : ℝ := if F i X = f X then 0 else 1
  let Y (X : Fin n → Bool) (i : I) : ℝ := if P X then ε+δ-mistake X i else δ
  obtain ⟨rangeLo,rangeHi⟩ := range
  have unit (X : Fin n → Bool) (i : I) : |Y X i| ≤ 1 := by
    by_cases promised : P X
    · by_cases correct : F i X = f X <;>
        simp only [Y,mistake,promised,correct,ite_true,ite_false,sub_zero,abs_le] <;>
        constructor <;> linarith
    · simpa only [Y,promised,ite_false,abs_of_pos δPos] using δSmall
  have mean (X : Fin n → Bool) : δ ≤ ∑ i, mass i * Y X i := by
    by_cases promised : P X
    · have errorSum : (∑ i, mass i * mistake X i) = ∑ i, if F i X = f X then 0 else mass i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases correct : F i X = f X <;> simp [mistake,correct]
      have error := errorSum.trans_le (errors X promised)
      simp only [Y,promised,ite_true,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total,one_mul]
      linarith
    · simp only [Y,promised,ite_false,← Finset.sum_mul,total,one_mul,le_refl]
  have enough : (Fintype.card (Fin n → Bool) : ℝ) < Real.exp ((L : ℝ)*δ^2/4) := calc
    _ = (2 : ℝ)^n := by simp
    _ ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num)
      (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)) _
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ < _ := Real.exp_lt_exp.mpr room
  obtain ⟨sample,secure⟩ :=
    exists_finite_samples_of_mean_margin Y unit mass nonneg total δ δPos δSmall mean L enough
  refine ⟨sample,?_,Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) rangeLo)⟩
  intro X promised
  have count : (∑ j, mistake X (sample j)) =
      ((Finset.univ.filter (fun j => F (sample j) X ≠ f X)).card : ℝ) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro j _
    by_cases correct : F (sample j) X = f X <;> simp [mistake,correct]
  have bound := secure X
  simp only [Y,promised,ite_true,Finset.sum_sub_distrib,count,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  exact Nat.le_floor (sub_pos.mp bound).le

/-- A fixed list approximates the target simultaneously on the entire cube. -/
theorem exists_samples_of_pointwise_error {n : ℕ} {I : Type*} [Fintype I]
    (f : (Fin n → Bool) → Bool) (F : I → (Fin n → Bool) → Bool)
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1)
    (ε δ : ℝ) (δPos : 0 < δ) (δSmall : δ ≤ 1) (range : 0 ≤ ε+δ ∧ ε+δ ≤ 1)
    (errors : ∀ X, (∑ i, if F i X = f X then 0 else mass i) ≤ ε)
    (L : ℕ) (room : (n : ℝ) < (L : ℝ)*δ^2/4) :
    ∃ sample : Fin L → I,
      (∀ X, (Finset.univ.filter (fun j => F (sample j) X ≠ f X)).card ≤ ⌊(L : ℝ)*(ε+δ)⌋₊) ∧
      (⌊(L : ℝ)*(ε+δ)⌋₊ : ℝ) ≤ (L : ℝ)*(ε+δ) := by
  obtain ⟨sample,bound,floorBound⟩ :=
    exists_samples_of_pointwise_error_on f F (fun _ => True) mass nonneg total ε δ δPos δSmall
      range (fun X _ => errors X) L room
  exact ⟨sample,fun X => bound X trivial,floorBound⟩

/-- Preserve the strict rank gap after replacing a probability bound by an integer count. -/
theorem empirical_error_preserves_gap (L D t e : ℕ) (LPos : 0 < L) {p : ℝ}
    (floorBound : (e : ℝ) ≤ (L : ℝ)*p)
    (gap : ((2^t-1 : ℕ) : ℝ) < ((D+1 : ℕ) : ℝ)*(1-2*p)) :
    0 < L-2*e ∧ L*(2^t-1) < (D+1)*(L-2*e) := by
  have realL : (0 : ℝ) < L := by exact_mod_cast LPos
  have factor : (L : ℝ)*(1-2*p) ≤ (L : ℝ)-2*(e : ℝ) := by
    linarith
  have degreeNonneg : (0 : ℝ) ≤ ((D+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have strict : (L : ℝ)*((2^t-1 : ℕ) : ℝ) <
      ((D+1 : ℕ) : ℝ)*((L : ℝ)-2*(e : ℝ)) := calc
    _ < (L : ℝ)*(((D+1 : ℕ) : ℝ)*(1-2*p)) := mul_lt_mul_of_pos_left gap realL
    _ = ((D+1 : ℕ) : ℝ)*((L : ℝ)*(1-2*p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left factor degreeNonneg
  have realDeficit : 0 < (L : ℝ)-2*(e : ℝ) := by
    by_contra! depleted
    have upper := mul_nonpos_of_nonneg_of_nonpos degreeNonneg depleted
    exact (not_lt_of_ge upper) ((by positivity : 0 ≤ (L : ℝ)*((2^t-1 : ℕ) : ℝ)).trans_lt strict)
  have natDeficit : 2*e < L := by exact_mod_cast sub_pos.mp realDeficit
  have castDeficit : ((L-2*e : ℕ) : ℝ) = (L : ℝ)-2*(e : ℝ) := by
    rw [Nat.cast_sub natDeficit.le]
    push_cast
    rfl
  rw [← castDeficit] at strict
  exact ⟨Nat.sub_pos_of_lt natDeficit,by exact_mod_cast strict⟩

end PEqualNP.ResolutionCover.SliceComparator
