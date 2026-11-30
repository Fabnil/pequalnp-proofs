import SamplePointwiseError

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

/-- A single sample list simultaneously preserves promised accuracy and
an upper bound on one more bounded statistic. -/
theorem exists_samples_with_statistic {n : ℕ} {I : Type*} [Fintype I]
    (f : (Fin n → Bool) → Bool) (F : I → (Fin n → Bool) → Bool)
    (P : (Fin n → Bool) → Prop) (Z : I → ℝ) (bounded : ∀ i, 0 ≤ Z i ∧ Z i ≤ 1)
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1)
    (ε δ : ℝ) (δPos : 0 < δ) (δSmall : δ ≤ 1/2) (range : 0 ≤ ε+δ ∧ ε+δ ≤ 1)
    (errors : ∀ X, P X → (∑ i, if F i X = f X then 0 else mass i) ≤ ε)
    (L : ℕ) (room : (n : ℝ)+1 < (L : ℝ)*δ^2/4) :
    ∃ sample : Fin L → I,
      (∀ X, P X → (Finset.univ.filter (fun j => F (sample j) X ≠ f X)).card ≤ ⌊(L : ℝ)*(ε+δ)⌋₊) ∧
      (⌊(L : ℝ)*(ε+δ)⌋₊ : ℝ) ≤ (L : ℝ)*(ε+δ) ∧
      (∑ j, Z (sample j)) < (L : ℝ)*((∑ i, mass i*Z i)+2*δ) := by
  classical
  let μ := ∑ i, mass i*Z i
  let mistake (X : Fin n → Bool) (i : I) : ℝ := if F i X = f X then 0 else 1
  let test (tag : Option (Fin n → Bool)) (i : I) : ℝ := match tag with
    | none => μ/2-Z i/2+δ
    | some X => if P X then ε+δ-mistake X i else δ
  have meanNonneg : 0 ≤ μ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (bounded i).1
  have meanCap : μ ≤ 1 := calc
    _ ≤ ∑ i, mass i*1 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (bounded i).2 (nonneg i)
    _ = _ := by simpa using total
  have unit (tag : Option (Fin n → Bool)) (i : I) : |test tag i| ≤ 1 := by
    cases tag with
    | none =>
      change |μ/2-Z i/2+δ| ≤ 1
      obtain ⟨lo,hi⟩ := bounded i
      rw [abs_le]
      constructor <;> linarith
    | some X =>
      by_cases promised : P X
      · by_cases correct : F i X = f X <;>
          simp only [test,mistake,promised,correct,ite_true,ite_false,sub_zero,abs_le] <;>
          constructor <;> linarith [range.1,range.2]
      · simp only [test,promised,ite_false,abs_of_pos δPos]
        linarith
  have mean (tag : Option (Fin n → Bool)) : δ ≤ ∑ i, mass i*test tag i := by
    cases tag with
    | none =>
      simp only [test,mul_add,mul_sub,← mul_div_assoc,Finset.sum_add_distrib,
        Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_mul,total,one_mul]
      change δ ≤ μ/2-μ/2+δ
      simp
    | some X =>
      by_cases promised : P X
      · have errorSum : (∑ i, mass i*mistake X i) = ∑ i, if F i X = f X then 0 else mass i := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases correct : F i X = f X <;> simp [mistake,correct]
        have error := errorSum.trans_le (errors X promised)
        simp only [test,promised,ite_true,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total,one_mul]
        linarith
      · simp only [test,promised,ite_false,← Finset.sum_mul,total,one_mul,le_refl]
  have enough : (Fintype.card (Option (Fin n → Bool)) : ℝ) <
      Real.exp ((L : ℝ)*δ^2/4) := calc
    _ = (2 : ℝ)^n+1 := by simp
    _ ≤ (2 : ℝ)^(n+1) := by
      rw [pow_succ]
      have one : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      linarith
    _ ≤ (Real.exp 1)^(n+1) := pow_le_pow_left₀ (by norm_num)
      (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)) _
    _ = Real.exp ((n : ℝ)+1) := by rw [← Real.exp_nat_mul,mul_one]; push_cast; rfl
    _ < _ := Real.exp_lt_exp.mpr room
  obtain ⟨sample,secure⟩ := exists_finite_samples_of_mean_margin test unit mass nonneg total δ δPos
    (by linarith) mean L enough
  refine ⟨sample,?_,Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) range.1),?_⟩
  · intro X promised
    have count : (∑ j, mistake X (sample j)) =
        ((Finset.univ.filter (fun j => F (sample j) X ≠ f X)).card : ℝ) := by
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro j _
      by_cases correct : F (sample j) X = f X <;> simp [mistake,correct]
    have bound := secure (some X)
    simp only [test,promised,ite_true,Finset.sum_sub_distrib,count,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
    exact Nat.le_floor (sub_pos.mp bound).le
  · have bound := secure none
    simp only [test,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
    change (∑ j, Z (sample j)) < (L : ℝ)*(μ+2*δ)
    linarith

end PEqualNP.ResolutionCover.SliceComparator
