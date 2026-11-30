import PerTargetBridge
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

/-- Draw a fixed list of samples whose sum is positive in every test.
The finite product distribution is used only to prove existence of the list. -/
theorem exists_finite_samples_of_mean_margin {A I : Type*} [Fintype A] [Fintype I]
    (Y : A → I → ℝ) (unit : ∀ x i, |Y x i| ≤ 1)
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1)
    (δ : ℝ) (positive : 0 < δ) (small : δ ≤ 1)
    (mean : ∀ x, δ ≤ ∑ i, mass i * Y x i)
    (l : ℕ) (room : (Fintype.card A : ℝ) < Real.exp ((l : ℝ)*δ^2/4)) :
    ∃ sample : Fin l → I, ∀ x, 0 < ∑ j, Y x (sample j) := by
  classical
  let rate : ℝ := δ/2
  let decay : ℝ := δ^2/4
  have rateNonneg : 0 ≤ rate := by dsimp [rate]; linarith
  have rateSmall : rate ≤ 1 := by dsimp [rate]; linarith
  have decayValue : (l : ℝ)*δ^2/4 = (l : ℝ)*decay := by dsimp [decay]; ring
  have oneSample (x : A) (i : I) : Real.exp (-(rate*Y x i)) ≤ 1-rate*Y x i+rate^2 := by
    have smallY : |-(rate*Y x i)| ≤ 1 := by
      rw [abs_neg, abs_mul, abs_of_nonneg rateNonneg]
      exact (mul_le_mul_of_nonneg_left (unit x i) rateNonneg).trans (by simpa using rateSmall)
    have residue :=
      (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le smallY)
    have sqY : (Y x i)^2 ≤ 1 := by
      have sq := pow_le_pow_left₀ (abs_nonneg _) (unit x i) 2
      simpa using sq
    have bounded := mul_le_mul_of_nonneg_left sqY (sq_nonneg rate)
    nlinarith
  have oneMean (x : A) : (∑ i, mass i*Real.exp (-(rate*Y x i))) ≤ Real.exp (-decay) := by
    calc
      _ ≤ ∑ i, mass i * (1-rate*Y x i+rate^2) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (oneSample x i) (nonneg i))
      _ = 1 - rate * (∑ i, mass i * Y x i) + rate^2 := by
        simp_rw [mul_add, mul_sub, mul_one,
          show ∀ i, mass i * (rate * Y x i) = rate * (mass i * Y x i) by intro i; ring]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          total, one_mul]
      _ ≤ 1 - decay := by
        have gained := mul_le_mul_of_nonneg_left (mean x) rateNonneg
        dsimp [rate,decay] at *
        nlinarith
      _ ≤ _ := Real.one_sub_le_exp_neg decay
  let p (sample : Fin l → I) : ℝ := ∏ j, mass (sample j)
  let risk (x : A) (sample : Fin l → I) : ℝ := Real.exp (-rate * ∑ j, Y x (sample j))
  have productTotal : ∑ sample : Fin l → I, p sample = 1 := by
    dsimp only [p]
    rw [← Fintype.prod_sum]
    simp [total]
  have productNonneg (sample : Fin l → I) : 0 ≤ p sample :=
    Finset.prod_nonneg (fun j _ => nonneg (sample j))
  have riskMean (x : A) : (∑ sample, p sample * risk x sample) ≤ Real.exp (-((l : ℝ)*decay)) := by
    have factor (sample : Fin l → I) :
        p sample * risk x sample = ∏ j, mass (sample j) * Real.exp (-(rate*Y x (sample j))) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      dsimp only [p,risk]
      rw [Finset.mul_sum]
      simp only [neg_mul]
    calc
      _ = ∏ _j : Fin l, ∑ i, mass i * Real.exp (-(rate*Y x i)) := by
        simp_rw [factor]
        exact (Fintype.prod_sum (fun (_ : Fin l) (i : I) =>
          mass i * Real.exp (-(rate * Y x i)))).symm
      _ ≤ ∏ _j : Fin l, Real.exp (-decay) := Finset.prod_le_prod₀
        (fun _ _ => Finset.sum_nonneg (fun i _ => mul_nonneg (nonneg i) (Real.exp_nonneg _)))
        (fun _ _ => oneMean x)
      _ = Real.exp (-((l : ℝ)*decay)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        ring
  by_contra! no
  have large (sample : Fin l → I) : 1 ≤ ∑ x, risk x sample := by
    obtain ⟨x,failed⟩ := no sample
    have one : 1 ≤ risk x sample := by
      change 1 ≤ Real.exp (-rate * ∑ j, Y x (sample j))
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr rateNonneg) failed)
    exact one.trans (Finset.single_le_sum
      (fun x (_ : x ∈ Finset.univ) => Real.exp_nonneg (-rate * ∑ j, Y x (sample j)))
      (Finset.mem_univ x))
  have lower : 1 ≤ ∑ sample, p sample * ∑ x, risk x sample := by
    rw [← productTotal]
    exact Finset.sum_le_sum (fun sample _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (large sample) (productNonneg sample))
  have upper : (∑ sample, p sample * ∑ x, risk x sample) ≤
      (Fintype.card A : ℝ)*Real.exp (-((l : ℝ)*decay)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun x _ => riskMean x)).trans_eq (by simp [nsmul_eq_mul])
  have strict : (Fintype.card A : ℝ)*Real.exp (-((l : ℝ)*decay)) < 1 := calc
    _ < Real.exp ((l : ℝ)*decay) * Real.exp (-((l : ℝ)*decay)) :=
      mul_lt_mul_of_pos_right (by simpa only [decayValue] using room) (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact (not_lt_of_ge (lower.trans upper)) strict

variable {n a q s t K l : ℕ} {I : Type*} [Fintype I]
variable {f : (Fin n → Bool) → Bool} {h : (Fin a → Bool) → Bool}

/-- Compile an integer threshold of a sum of bounded ranks as a threshold
of their unary rank tests. -/
theorem monotone_of_rank_sum (R : Fin l → (Fin a → Bool) → ℕ)
    (bounded : ∀ j x, R j x ≤ K)
    (tests : ∀ j k, MonotoneComputes s (rankThreshold (R j) k)) (k : ℕ) :
    MonotoneComputes (l*K*s+(l*K)*(l*K-1)) (fun x => decide (k ≤ ∑ j, R j x)) := by
  let e : (Fin l × Fin K) ≃ Fin (l*K) := finProdFinEquiv
  let bits (i : Fin (l*K)) : (Fin a → Bool) → Bool :=
    rankThreshold (R (e.symm i).1) (e.symm i).2.val
  have count (x : Fin a → Bool) :
      (Finset.univ.filter (fun i => bits i x = true)).card = ∑ j, R j x := by
    have each (j : Fin l) : (∑ i : Fin K, if i.val < R j x then (1 : ℕ) else 0) = R j x := by
      rw [Finset.sum_boole, Fin.card_filter_val_lt, Nat.min_eq_right (bounded j x)]
      exact Nat.cast_id _
    calc
      _ = ∑ i : Fin (l*K), if bits i x = true then 1 else 0 := (Finset.sum_boole _ _).symm
      _ = ∑ p : Fin l × Fin K, if bits (e p) x = true then 1 else 0 := (e.sum_comp _).symm
      _ = ∑ j, R j x := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl (fun j _ => by
          simpa only [bits, Equiv.symm_apply_apply, rankThreshold, decide_eq_true_eq, ← Nat.lt_iff_add_one_le] using each j)
  have compiled := MinPlus.monotone_decides_count_ge bits (fun i => tests _ _) k
  obtain ⟨C,fit,basis,correct⟩ := compiled
  exact ⟨C,fit,basis,fun x => by simpa only [decide_eq_true_eq, ← count x] using correct x⟩

/-- A normalized expected rank margin δ extracts an exact monotone circuit.
The bound uses l samples regardless of the size of the original support. -/
theorem monotone_of_rank_probe_with_margin (ports : Fin n → Bool ⊕ Fin a)
    (yes : ∀ x, h x = true → HasRankDropPairs f q (fun _ => false) (rankProbePivot ports x))
    (no : ∀ x, h x = false → HasRankDropPairs f q (rankProbePivot ports x) (fun _ => true))
    (F : I → (Fin n → Bool) → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (pointError : ∀ X, (∑ j, if F j X = f X then 0 else mass j) ≤ ε)
    (positive : 0<t) (δ : ℝ) (δPos : 0<δ) (δSmall : δ≤1)
    (margin : ((2^t-1 : ℕ) : ℝ)*(1/2+δ) ≤ (q : ℝ)*(1-2*ε))
    (l : ℕ) (room : (a : ℝ)<(l : ℝ)*δ^2/4) :
    let M := l*(2^t-1)
    MonotoneComputes (M*(s+t)+M*(M-1)) h := by
  classical
  let K : ℕ := 2^t-1
  have KPos : 0 < K := by
    have two : (2:ℕ)^1 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [pow_one] at two
    dsimp only [K]
    omega
  have KRPos : (0:ℝ)<(K:ℝ) := by exact_mod_cast KPos
  change MonotoneComputes (l*K*(s+t)+(l*K)*(l*K-1)) h
  choose R mono drops bound tests guards using fun j => monotone_rank_guards_of_negationComputes (compiled j)
  have cap (j : I) (X : Fin n → Bool) : R j X ≤ K := by
    have hi := bound j X
    dsimp only [K]
    omega
  let r (j : I) (x : Fin a → Bool) : ℕ := R j (rankProbePivot ports x)
  let Y (x : Fin a → Bool) (j : I) : ℝ :=
    if h x = true then (r j x : ℝ)/K-1/2 else 1/2-(r j x : ℝ)/K
  have unit (x : Fin a → Bool) (j : I) : |Y x j| ≤ 1 := by
    have lo : 0 ≤ (r j x : ℝ)/(K : ℝ) := by positivity
    have hi : (r j x : ℝ)/(K : ℝ) ≤ 1 := (div_le_one₀ KRPos).mpr (by exact_mod_cast cap j _)
    cases side : h x <;>
      simp only [Y,side,Bool.false_eq_true,ite_false,ite_true] <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨positiveMean,negativeMean⟩ :=
    expected_rank_probe_bounds ports yes no F R mono (fun j => drops j) cap mass nonneg total ε pointError
  have normScore (x : Fin a → Bool) :
      (∑ j, mass j * ((r j x : ℝ)/K)) = (∑ j, mass j*(r j x : ℝ))/(K : ℝ) := by
    simp_rw [← mul_div_assoc]
    rw [Finset.sum_div]
  have mean (x : Fin a → Bool) : δ ≤ ∑ j, mass j * Y x j := by
    have margin' : (K : ℝ)*(1/2+δ) ≤ (q : ℝ)*(1-2*ε) := margin
    cases side : h x
    · have upper := negativeMean x side
      change (∑ j, mass j*(r j x : ℝ)) ≤ (K : ℝ)-(q : ℝ)*(1-2*ε) at upper
      have byDivision : (∑ j, mass j*(r j x : ℝ))/(K : ℝ) ≤ 1/2-δ := by
        apply (div_le_iff₀ KRPos).mpr
        nlinarith
      simp only [Y,side,Bool.false_eq_true,ite_false,mul_sub,Finset.sum_sub_distrib,
        normScore, ← Finset.sum_mul, total, one_mul]
      linarith
    · have lower := positiveMean x side
      change (q : ℝ)*(1-2*ε) ≤ ∑ j, mass j*(r j x : ℝ) at lower
      have byDivision : (1:ℝ)/2+δ ≤ (∑ j, mass j*(r j x : ℝ))/(K : ℝ) := by
        apply (le_div_iff₀ KRPos).mpr
        nlinarith
      simp only [Y,side,ite_true,mul_sub,Finset.sum_sub_distrib,
        normScore, ← Finset.sum_mul, total, one_mul]
      linarith
  have exponentRoom : (Fintype.card (Fin a → Bool) : ℝ) < Real.exp ((l : ℝ)*δ^2/4) := calc
    _ = (2 : ℝ)^a := by simp
    _ ≤ (Real.exp 1)^a := pow_le_pow_left₀ (by norm_num)
      (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)) _
    _ = Real.exp (a : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ < _ := Real.exp_lt_exp.mpr room
  obtain ⟨sample,secure⟩ :=
    exists_finite_samples_of_mean_margin Y unit mass nonneg total δ δPos δSmall mean l exponentRoom
  let sums (x : Fin a → Bool) : ℕ := ∑ j, r (sample j) x
  have divideSum (x) : (∑ j, (r (sample j) x : ℝ)/K) = (sums x : ℝ)/(K : ℝ) := by
    rw [← Finset.sum_div]
    simp [sums]
  have classified (x : Fin a → Bool) : decide (l*K/2+1 ≤ sums x) = h x := by
    have secureX := secure x
    cases side : h x
    · have low : (sums x : ℝ)/(K : ℝ) < (l : ℝ)*(1/2) := by
        simpa only [Y, side, Bool.false_eq_true, ite_false, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, divideSum, sub_pos] using secureX
      have lowNat : 2*sums x < l*K := by
        have lowProd := (div_lt_iff₀ KRPos).mp low
        exact_mod_cast (show (2:ℝ)*(sums x : ℝ) < (l : ℝ)*(K : ℝ) by linarith)
      simp [show ¬ l*K/2+1 ≤ sums x by omega]
    · have high : (l : ℝ)*(1/2) < (sums x : ℝ)/(K : ℝ) := by
        simpa only [Y, side, ite_true, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, divideSum, sub_pos] using secureX
      have highNat : l*K < 2*sums x := by
        have highProd := (lt_div_iff₀ KRPos).mp high
        exact_mod_cast (show (l : ℝ)*(K : ℝ) < (2:ℝ)*(sums x : ℝ) by linarith)
      simp [show l*K/2+1 ≤ sums x by omega]
  apply MonotoneComputes.congr (monotone_of_rank_sum (fun j => r (sample j)) (fun j x => cap (sample j) _)
    (fun j k => (tests (sample j) k).rankProbe ports) (l*K/2+1))
  exact classified

end PEqualNP.ResolutionCover.SliceComparator
