import DropErrorEnvelope
import EndpointWeightedRound

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {α : Type*} {n Q K t : ℕ}

noncomputable def rationalProfileError (Q : ℕ) (e : α → ℕ) (x : α) : ℝ := (e x : ℝ)/(Q : ℝ)

/-- Rounding both endpoints down preserves integer lower and upper bounds
on the length of an interval. -/
theorem natFloor_preserves_interval {A B : ℝ} {lo hi : ℕ}
    (nonneg : 0 ≤ A) (lower : (lo : ℝ) ≤ B-A) (upper : B-A ≤ (hi : ℝ)) :
    ⌊A⌋₊+lo ≤ ⌊B⌋₊ ∧ ⌊B⌋₊ ≤ ⌊A⌋₊+hi := by
  have left : A+(lo : ℝ) ≤ B := by linarith
  have right : B ≤ A+(hi : ℝ) := by linarith
  exact ⟨by simpa only [Nat.floor_add_natCast nonneg] using Nat.floor_mono left,
    by simpa only [Nat.floor_add_natCast nonneg] using Nat.floor_mono right⟩

/-- Rational probability bounds can be represented by integer rank and
vote-rank sums with the same denominator. -/
theorem rational_profile_integer_envelope [Preorder α]
    (P : α → Prop) (f : α → Bool) (e : α → ℕ)
    (positive : 0 < Q) (valid : ∀ x, P x → e x ≤ Q)
    (A B : α → ℝ) (A_mono : Monotone A) (B_mono : Monotone B)
    (cap : ∀ x, 0 ≤ A x ∧ A x ≤ (K : ℝ))
    (fit : ∀ x, promisedErrorLower P f (rationalProfileError Q e) x ≤ B x-A x ∧
      B x-A x ≤ promisedErrorUpper P f (rationalProfileError Q e) x) :
    ∃ a b : α → ℕ, Monotone a ∧ Monotone b ∧
      (∀ x, a x ≤ Q*K ∧ a x ≤ b x ∧ b x ≤ a x+Q) ∧
      ∀ x, P x → (f x = true → a x+(Q-e x) ≤ b x) ∧ (f x = false → b x ≤ a x+e x) := by
  classical
  let a (x : α) := ⌊(Q : ℝ)*A x⌋₊
  let b (x : α) := ⌊(Q : ℝ)*B x⌋₊
  let lower (x : α) : ℕ := if P x ∧ f x = true then Q-e x else 0
  let upper (x : α) : ℕ := if P x ∧ f x = false then e x else Q
  have Qpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast positive
  have lowCast (x : α) : (lower x : ℝ) = (Q : ℝ)*promisedErrorLower P f (rationalProfileError Q e) x := by
    by_cases yes : P x ∧ f x = true
    · simp only [lower,ite_eq_left yes,promisedErrorLower,rationalProfileError,Nat.cast_sub (valid x yes.1)]
      field_simp [ne_of_gt Qpos]
    · simp [lower,yes,promisedErrorLower]
  have highCast (x : α) : (upper x : ℝ) = (Q : ℝ)*promisedErrorUpper P f (rationalProfileError Q e) x := by
    by_cases no : P x ∧ f x = false
    · simp only [upper,ite_eq_left no,promisedErrorUpper,rationalProfileError]
      field_simp [ne_of_gt Qpos]
    · simp [upper,no,promisedErrorUpper]
  have rounded (x : α) : a x+lower x ≤ b x ∧ b x ≤ a x+upper x := by
    apply natFloor_preserves_interval (mul_nonneg Qpos.le (cap x).1)
    · rw [lowCast,← mul_sub]
      exact mul_le_mul_of_nonneg_left (fit x).1 Qpos.le
    · rw [highCast,← mul_sub]
      exact mul_le_mul_of_nonneg_left (fit x).2 Qpos.le
  have rankCap (x : α) : a x ≤ Q*K := calc
    a x ≤ ⌊(Q : ℝ)*(K : ℝ)⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left (cap x).2 Qpos.le)
    _ = _ := by rw [← Nat.cast_mul,Nat.floor_natCast]
  refine ⟨a,b,
    fun _ _ ordered => Nat.floor_mono (mul_le_mul_of_nonneg_left (A_mono ordered) Qpos.le),
    fun _ _ ordered => Nat.floor_mono (mul_le_mul_of_nonneg_left (B_mono ordered) Qpos.le),?_,?_⟩
  · intro x
    have thin : upper x ≤ Q := by
      by_cases no : P x ∧ f x = false
      · simpa only [upper,ite_eq_left no] using valid x no.1
      · simp [upper,no]
    exact ⟨rankCap x,(Nat.le_add_right _ _).trans (rounded x).1,
      (rounded x).2.trans (Nat.add_le_add_left thin _)⟩
  · intro x promise
    constructor
    · intro yes
      simpa only [lower,ite_eq_left (And.intro promise yes)] using (rounded x).1
    · intro no
      simpa only [upper,ite_eq_left (And.intro promise no)] using (rounded x).2

def rationalProfileGateBudget (n t : ℕ) : ℕ :=
  perTargetApproxGateBudget (2^t-1) (monotoneTruthTableBudget n)

private theorem rational_profile_round_compiles
    (a b : (Fin n → Bool) → ℕ) (A_mono : Monotone a) (B_mono : Monotone b)
    (cap : ∀ X, a X ≤ Q*(2^t-1)) (width : ∀ X, b X ≤ a X+Q) (j : Fin Q) :
    NegationComputes (rationalProfileGateBudget n t) t (fun X => offsetRoundedBit (a X) (b X) j) := by
  let K := 2^t-1
  let S (X : Fin n → Bool) := offsetRoundedScore (a X) (b X) j
  have positive : 0 < Q := Nat.zero_lt_of_lt j.isLt
  have range (X : Fin n → Bool) : S X ≤ 2*K+1 := by
    have leftCap : a X ≤ K*Q := by simpa only [Nat.mul_comm _ Q,K] using cap X
    have rightCap : b X ≤ a X+Q := width X
    have shift := j.isLt
    have left : (a X+j.val)/Q < K+1 := (Nat.div_lt_iff_lt_mul positive).mpr (by
      rw [Nat.add_mul,one_mul]
      omega)
    have right : (b X+j.val)/Q < K+2 := (Nat.div_lt_iff_lt_mul positive).mpr (by
      rw [Nat.add_mul,two_mul]
      omega)
    unfold S offsetRoundedScore
    omega
  have parity (X : Fin n → Bool) : S X % 2 = (offsetRoundedBit (a X) (b X) j).toNat := by
    change S X % 2 = (decide (S X % 2 = 1)).toNat
    rcases Nat.mod_two_eq_zero_or_one (S X) with zero | one
    · simp [zero]
    · simp [one]
  have thresholds (k : ℕ) :
      MonotoneComputes (monotoneTruthTableBudget n) (fun X => decide (k ≤ S X)) := by
    apply monotone_compiles_truthTable
    intro X Y ordered
    apply Bool.le_iff_imp.mpr
    simp only [decide_eq_true_eq]
    exact fun yes => yes.trans (offsetRoundedScore_le j (A_mono ordered) (B_mono ordered))
  have power : K+1 ≤ 2^t := by
    have nonzero : 0 < (2 : ℕ)^t := pow_pos (by decide) _
    dsimp only [K]
    omega
  exact negation_compiles_bounded_parity_score S range parity thresholds power

/-- The weighted descent inequalities suffice for a uniform family on Q
seeds with the specified rational error at each promised input. -/
theorem rational_drop_profile_sufficient (P : (Fin n → Bool) → Prop)
    (f : (Fin n → Bool) → Bool) (e : (Fin n → Bool) → ℕ)
    (positive : 0 < Q) (valid : ∀ X, P X → e X ≤ Q)
    (bound : ∀ steps,
      OrderedProfileDrops (fun X => P X ∧ f X = true) (fun X => P X ∧ f X = false) steps →
      profileDropWeight (promisedErrorLower P f (rationalProfileError Q e))
        (promisedErrorUpper P f (rationalProfileError Q e)) steps ≤ ((2^t-1 : ℕ) : ℝ)) :
    ∃ F : Fin Q → (Fin n → Bool) → Bool,
      (∀ j, NegationComputes (rationalProfileGateBudget n t) t (F j)) ∧
      ∀ X, P X → (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e X ∧
        (∑ j, if F j X = f X then 0 else (1 : ℝ)/(Q : ℝ)) ≤ rationalProfileError Q e X := by
  classical
  have Qpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast positive
  have validReal (X : Fin n → Bool) (promised : P X) :
      0 ≤ rationalProfileError Q e X ∧ rationalProfileError Q e X ≤ 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) Qpos.le, (div_le_one₀ Qpos).mpr (by exact_mod_cast valid X promised)⟩
  obtain ⟨A,B,A_mono,B_mono,cap,fit⟩ :=
    (monotone_error_envelope_iff P f (rationalProfileError Q e) validReal (2^t-1)).mpr bound
  obtain ⟨a,b,a_mono,b_mono,range,cuts⟩ :=
    rational_profile_integer_envelope P f e positive valid A B A_mono B_mono cap fit
  let F (j : Fin Q) (X : Fin n → Bool) := offsetRoundedBit (a X) (b X) j
  refine ⟨F,rational_profile_round_compiles a b a_mono b_mono
    (fun X => (range X).1) (fun X => (range X).2.2),?_⟩
  intro X promised
  have ones : (Finset.univ.filter (fun j => F j X = true)).card = b X-a X := calc
    _ = ∑ j, if F j X = true then (1 : ℕ) else 0 := by
      simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun j => F j X = true) Finset.univ).symm
    _ = ∑ j, (F j X).toNat := by
      apply Finset.sum_congr rfl
      intro j _
      cases F j X <;> rfl
    _ = _ := offsetRoundedBit_count (a X) (b X) positive (range X).2.1 (range X).2.2
  let wrong := Finset.univ.filter (fun j => F j X ≠ f X)
  have count : wrong.card ≤ e X := by
    change (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e X
    cases side : f X
    · have high := (cuts X promised).2 side
      simp only [ne_eq,Bool.not_eq_false,ones]
      omega
    · have low := (cuts X promised).1 side
      have split := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin Q))) (fun j => F j X = true)
      rw [Finset.card_univ,Fintype.card_fin,ones] at split
      simp only [ne_eq]
      omega
  refine ⟨count,?_⟩
  calc
    _ = ∑ _ ∈ wrong, (1 : ℝ)/(Q : ℝ) := by
      rw [show wrong = Finset.univ.filter _ from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases equal : F j X = f X <;> simp [equal]
    _ = (wrong.card : ℝ)/(Q : ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast count) Qpos.le

end PEqualNP.ResolutionCover.SliceComparator
