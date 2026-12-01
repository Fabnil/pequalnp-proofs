import CalibratedEndpoint
import PerTargetBridge

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n K : ℕ} {I : Type*} [Fintype I]

/-- The rank and error conditions at the one-third endpoint profile. -/
structure ThirdRankProfile (f : (Fin n → Bool) → Bool)
    (F : I → (Fin n → Bool) → Bool) (R : I → (Fin n → Bool) → ℕ) (mass : I → ℝ) (K : ℕ) : Prop where
  nonneg : ∀ j, 0 ≤ mass j
  total : ∑ j, mass j = 1
  mono : ∀ j, Monotone (R j)
  rises : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y
  cap : ∀ j X, R j X ≤ K
  error : ∀ X, endpointError f F mass X ≤ 1/3
  perfect : endpointError f F mass (fun _ => false) = 0

noncomputable def meanRank (R : I → (Fin n → Bool) → ℕ) (mass : I → ℝ) (X : Fin n → Bool) : ℝ :=
  ∑ j, mass j*(R j X : ℝ)

namespace ThirdRankProfile

variable {f : (Fin n → Bool) → Bool} {F : I → (Fin n → Bool) → Bool}
variable {R : I → (Fin n → Bool) → ℕ} {mass : I → ℝ}
variable (prof : ThirdRankProfile f F R mass K)
include prof

theorem mean_nonneg (X : Fin n → Bool) : 0 ≤ meanRank R mass X :=
  Finset.sum_nonneg fun j _ => mul_nonneg (prof.nonneg j) (Nat.cast_nonneg _)

theorem mean_le_cap (X : Fin n → Bool) : meanRank R mass X ≤ (K : ℝ) := calc
  _ ≤ ∑ j, mass j*(K : ℝ) := Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast prof.cap j X) (prof.nonneg j)
  _ = _ := by rw [← Finset.sum_mul,prof.total,one_mul]

theorem mean_mono : Monotone (meanRank R mass) := by
  intro X Y ordered
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast prof.mono j ordered) (prof.nonneg j)

omit prof in
private theorem mean_gap_sum (A B : Fin n → Bool) :
    (∑ j, mass j*((R j B : ℝ)-(R j A : ℝ))) = meanRank R mass B-meanRank R mass A := by
  simp only [meanRank,mul_sub,Finset.sum_sub_distrib]

theorem mean_gap_of_drops {q : ℕ} {A B : Fin n → Bool} (pairs : HasRankDropPairs f q A B) :
    (q : ℝ)/3 ≤ meanRank R mass B-meanRank R mass A := by
  have bound := pairs.averaged_gap F R prof.mono
    (fun j => prof.rises j) mass prof.nonneg prof.total (1/3) prof.error
  rw [mean_gap_sum] at bound
  linarith

theorem mean_gap_of_one_drop {A X Y B : Fin n → Bool}
    (lo : A ≤ X) (up : X ≤ Y) (hi : Y ≤ B) (yes : f X = true) (no : f Y = false) :
    1/3 ≤ meanRank R mass B-meanRank R mass A := by
  have drop : HasRankDropPairs f 1 A B := by
    refine ⟨lo.trans (up.trans hi),fun _ => X,fun _ => Y,fun _ => ⟨lo,up,hi,yes,no⟩,?_⟩
    intro i j order
    have same : i = j := Subsingleton.elim _ _
    subst j
    exact (lt_irrefl _ order).elim
  simpa using prof.mean_gap_of_drops drop

theorem mean_gap_of_bottom_drops {q : ℕ} (positive : 0 < q)
    (B : Fin n → Bool) (left right : Fin q → Fin n → Bool)
    (up : ∀ i, left i ≤ right i) (final : ∀ i, right i ≤ B)
    (ordered : ∀ ⦃i j⦄, i < j → right i ≤ left j)
    (yes : ∀ i, f (left i) = true) (no : ∀ i, f (right i) = false)
    (first : ∀ i, i.val=0 → left i = (fun _ => false)) :
    ((q : ℝ)+1)/3 ≤ meanRank R mass B-meanRank R mass (fun _ => false) := by
  let gain (i : Fin q) : ℝ := if i.val=0 then 1/3 else 0
  have leftCap (i : Fin q) : (∑ j, if F j (left i) = true then 0 else mass j) ≤ 1/3-gain i := by
    by_cases atZero : i.val=0
    · have err := prof.perfect
      have bottomTrue : f (fun _ => false) = true := (first i atZero) ▸ yes i
      simpa only [first i atZero,gain,atZero,ite_true,sub_self,endpointError,bottomTrue] using err.le
    · simpa only [gain,atZero,ite_false,sub_zero,endpointError,yes i] using prof.error (left i)
  have rightCap (i : Fin q) : (∑ j, if F j (right i) = false then 0 else mass j) ≤ (1/3 : ℝ) := by
    simpa only [endpointError,no i] using prof.error (right i)
  have bound := averaged_rank_gap_of_heterogeneous_drops (fun _ => false) B (fun _ => Bool.false_le _)
    left right (fun _ _ => Bool.false_le _) up final ordered F R prof.mono (fun j => prof.rises j)
    mass prof.nonneg prof.total (fun i => 1/3-gain i) (fun _ => 1/3) leftCap rightCap
  have sums : (∑ i : Fin q, (1-(1/3-gain i)-1/3)) = ((q : ℝ)+1)/3 := calc
    _ = ∑ i : Fin q, ((1/3 : ℝ)+gain i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        show (∑ i : Fin q, gain i) = (1/3 : ℝ) from CriticalPair.sum_gain_at_first positive (1/3)]
      ring
  rwa [sums,mean_gap_sum] at bound

/-- Equality in the average rank bound identifies ranks on every
positive-mass sample. -/
theorem live_rank_eq_of_mean_eq {X Y : Fin n → Bool} (ordered : X ≤ Y)
    (equal : meanRank R mass X = meanRank R mass Y) {j : I} (live : 0 < mass j) :
    R j X = R j Y :=
  CriticalPair.rank_agrees_on_live_sample mass prof.nonneg (fun j _ => prof.mono j ordered) equal live

/-- If the average width equals the minimum intact mass of a drop,
the sample ranks can move only across that drop. -/
theorem saturation_of_drop {A X Y B : Fin n → Bool}
    (lo : A ≤ X) (up : X ≤ Y) (hi : Y ≤ B) (yes : f X = true) (no : f Y = false)
    {eLeft eRight : ℝ} (leftBound : endpointError f F mass X ≤ eLeft)
    (rightBound : endpointError f F mass Y ≤ eRight)
    (room : meanRank R mass B-meanRank R mass A ≤ 1-eLeft-eRight) :
    (∑ j, if R j A < R j B then mass j else 0) = 1-eLeft-eRight ∧
    ∀ j, 0 < mass j → R j X = R j A ∧ R j Y = R j B ∧ R j B ≤ R j A+1 := by
  classical
  let good (j : I) : Prop := F j X = true ∧ F j Y = false
  let indic (j : I) : ℕ := if good j then 1 else 0
  let preserved : ℝ := ∑ j, if good j then mass j else 0
  have leftError := leftBound
  have rightError := rightBound
  unfold endpointError at leftError rightError
  rw [yes] at leftError
  rw [no] at rightError
  have cover : (∑ j, mass j) ≤ preserved +
      (∑ j, if F j X = true then 0 else mass j) +
      (∑ j, if F j Y = false then 0 else mass j) := by
    unfold preserved
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases l : F j X = true <;> by_cases r : F j Y = false <;>
      simp [good,l,r,prof.nonneg j]
  have preserved_ge : 1-eLeft-eRight ≤ preserved := by linarith [prof.total]
  have comparison (j : I) : R j A+indic j ≤ R j B := by
    by_cases ok : good j
    · have rise := (prof.mono j lo).trans_lt
        ((prof.rises j up ok.1 ok.2).trans_le (prof.mono j hi))
      simpa only [indic,ok,ite_true] using Nat.succ_le_of_lt rise
    · simpa only [indic,ok,ite_false,add_zero] using prof.mono j (lo.trans (up.trans hi))
  have splitSum : (∑ j, mass j*((R j A+indic j : ℕ) : ℝ)) = meanRank R mass A+preserved := calc
    _ = ∑ j, (mass j*(R j A : ℝ)+if good j then mass j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases ok : good j <;> simp [indic,ok,Nat.cast_add,mul_add]
    _ = _ := Finset.sum_add_distrib
  have average :
      (∑ j, mass j*((R j A+indic j : ℕ) : ℝ)) ≤ (∑ j, mass j*(R j B : ℝ)) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast comparison j) (prof.nonneg j)
  change _ ≤ meanRank R mass B at average
  rw [splitSum] at average
  have mass_exact : preserved = 1-eLeft-eRight := by linarith
  have equal : (∑ j, mass j*((R j A+indic j : ℕ) : ℝ)) = (∑ j, mass j*(R j B : ℝ)) := by
    rw [splitSum]
    change meanRank R mass A+preserved = meanRank R mass B
    linarith
  have atRank j live := CriticalPair.rank_agrees_on_live_sample mass prof.nonneg
    (fun i _ => comparison i) equal (j:=j) live
  constructor
  · rw [← mass_exact]
    unfold preserved
    apply Finset.sum_congr rfl
    intro j _
    by_cases live : 0 < mass j
    · rw [← atRank j live]
      by_cases ok : good j <;> simp [indic,ok]
    · simp [(not_lt.mp live).antisymm (prof.nonneg j)]
  · intro j live
    have aroundX := prof.mono j lo
    have aroundY := prof.mono j hi
    have between := prof.mono j up
    have finalRank := atRank j live
    by_cases ok : good j
    · have rise := prof.rises j up ok.1 ok.2
      simp only [indic,ok,ite_true] at finalRank
      omega
    · simp only [indic,ok,ite_false,add_zero] at finalRank
      omega

end ThirdRankProfile
end PEqualNP.ResolutionCover.SliceComparator
