import Mathlib

open Finset

namespace OneHotLineMoments

variable {C I : Type*} [Fintype C] [DecidableEq C] [DecidableEq I]

/-- The Boolean cube is indexed by supports. Labels may be arbitrary real weights. -/
def moment (z : Finset C → ℝ) (S : Finset C) : ℝ :=
  ∑ T : Finset C, if S ⊆ T then z T else 0

def block (π : C → I) (i : I) := univ.filter fun c ↦ π c = i

def multiplicity (π : C → I) (T : Finset C) (i : I) : ℕ :=
  ((block π i).filter fun c ↦ c ∈ T).card

def oneHot (π : C → I) (T : Finset C) : Prop :=
  ∀ i, multiplicity π T i = 1

def consistent (π : C → I) (M : Finset C → ℝ) (d : ℕ) : Prop :=
  (∀ c e, c ≠ e → π c = π e → M {c,e} = 0) ∧
  ∀ (S : Finset C), S.card < d → ∀ i ∉ S.image π,
    ∑ c ∈ block π i, M (insert c S) = M S

theorem contraction (π : C → I) (z : Finset C → ℝ) (i : I) (S : Finset C) :
    (∑ c ∈ block π i, moment z (insert c S)) =
      ∑ T : Finset C, if S ⊆ T then multiplicity π T i * z T else 0 := by
  unfold moment
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  simp only [insert_subset_iff]
  by_cases h : S ⊆ T
  · simp only [h, and_true, ite_true, ← sum_filter, sum_const, nsmul_eq_mul, multiplicity]
  · simp [h]

theorem support_of_moments (π : C → I) (z M : Finset C → ℝ) (d : ℕ)
    (hz : ∀ T, 0 ≤ z T) (hd : 2 ≤ d) (hM : consistent π M d)
    (hm : ∀ S : Finset C, S.card ≤ d → moment z S = M S) :
    ∀ T, z T ≠ 0 → oneHot π T := by
  have hle (T : Finset C) (hT : z T ≠ 0) (i : I) : multiplicity π T i ≤ 1 := by
    apply card_le_one.mpr
    intro c hc e he
    obtain ⟨hc', hct⟩ := mem_filter.mp hc
    obtain ⟨he', het⟩ := mem_filter.mp he
    by_contra hne
    have hzero : moment z {c, e} = 0 := by
      rw [hm _ (by simp [hne]; omega)]
      exact hM.1 c e hne ((mem_filter.mp hc').2.trans (mem_filter.mp he').2.symm)
    unfold moment at hzero
    have ht (U : Finset C) (_ : U ∈ univ) :
        (0 : ℝ) ≤ if ({c,e} : Finset C) ⊆ U then z U else 0 := by
      split_ifs
      · exact hz U
      · exact le_rfl
    have hterm := (sum_eq_zero_iff_of_nonneg ht).mp hzero T (mem_univ _)
    have hsub : ({c, e} : Finset C) ⊆ T := by rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hct, het⟩
    rw [ite_eq_left hsub] at hterm
    exact hT hterm
  intro T hT i
  have hsum := contraction π z i ∅
  have hleft : (∑ c ∈ block π i, moment z (insert c ∅)) = M ∅ := by
    rw [← hM.2 ∅ (by simp; omega) i (by simp)]
    exact sum_congr rfl (fun c _ ↦ hm _ (by simp; omega))
  rw [hleft, ← hm ∅ (by simp)] at hsum
  simp only [moment, empty_subset, ite_true] at hsum
  have hpoint (U : Finset C) (_ : U ∈ univ) : multiplicity π U i * z U ≤ z U := by
    by_cases hU : z U = 0
    · simp [hU]
    · exact mul_le_of_le_one_left (hz U) (by exact_mod_cast hle U hU i)
  have heq := (sum_eq_sum_iff_of_le hpoint).mp hsum.symm T (mem_univ _)
  have hh : (multiplicity π T i : ℝ) = 1 := (mul_eq_right₀ hT).mp heq
  exact_mod_cast hh

/-- For consistent targets, imposing all moments of orders up to d is exactly
the same as imposing the top order on a one-hot table. With d+1 blocks the
nonzero top-order probes are the individual line sums of that table. -/
theorem matches_iff (π : C → I) (z M : Finset C → ℝ) (d : ℕ)
    [Fintype I] (hz : ∀ T, 0 ≤ z T) (hd : 2 ≤ d) (hb : d ≤ Fintype.card I) (hM : consistent π M d) :
    (∀ S : Finset C, S.card ≤ d → moment z S = M S) ↔
    (∀ T, z T ≠ 0 → oneHot π T) ∧
      (∀ S : Finset C, S.card = d → moment z S = M S) := by
  constructor
  · intro hm
    exact ⟨support_of_moments π z M d hz hd hM hm, fun S he ↦ hm S he.le⟩
  rintro ⟨hsupp, htop⟩ S hS
  suffices aux : ∀ k : ℕ, ∀ T : Finset C, T.card ≤ d → d - T.card ≤ k → moment z T = M T from
    aux _ S hS le_rfl
  intro k
  induction k with
  | zero =>
    intro T hT hk
    exact htop T (by omega)
  | succ k ih =>
    intro T hT hk
    by_cases he : T.card = d
    · exact htop T he
    have hlt : T.card < d := by omega
    have him : (T.image π).card < (univ : Finset I).card := by
      rw [card_univ]
      exact lt_of_le_of_lt card_image_le (lt_of_lt_of_le hlt hb)
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card him
    have hrec : (∑ c ∈ block π i, moment z (insert c T)) = M T := by
      rw [← hM.2 T hlt i hi]
      apply sum_congr rfl
      intro c hc
      have hn : c ∉ T := fun h ↦ hi (mem_image.mpr ⟨c, h, (mem_filter.mp hc).2⟩)
      apply ih <;> rw [card_insert_of_notMem hn] <;> omega
    rw [← hrec, contraction]
    apply sum_congr rfl
    intro U _
    by_cases hz : z U = 0
    · simp [hz]
    · simp [hsupp U hz i]

end OneHotLineMoments
