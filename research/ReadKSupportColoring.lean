import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.ReadKSupportColoring

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]

def left (support : A → Finset I) (color : I → Bool) : Finset A :=
  Finset.univ.filter fun a => ∀ i ∈ support a, color i = false

def right (support : A → Finset I) (color : I → Bool) : Finset A :=
  Finset.univ.filter fun a => ∀ i ∈ support a, color i = true

def independent (support : A → Finset I) : Finset (A × A) :=
  Finset.univ.filter fun p => Disjoint (support p.1) (support p.2)

private def extendColor (l r : Finset I) (f : ↥((l ∪ r)ᶜ) → Bool) (i : I) : Bool :=
  if hl : i ∈ l then false else if hr : i ∈ r then true else
    f ⟨i, Finset.mem_compl.mpr (Finset.notMem_union.mpr ⟨hl, hr⟩)⟩

private theorem card_pair_fiber (support : A → Finset I) (p : A × A)
    (hd : Disjoint (support p.1) (support p.2)) :
    2 ^ (Fintype.card I - ((support p.1) ∪ (support p.2)).card) ≤
      (Finset.univ.filter (fun color : I → Bool =>
        p.1 ∈ left support color ∧ p.2 ∈ right support color)).card := by
  let l := support p.1
  let r := support p.2
  let embed (f : ↥((l ∪ r)ᶜ) → Bool) :
      ↥(Finset.univ.filter (fun color : I → Bool =>
        p.1 ∈ left support color ∧ p.2 ∈ right support color)) :=
    ⟨extendColor l r f, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, left, right]
      constructor
      · intro i hi
        have hit : i ∈ l := hi
        simp [extendColor, hit]
      · intro i hi
        have hit : i ∈ r := hi
        have miss : i ∉ l := fun has => Finset.disjoint_left.mp hd has hi
        simp [extendColor, miss, hit]⟩
  have injective : Function.Injective embed := by
    intro f g eq
    funext i
    have absent := Finset.notMem_union.mp (Finset.mem_compl.mp i.property)
    have equal := congrFun (congrArg Subtype.val eq) i.val
    simpa [embed, extendColor, absent.1, absent.2] using equal
  have bound := Fintype.card_le_of_injective embed injective
  rw [Fintype.card_fun] at bound
  simp only [Fintype.card_bool, Fintype.card_coe, Finset.card_compl, l, r] at bound
  exact bound

theorem exists_coloring_product (support : A → Finset I) (k : ℕ)
    (capacity : ∀ a, (support a).card ≤ k)
    (used : ∀ a, (support a).Nonempty) :
    ∃ color : I → Bool, Disjoint (left support color) (right support color) ∧
      (independent support).card ≤
        2 ^ (2 * k) * (left support color).card * (right support color).card := by
  let W (color : I → Bool) (p : A × A) : ℕ :=
    if p.1 ∈ left support color ∧ p.2 ∈ right support color then 1 else 0
  let N := Fintype.card I
  have localCount (p : A × A) (hp : p ∈ independent support) :
      2 ^ N ≤ 2 ^ (2 * k) * (∑ color, W color p) := by
    have hd : Disjoint (support p.1) (support p.2) := (Finset.mem_filter.mp hp).2
    have unionCap : (support p.1 ∪ support p.2).card ≤ 2 * k :=
      (Finset.card_union_le _ _).trans (by have := capacity p.1; have := capacity p.2; omega)
    have fiber := card_pair_fiber support p hd
    have eq : ∑ color, W color p =
        (Finset.univ.filter (fun color : I → Bool =>
          p.1 ∈ left support color ∧ p.2 ∈ right support color)).card := by
      rw [Finset.card_filter]
    rw [eq]
    calc
      2 ^ N ≤ 2 ^ (2 * k + (N - (support p.1 ∪ support p.2).card)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ fiber
  have rowCount (color : I → Bool) :
      (∑ p, W color p) = (left support color).card * (right support color).card := by
    rw [← Finset.card_product]
    have eq : (left support color) ×ˢ (right support color) =
        Finset.univ.filter (fun p : A × A =>
          p.1 ∈ left support color ∧ p.2 ∈ right support color) := by
      ext p
      simp
    rw [eq, Finset.card_filter]
  let score (color : I → Bool) := (left support color).card * (right support color).card
  obtain ⟨color, _, hmax⟩ := (Finset.univ : Finset (I → Bool)).exists_max_image score
    Finset.univ_nonempty
  refine ⟨color, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro a hl hr
    obtain ⟨i, hi⟩ := used a
    have hleft := (Finset.mem_filter.mp hl).2 i hi
    have hright := (Finset.mem_filter.mp hr).2 i hi
    rw [hleft] at hright
    contradiction
  have counted :
      (independent support).card * 2 ^ N ≤ 2 ^ N * (2 ^ (2 * k) * score color) := by
    calc
      (independent support).card * 2 ^ N = ∑ p ∈ independent support, 2 ^ N := by simp
      _ ≤ ∑ p ∈ independent support, 2 ^ (2 * k) * (∑ c, W c p) :=
        Finset.sum_le_sum localCount
      _ ≤ ∑ p, 2 ^ (2 * k) * (∑ c, W c p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
      _ = 2 ^ (2 * k) * (∑ c, ∑ p, W c p) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 2 ^ (2 * k) * (∑ _c : I → Bool, score color) := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)
        intro c _
        rw [rowCount]
        exact hmax c (Finset.mem_univ c)
      _ = _ := by
        simp [N, Nat.mul_left_comm]
  rw [Nat.mul_comm (independent support).card] at counted
  simpa [score, Nat.mul_assoc] using Nat.le_of_mul_le_mul_left counted (by positivity)

end PEqualNP.Research.ReadKSupportColoring

#print axioms PEqualNP.Research.ReadKSupportColoring.exists_coloring_product
