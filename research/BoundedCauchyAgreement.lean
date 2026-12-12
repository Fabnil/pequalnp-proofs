import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination

namespace CauchyAgreement

private theorem avoidNat {α : Type} [Fintype α] (f : α → ℚ) :
    ∃ t : ℕ, t ≤ Fintype.card α ∧ ∀ i, (t : ℚ) ≠ f i := by
  classical
  by_contra unavailable
  have occurs (t : Fin (Fintype.card α + 1)) : ∃ i, (t.val : ℚ) = f i := by
    by_contra nohit
    exact unavailable ⟨t.val, Nat.le_of_lt_succ t.isLt, fun i h => nohit ⟨i, h⟩⟩
  choose g hg using occurs
  have injective : Function.Injective g := by
    intro t u h
    have castEq : (t.val : ℚ) = (u.val : ℚ) := (hg t).trans (h ▸ hg u).symm
    apply Fin.ext
    exact_mod_cast castEq
  have impossible : Fintype.card α + 1 ≤ Fintype.card α := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g injective
  exact (Nat.not_succ_le_self _) impossible

/-- A realization of point-line incidences with two bounded nonnegative integer parameters. -/
theorem bounded_rational_realization :
    ∀ (m n : ℕ) (a s : Fin m → ℚ) (x y : Fin n → ℚ),
      (∀ i j, i ≠ j → a i ≠ a j ∨ s i ≠ s j) →
      (∀ j k, j ≠ k → x j ≠ x k ∨ y j ≠ y k) →
      ∃ tNat uNat : ℕ, tNat ≤ n + m * m ∧ uNat ≤ m + (n * n + m * n) ∧
        ∃ (p f : Fin m → ℚ) (q g : Fin n → ℚ),
        (∀ i, p i = a i + s i * tNat) ∧
        (∀ j, q j = y j + uNat * (x j - tNat)) ∧
        (∀ i, f i = 1 / (-(s i + uNat))) ∧
        (∀ j, g j = 1 / (x j - tNat)) ∧
        Function.Injective p ∧ Function.Injective q ∧ (∀ i j, p i ≠ q j) ∧
        ∀ i j, (1 / (p i - q j) = f i * g j ↔ y j = a i + s i * x j) := by
  intro m n a s x y lines points
  let F : Fin n ⊕ (Fin m × Fin m) → ℚ
    | .inl j => x j
    | .inr (i,k) => (a k - a i) / (s i - s k)
  obtain ⟨tNat, tBound, ht⟩ := avoidNat F
  let t : ℚ := tNat
  let p (i : Fin m) := a i + s i * t
  have Hp : Function.Injective p := by
    intro i k hk
    by_contra hi
    have hh : a i + s i*t = a k + s k*t := hk
    have hs : s i ≠ s k := by
      intro same
      rw [same] at hh
      exact (lines i k hi).elim (fun h => h (add_right_cancel hh)) (fun h => h same)
    apply ht (.inr (i,k))
    change t = (a k - a i) / (s i - s k)
    apply (eq_div_iff (sub_ne_zero.mpr hs)).mpr
    linear_combination hh
  have xne (j : Fin n) : x j-t ≠ 0 := sub_ne_zero.mpr (Ne.symm (ht (.inl j)))
  let G : Fin m ⊕ ((Fin n × Fin n) ⊕ (Fin m × Fin n)) → ℚ
    | .inl i => -s i
    | .inr (.inl (j,k)) => (y k-y j)/(x j-x k)
    | .inr (.inr (i,j)) => (p i-y j)/(x j-t)
  obtain ⟨uNat, uBound, hu⟩ := avoidNat G
  let u : ℚ := uNat
  let q (j : Fin n) := y j + u * (x j-t)
  have Hq : Function.Injective q := by
    intro j k hk
    by_contra hj
    have hh : y j + u*(x j-t) = y k + u*(x k-t) := hk
    have hx : x j ≠ x k := by
      intro same
      rw [same] at hh
      exact (points j k hj).elim (fun h => h same) (fun h => h (add_right_cancel hh))
    apply hu (.inr (.inl (j,k)))
    change u = (y k-y j)/(x j-x k)
    apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
    linear_combination hh
  have cross (i : Fin m) (j : Fin n) : p i ≠ q j := by
    intro he
    apply hu (.inr (.inr (i,j)))
    change u = (p i-y j)/(x j-t)
    apply (eq_div_iff (xne j)).mpr
    change p i = y j + u*(x j-t) at he
    linear_combination -he
  refine ⟨tNat, uNat, ?_, ?_, p, fun i => 1 / (-(s i+u)), q, fun j => 1 / (x j-t),
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, Hp, Hq, cross, ?_⟩
  · simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using tBound
  · simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using uBound
  intro i j
  rw [one_div_mul_one_div]
  constructor
  · intro h
    have h' : p i-q j = -(s i+u)*(x j-t) := by
      simpa [one_div] using congrArg (fun z : ℚ => z⁻¹) h
    dsimp [p,q] at h'
    linear_combination -h'
  · intro h
    have h' : p i-q j = -(s i+u)*(x j-t) := by
      dsimp [p,q]
      linear_combination -h
    rw [h']

end CauchyAgreement
