import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Bool.Basic

namespace PnpResearch

/-- For a monotone candidate on a finite partial order, agreement on minimal positive
and maximal negative inputs suffices. The target itself needs no monotonicity hypothesis. -/
theorem eq_of_agree_on_critical_inputs {α : Type*} [Finite α] [PartialOrder α]
    {target candidate : α → Bool} (hmono : Monotone candidate)
    (hpos : ∀ x, Minimal (fun y => target y = true) x → candidate x = true)
    (hneg : ∀ x, Maximal (fun y => target y = false) x → candidate x = false) :
    target = candidate := by
  funext x
  cases hx : target x with
  | false =>
    obtain ⟨y, hxy, hy⟩ := (Set.toFinite {y | target y = false}).exists_le_maximal hx
    have h := hmono hxy
    rw [hneg y hy] at h
    exact (Bool.eq_false_of_le_false h).symm
  | true =>
    have finite : ({y : αᵒᵈ | target y = true} : Set αᵒᵈ).Finite := Set.toFinite _
    obtain ⟨y, hyx, hy⟩ := finite.exists_le_maximal (a := (show αᵒᵈ from x)) hx
    have h := hmono hyx
    rw [hpos y hy] at h
    exact (Bool.eq_true_of_true_le h).symm

end PnpResearch
