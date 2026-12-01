import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.SupClosed

namespace PEqualNP.GlobalSchaeferTime

/-- Every nonempty positive fiber is the principal filter of its least element
on the meet-closed domain. -/
theorem bit_principal_or_zero {α : Type*} [Finite α] [SemilatticeInf α]
    {domain : Set α} (closed : InfClosed domain) (f : α → Bool)
    (preserves : ∀ ⦃x y⦄, x ∈ domain → y ∈ domain → f (x ⊓ y) = f x ⊓ f y) :
    (∀ x ∈ domain, f x = false) ∨
      ∃ p ∈ domain, f p = true ∧ ∀ x ∈ domain, (f x = true ↔ p ≤ x) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  by_cases positive : ∃ x ∈ domain, f x = true
  · let fiber : Set α := {x | x ∈ domain ∧ f x = true}
    let values := Finset.univ.filter (fun x => x ∈ fiber)
    have nonempty : values.Nonempty := by
      obtain ⟨x, hx, hfx⟩ := positive
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hfx⟩⟩
    have fiberClosed : InfClosed fiber := by
      intro x hx y hy
      refine ⟨closed hx.1 hy.1, ?_⟩
      rw [preserves hx.1 hy.1, hx.2, hy.2, inf_idem]
    let p := values.inf' nonempty id
    have hp : p ∈ fiber :=
      fiberClosed.finsetInf'_mem nonempty fun _ hx => (Finset.mem_filter.mp hx).2
    refine Or.inr ⟨p, hp.1, hp.2, fun x hx => ⟨?_, ?_⟩⟩
    · intro accepted
      exact Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, accepted⟩)
    · intro hpx
      have eq := preserves hp.1 hx
      rw [inf_eq_left.mpr hpx, hp.2] at eq
      have le : (true : Bool) ≤ f x := eq ▸ inf_le_right
      exact Bool.le_iff_imp.mp le rfl
  · refine Or.inl fun x hx => ?_
    cases hfx : f x with
    | false => rfl
    | true => exact (positive ⟨x, hx, hfx⟩).elim

abbrev Word (n : ℕ) := Fin n → Bool

/-- A partial function with a meet-closed graph has constant or conjunctive outputs
on its domain. The word specifying the principal filter records the support. -/
theorem graph_bit_principal_or_zero {n m : ℕ} (relation : Word n → Word m → Prop)
    (closed : ∀ ⦃x x' y y'⦄, relation x y → relation x' y' → relation (x ⊓ x') (y ⊓ y'))
    (unique : ∀ ⦃x y y'⦄, relation x y → relation x y' → y = y')
    (i : Fin m) :
    (∀ x y, relation x y → y i = false) ∨
      ∃ p q, relation p q ∧ q i = true ∧
        ∀ x y, relation x y → (y i = true ↔ p ≤ x) := by
  classical
  let domain : Set (Word n) := {x | ∃ y, relation x y}
  let f (x : Word n) : Bool := if h : x ∈ domain then (Classical.choose h) i else false
  have eval {x y} (edge : relation x y) : f x = y i := by
    have hx : x ∈ domain := ⟨y, edge⟩
    change (if h : x ∈ domain then (Classical.choose h) i else false) = _
    rw [dite_eq_left hx]
    exact congrArg (fun z => z i) (unique (Classical.choose_spec hx) edge)
  have domainClosed : InfClosed domain := by
    rintro x ⟨y, edge⟩ x' ⟨y', edge'⟩
    exact ⟨y ⊓ y', closed edge edge'⟩
  have preserves : ∀ ⦃x x'⦄, x ∈ domain → x' ∈ domain → f (x ⊓ x') = f x ⊓ f x' := by
    rintro x x' ⟨y, edge⟩ ⟨y', edge'⟩
    rw [eval (closed edge edge'), eval edge, eval edge']
    rfl
  rcases bit_principal_or_zero domainClosed f preserves with zero | ⟨p, hp, value, principal⟩
  · exact Or.inl fun x y edge => (eval edge).symm.trans (zero x ⟨y, edge⟩)
  · obtain ⟨q, edge⟩ := hp
    refine Or.inr ⟨p, q, edge, (eval edge).symm.trans value, fun x y h => ?_⟩
    simpa only [eval h] using principal x ⟨y, h⟩

end PEqualNP.GlobalSchaeferTime
