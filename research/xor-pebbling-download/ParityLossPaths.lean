import Mathlib

namespace ParityLossPaths

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def Reaches (E : Finset (V × V)) : V → V → Prop :=
  Relation.ReflTransGen fun u v => (u, v) ∈ E

def outDegree (E : Finset (V × V)) (v : V) : ℕ :=
  (E.filter fun e => e.1 = v).card

def inDegree (E : Finset (V × V)) (v : V) : ℕ :=
  (E.filter fun e => e.2 = v).card

/-- A local path certificate implies reachability. The sink's net balance is unrestricted
in this direction, and the edge set may contain additional directed cycles. -/
theorem reaches_of_local_balance [Fintype V] (E : Finset (V × V)) {s t : V}
    (hSource : outDegree E s = inDegree E s + 1)
    (hBalanced : ∀ v, v ≠ s → v ≠ t → outDegree E v = inDegree E v) :
    Reaches E s t := by
  classical
  by_contra hNo
  let R := Finset.univ.filter (Reaches E s)
  have hSourceIn : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hSinkOut : t ∉ R := fun ht => hNo (Finset.mem_filter.mp ht).2
  have hClosed : E.filter (fun e => e.1 ∈ R) ⊆ E.filter (fun e => e.2 ∈ R) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he, hx⟩
    have hr : Reaches E s e.1 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.tail he⟩⟩
  have hLe := Finset.card_le_card hClosed
  rw [← Finset.sum_card_fiberwise_eq_card_filter E R Prod.fst,
    ← Finset.sum_card_fiberwise_eq_card_filter E R Prod.snd] at hLe
  change (∑ v ∈ R, outDegree E v) ≤ ∑ v ∈ R, inDegree E v at hLe
  have hEq : ∀ v ∈ R, outDegree E v = inDegree E v + if v = s then 1 else 0 := by
    intro v hv
    by_cases he : v = s
    · simp [he, hSource]
    · have ht : v ≠ t := fun hh => hSinkOut (hh ▸ hv)
      simp [he, hBalanced v he ht]
  rw [Finset.sum_congr rfl hEq, Finset.sum_add_distrib] at hLe
  simp [hSourceIn] at hLe

/-- A present edge tests the endpoint implication, and an absent edge always lifts. -/
theorem switch_endpoint_iff : ∀ s t p : Bool,
    (∃ u v : Bool, (u ^^ v) = p ∧ (s = true → u = true) ∧ (v = true → t = true)) ↔
      p = true ∨ s = false ∨ t = true := by decide

/-- At even parity a switch pins its endpoint to zero. -/
theorem optional_zero_pin : ∀ x p : Bool,
    (∃ a b : Bool, (a ^^ b) = p ∧ a = true ∧ (b = true → x = false)) ↔
      p = true ∨ x = false := by decide

omit [DecidableEq V] in
/-- Pin switches can be active exactly off the component of the root. -/
theorem root_component_phase {I : Type*} (edge : V → V → Prop)
    (hsym : ∀ ⦃u v⦄, edge u v → edge v u)
    (root : V) (site : I → V) (phase : I → Bool) :
    (∃ x : V → Bool, x root = true ∧ (∀ u v, edge u v → x u = x v) ∧
      (∀ pin, phase pin = true ∨ x (site pin) = false)) ↔
      ∀ pin, Relation.ReflTransGen edge root (site pin) → phase pin = true := by
  constructor
  · rintro ⟨x, hroot, hEdge, hPin⟩ pin hReach
    have monochrome (v : V) (h : Relation.ReflTransGen edge root v) : x v = true := by
      induction h with
      | refl => exact hroot
      | tail _ huv ih => rw [← hEdge _ _ huv, ih]
    exact (hPin pin).resolve_right (by rw [monochrome _ hReach]; decide)
  · intro hPhase
    classical
    let x (v : V) := decide (Relation.ReflTransGen edge root v)
    refine ⟨x, by simp [x, Relation.ReflTransGen.refl], ?_, ?_⟩
    · intro u v huv
      have hr : Relation.ReflTransGen edge root u ↔ Relation.ReflTransGen edge root v :=
        ⟨fun hu => hu.tail huv, fun hv => hv.tail (hsym huv)⟩
      simp only [x, hr]
    · intro pin
      by_cases hr : Relation.ReflTransGen edge root (site pin)
      · exact Or.inl (hPhase pin hr)
      · exact Or.inr (by simp [x, hr])

private def pinPhaseEquiv {I : Type*} (fixed : I → Prop) [DecidablePred fixed] :
    {p : I → Bool // ∀ i, fixed i → p i = true} ≃ ({i : I // ¬ fixed i} → Bool) where
  toFun p i := p.val i.val
  invFun p := ⟨fun i => if h : fixed i then true else p ⟨i, h⟩, by
    intro i hi
    simp [hi]⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    by_cases h : fixed i
    · simp [h, p.property i h]
    · simp [h]
  right_inv p := by
    funext i
    simp [i.property]

/-- A phase constrained on the root component has one free bit per remaining pin. -/
theorem card_pin_phases {I : Type*} [Fintype I] (fixed : I → Prop) [DecidablePred fixed] :
    Nat.card {p : I → Bool // ∀ i, fixed i → p i = true} =
      2 ^ Fintype.card {i : I // ¬ fixed i} := by
  classical
  rw [Nat.card_congr (pinPhaseEquiv fixed), Nat.card_eq_fintype_card]
  simp

#print axioms reaches_of_local_balance
#print axioms switch_endpoint_iff
#print axioms optional_zero_pin
#print axioms root_component_phase
#print axioms card_pin_phases

end ParityLossPaths
