import Mathlib

namespace ParityRelay

/-- The all-even phase is the strongest requirement for a network of implication
relays. Its lift criterion is reachability of an enabled input at the output. -/
theorem arbitrary_phases_iff {V : Type*} (edge : V → V → Prop) (root : V)
    (input : V → Bool) (cap : Bool) :
    (∀ phase : V → Bool, ∃ a b : V → Bool,
        (∀ v, (a v ^^ b v) = phase v) ∧
        (∀ v, input v = true → a v = true) ∧
        (∀ u v, edge u v → b u = true → a v = true) ∧
        (b root = true → cap = true)) ↔
      ∀ v, Relation.ReflTransGen edge v root → input v = true → cap = true := by
  constructor
  · intro allPhases v hv hInput
    obtain ⟨a, b, hPhase, hInputA, hEdge, hCap⟩ := allPhases (fun _ => false)
    have hEq (w : V) : a w = b w := by
      have h := hPhase w
      cases ha : a w <;> cases hb : b w <;> simp_all
    have propagate {u w : V} (hPath : Relation.ReflTransGen edge u w)
        (hu : b u = true) : b w = true := by
      induction hPath with
      | refl => exact hu
      | tail _ hNext prev =>
        simpa only [hEq] using hEdge _ _ hNext prev
    exact hCap (propagate hv (hEq v ▸ hInputA v hInput))
  · intro h phase
    classical
    let bound (v : V) : Bool := if Relation.ReflTransGen edge v root then cap else true
    have hBoundInput (v : V) (hi : input v = true) : bound v = true := by
      by_cases hPath : Relation.ReflTransGen edge v root
      · simp [bound, h v hPath hi]
      · simp [bound, hPath]
    have hBoundStep (u v : V) (he : edge u v) (hbu : bound u = true) : bound v = true := by
      by_cases hPath : Relation.ReflTransGen edge v root
      · have hPrefix := Relation.ReflTransGen.head he hPath
        simpa [bound, hPath] using (show cap = true by simpa [bound, hPrefix] using hbu)
      · simp [bound, hPath]
    refine ⟨fun v => bound v || phase v, fun v => bound v && !phase v, ?_, ?_, ?_, ?_⟩
    · intro v
      cases hp : phase v <;> cases hb : bound v <;> simp [hp, hb]
    · intro v hv
      simp [hBoundInput v hv]
    · intro u v he hu
      have hb : bound u = true := by
        cases hValue : bound u
        · simp [hValue] at hu
        · rfl
      simp [hBoundStep u v he hb]
    · intro hw
      have hb : bound root = true := by
        cases hValue : bound root
        · simp [hValue] at hw
        · rfl
      simpa [bound, Relation.ReflTransGen.refl] using hb

end ParityRelay

#print axioms ParityRelay.arbitrary_phases_iff
