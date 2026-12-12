import Mathlib

namespace PEqualNP.Research.BaselineProbeRestriction

inductive ProbeTree (ι α : Type*) where
  | leaf : α → ProbeTree ι α
  | node : ι → ProbeTree ι α → ProbeTree ι α → ProbeTree ι α

def ProbeTree.eval {ι α : Type*} (x : ι → Bool) : ProbeTree ι α → α
  | .leaf a => a
  | .node i t₀ t₁ => if x i then t₁.eval x else t₀.eval x

def ProbeTree.trace {ι α : Type*} (x : ι → Bool) : ProbeTree ι α → List ι
  | .leaf _ => []
  | .node i t₀ t₁ => i :: (if x i then t₁.trace x else t₀.trace x)

/-- Agreement on one path preserves both the path and its leaf. -/
theorem agrees_on_trace {ι α : Type*} (t : ProbeTree ι α) (x y : ι → Bool)
    (agree : ∀ j ∈ t.trace x, y j = x j) :
    t.trace y = t.trace x ∧ t.eval y = t.eval x := by
  induction t with
  | leaf a => exact ⟨rfl, rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    have hi := agree i (by simp [ProbeTree.trace])
    cases hx : x i with
    | false =>
      have hs := ih₀ (fun j hj => agree j (by simp [ProbeTree.trace, hx, hj]))
      simp [ProbeTree.trace, ProbeTree.eval, hi, hx, hs.1, hs.2]
    | true =>
      have hs := ih₁ (fun j hj => agree j (by simp [ProbeTree.trace, hx, hj]))
      simp [ProbeTree.trace, ProbeTree.eval, hi, hx, hs.1, hs.2]

/-- A live set with no baseline or one-flip conflicts makes the restricted
    tree constant or unary. The single queried bit belongs to the baseline path. -/
theorem restrict_to_constant_or_unary {ι α : Type*} [DecidableEq ι]
    (t : ProbeTree ι α) (base : ι → Bool) (live : Set ι)
    (baseline : ∀ i ∈ live, i ∈ t.trace base → ∀ j ∈ live, j ∈ t.trace base → j = i)
    (flipped : ∀ i ∈ live, i ∈ t.trace base → ∀ j ∈ live,
      j ∈ t.trace (Function.update base i (!base i)) → j = i) :
    (∀ y : ι → Bool, (∀ j ∉ live, y j = base j) →
      t.trace y = t.trace base ∧ t.eval y = t.eval base) ∨
    ∃ i ∈ live, i ∈ t.trace base ∧ ∀ y : ι → Bool, (∀ j ∉ live, y j = base j) →
      t.trace y = t.trace (Function.update base i (y i)) ∧
        t.eval y = t.eval (Function.update base i (y i)) := by
  classical
  by_cases existsLive : ∃ i ∈ live, i ∈ t.trace base
  · obtain ⟨i, ilive, observed⟩ := existsLive
    right
    refine ⟨i, ilive, observed, ?_⟩
    intro y fixed
    by_cases unchanged : y i = base i
    · have agree : ∀ j ∈ t.trace base, y j = base j := by
        intro j hj
        by_cases jlive : j ∈ live
        · rw [baseline i ilive observed j jlive hj, unchanged]
        · exact fixed j jlive
      simpa [unchanged] using agrees_on_trace t base y agree
    · have changed : y i = !base i := by
        cases hb : base i <;> cases hy : y i <;> simp_all
      apply agrees_on_trace
      intro j hj
      by_cases same : j = i
      · subst j
        simp
      · have jn : j ∉ live := by
          intro jlive
          exact same (flipped i ilive observed j jlive (by simpa [changed] using hj))
        simpa [Function.update_of_ne same] using fixed j jn
  · left
    intro y fixed
    apply agrees_on_trace
    intro j hj
    exact fixed j (fun jlive => existsLive ⟨j, jlive, hj⟩)

end PEqualNP.Research.BaselineProbeRestriction

#print axioms PEqualNP.Research.BaselineProbeRestriction.restrict_to_constant_or_unary
