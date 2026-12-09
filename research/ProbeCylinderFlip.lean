import BaselineProbeRestriction

namespace PEqualNP.Research.BaselineProbeRestriction

variable {ι α : Type*}

/-- Changing the answer at one variable cannot change the trace through the
    first query of that variable. -/
theorem trace_prefix_through_flip (t : ProbeTree ι α) (x y : ι → Bool)
    (i : ι) (agree : ∀ j ≠ i, y j = x j)
    (before after : List ι) (first : i ∉ before)
    (trace : t.trace x = before ++ i :: after) :
    ∃ rest, t.trace y = before ++ i :: rest := by
  induction t generalizing before after with
  | leaf a =>
    simp [ProbeTree.trace] at trace
  | node j t₀ t₁ ih₀ ih₁ =>
    cases before with
    | nil =>
      have same : j = i := by simpa [ProbeTree.trace] using congrArg List.head? trace
      subst j
      exact ⟨_, rfl⟩
    | cons a before =>
      obtain ⟨head, tail⟩ := List.cons.inj trace
      subst a
      have distinct : j ≠ i := by
        intro same
        exact first (by simp [same])
      have first' : i ∉ before := by
        intro member
        exact first (by simp [member])
      have hy := agree j distinct
      cases hx : x j with
      | false =>
        obtain ⟨rest, hrest⟩ := ih₀ before after first'
          (by simpa [hx] using tail)
        exact ⟨rest, by simp [ProbeTree.trace, hy, hx, hrest]⟩
      | true =>
        obtain ⟨rest, hrest⟩ := ih₁ before after first'
          (by simpa [hx] using tail)
        exact ⟨rest, by simp [ProbeTree.trace, hy, hx, hrest]⟩

def freeTrace [DecidableEq ι] (fixed : Finset ι) (trace : List ι) : List ι :=
  trace.filter (fun j => decide (j ∉ fixed))

/-- On a fixed-answer cylinder, flipping the last free query of a
    maximum-free trace preserves its entire free trace. -/
theorem free_trace_eq_after_last_flip [DecidableEq ι]
    (t : ProbeTree ι α) (x : ι → Bool) (fixed : Finset ι)
    (i : ι) (free : i ∉ fixed)
    (before after : List ι) (first : i ∉ before)
    (trace : t.trace x = before ++ i :: after)
    (last : freeTrace fixed after = [])
    (maximal : ∀ y : ι → Bool, (∀ j ∈ fixed, y j = x j) →
      (freeTrace fixed (t.trace y)).length ≤ (freeTrace fixed (t.trace x)).length) :
    freeTrace fixed (t.trace (Function.update x i (!x i))) =
      freeTrace fixed (t.trace x) := by
  let y := Function.update x i (!x i)
  have agrees : ∀ j ≠ i, y j = x j := fun j hj => Function.update_of_ne hj _ _
  have cylinder : ∀ j ∈ fixed, y j = x j := by
    intro j hj
    apply agrees j
    intro same
    exact free (same ▸ hj)
  obtain ⟨rest, changed⟩ := trace_prefix_through_flip t x y i agrees before after first trace
  change freeTrace fixed (t.trace y) = freeTrace fixed (t.trace x)
  have upper := maximal y cylinder
  have free' : decide (i ∉ fixed) = true := decide_eq_true free
  simp only [trace, changed, freeTrace, List.filter_append, List.filter_cons, free',
    ↓reduceIte, List.length_append, List.length_cons] at upper ⊢
  unfold freeTrace at last
  rw [last] at upper ⊢
  have empty : (rest.filter (fun j => decide (j ∉ fixed))).length = 0 := by
    simp only [List.length_nil] at upper
    omega
  rw [List.length_eq_zero_iff.mp empty]

/-- If the fixed queries are mandatory throughout the cylinder, the last
    free flip preserves the query support and changes the parity of its answers. -/
theorem trace_support_eq_and_parity_ne_after_last_flip [DecidableEq ι]
    (t : ProbeTree ι α) (x : ι → Bool) (fixed : Finset ι)
    (i : ι) (free : i ∉ fixed)
    (before after : List ι) (first : i ∉ before)
    (trace : t.trace x = before ++ i :: after)
    (last : freeTrace fixed after = [])
    (maximal : ∀ y : ι → Bool, (∀ j ∈ fixed, y j = x j) →
      (freeTrace fixed (t.trace y)).length ≤ (freeTrace fixed (t.trace x)).length)
    (mandatory : ∀ y : ι → Bool, (∀ j ∈ fixed, y j = x j) →
      ∀ j ∈ fixed, j ∈ t.trace y ↔ j ∈ t.trace x) :
    let y := Function.update x i (!x i)
    (t.trace y).toFinset = (t.trace x).toFinset ∧
      (∑ j ∈ (t.trace y).toFinset, (if y j then 1 else 0) : ZMod 2) ≠
        ∑ j ∈ (t.trace x).toFinset, (if x j then 1 else 0) := by
  let y := Function.update x i (!x i)
  change (t.trace y).toFinset = (t.trace x).toFinset ∧ _
  have agrees : ∀ j ≠ i, y j = x j := fun j hj => Function.update_of_ne hj _ _
  have cylinder : ∀ j ∈ fixed, y j = x j := by
    intro j hj
    apply agrees j
    intro same
    exact free (same ▸ hj)
  have freeEq := free_trace_eq_after_last_flip t x fixed i free before after first trace last maximal
  change freeTrace fixed (t.trace y) = freeTrace fixed (t.trace x) at freeEq
  have supportEq : (t.trace y).toFinset = (t.trace x).toFinset := by
    ext j
    simp only [List.mem_toFinset]
    by_cases hj : j ∈ fixed
    · exact mandatory y cylinder j hj
    · have membership := congrArg (fun list : List ι => j ∈ list) freeEq
      simpa [freeTrace, List.mem_filter, hj] using membership
  refine ⟨supportEq, ?_⟩
  rw [supportEq]
  let support := (t.trace x).toFinset
  have queried : i ∈ support := by simp [support, trace]
  have remainder :
      (∑ j ∈ support.erase i, (if y j then 1 else 0) : ZMod 2) =
        ∑ j ∈ support.erase i, (if x j then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [agrees j (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ _ queried, ← Finset.sum_erase_add _ _ queried, remainder]
  rw [Function.update_self]
  intro equal
  have bitEqual := add_left_cancel equal
  cases value : x i <;> simp [value] at bitEqual

end PEqualNP.Research.BaselineProbeRestriction

#print axioms PEqualNP.Research.BaselineProbeRestriction.trace_support_eq_and_parity_ne_after_last_flip
