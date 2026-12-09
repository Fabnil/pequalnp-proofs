import OrderedRepairTrees

namespace PEqualNP.Research.OrderedSignedTrace

open PEqualNP.Research.OrderedRepairTrees

variable {Cell State Step : Type*} [DecidableEq Step] [DecidableEq Cell]

private theorem markMass_le_sum [Fintype Cell] {Index : Type*} (family : Finset Index)
    (event : Index → (Cell → Bool) → Prop) (γ : ℝ) (nonneg : 0 ≤ γ) (atMostOne : γ ≤ 1) :
    markMass γ (fun table => ∃ i ∈ family, event i table) ≤
      ∑ i ∈ family, markMass γ (event i) := by
  classical
  have nonnegative : ∀ table : Cell → Bool, 0 ≤ markWeight γ table := by
    intro table
    apply Finset.prod_nonneg
    intro cell _
    split <;> linarith
  unfold markMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro table _
  split_ifs with hit
  · obtain ⟨i, hi, hevent⟩ := hit
    simpa only [ite_eq_left hevent] using
      (Finset.single_le_sum (s := family) (f := fun j => if event j table then markWeight γ table else 0)
        (fun j _ => by split <;> simp_all) hi)
  · exact Finset.sum_nonneg (fun j _ => by split <;> simp_all)

/-- Several different steps may test the same cell. The trace uses the cell's
probability only when the sequence of cell labels has no repetition. -/
theorem labeled_trace_mass_le [Fintype Cell] (choices : State → Finset Step)
    (advance : State → Step → State) (label : Step → Cell) (b : ℕ)
    (bound : ∀ s, (choices s).card ≤ b) (n : ℕ) (start : State)
    (γ : ℝ) (nonneg : 0 ≤ γ) (atMostOne : γ ≤ 1) :
    markMass γ (fun table => ∃ path ∈ traces choices advance n start,
      (path.map label).Nodup ∧ ∀ cell ∈ path.map label, table cell = true) ≤ (b * γ)^n := by
  classical
  let good := (traces choices advance n start).filter (fun path => (path.map label).Nodup)
  let event (path : List Step) (table : Cell → Bool) := ∀ cell ∈ path.map label, table cell = true
  have hevent : (fun table => ∃ path ∈ traces choices advance n start,
      (path.map label).Nodup ∧ event path table) = (fun table => ∃ path ∈ good, event path table) := by
    funext table
    simp [good, and_assoc]
  change markMass γ (fun table => ∃ path ∈ traces choices advance n start,
    (path.map label).Nodup ∧ event path table) ≤ _
  rw [hevent]
  have onePath (path : List Step) (member : path ∈ good) : markMass γ (event path) = γ^n := by
    obtain ⟨pathTrace, distinct⟩ := Finset.mem_filter.mp member
    have h : event path = (fun table => ∀ cell ∈ (path.map label).toFinset, table cell = true) := by
      funext table
      simp [event]
    rw [h, fixed_marks_mass, List.toFinset_card_of_nodup distinct, List.length_map,
      length_of_mem_traces pathTrace]
  have count : good.card ≤ b^n := Finset.card_filter_le _ _ |>.trans (traces_card_le choices advance b bound n start)
  calc
    _ ≤ ∑ path ∈ good, markMass γ (event path) := markMass_le_sum good event γ nonneg atMostOne
    _ = (good.card : ℝ) * γ^n := by
      simp [Finset.sum_congr rfl onePath]
    _ ≤ (b * γ)^n := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (pow_nonneg nonneg _)

omit [DecidableEq Cell] in
theorem bit_and_flag_card_le (offered : Finset Cell) {r : ℕ} (width : offered.card ≤ r) :
    (offered ×ˢ (Finset.univ : Finset Bool)).card ≤ 2*r := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 width

end PEqualNP.Research.OrderedSignedTrace

#print axioms PEqualNP.Research.OrderedSignedTrace.labeled_trace_mass_le
#print axioms PEqualNP.Research.OrderedSignedTrace.bit_and_flag_card_le
