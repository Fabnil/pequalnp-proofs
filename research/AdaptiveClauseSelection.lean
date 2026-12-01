import AffineClauseSelection

namespace PEqualNP.ResolutionCover.SliceComparator.AdaptiveClauseSelection

open AffineClauseSelection
open scoped BigOperators

variable {I B C : Type*} [Fintype I] [DecidableEq I]

noncomputable def branchWeight (uses marked : Finset I) (p : ℝ) : ℝ :=
  ((1 - p)⁻¹) ^ (uses ∩ marked).card

noncomputable def potential (live : Finset B) (uses : B → Finset I) (mass : B → ℝ)
    (marked : Finset I) (heads : ℕ) (p α : ℝ) : ℝ :=
  (∑ term ∈ live, mass term * branchWeight (uses term) marked p) +
    α * ((heads : ℝ) + p * ((Fintype.card I : ℝ) - (marked.card : ℝ)))

omit [Fintype I] in
private theorem branchWeight_insert (uses marked : Finset I) (i : I) (p : ℝ)
    (unseen : i ∉ marked) :
    branchWeight uses (insert i marked) p =
      if i ∈ uses then branchWeight uses marked p / (1-p)
      else branchWeight uses marked p := by
  unfold branchWeight
  by_cases used : i ∈ uses
  · have outside : i ∉ uses ∩ marked := fun h => unseen (Finset.mem_inter.mp h).2
    rw [ite_eq_left used, Finset.inter_insert_of_mem used, Finset.card_insert_of_notMem outside,
      pow_succ, div_eq_mul_inv]
  · rw [ite_eq_right used, Finset.inter_insert_of_notMem used]

private theorem advance (live retained : Finset B) (uses : B → Finset I)
    (mass : B → ℝ) (marked : Finset I) (i : I) (heads : ℕ) (p α : ℝ)
    (lower : 0 < p) (upper : p < 1) (unseen : i ∉ marked)
    (massNonneg : ∀ term, 0 ≤ mass term)
    (survives : retained ⊆ branchesRemaining live uses i) :
    potential live uses mass (insert i marked) heads p α ≤
        potential live uses mass marked heads p α ∨
      potential retained uses mass (insert i marked) (heads+1) p α ≤
        potential live uses mass marked heads p α := by
  let old term := mass term * branchWeight (uses term) marked p
  let new term := mass term * branchWeight (uses term) (insert i marked) p
  let budget := α * ((heads : ℝ) + p * ((Fintype.card I : ℝ) - (marked.card : ℝ)))
  have bound term (h : term ∈ retained) : new term ≤ old term := by
    dsimp [new, old]
    rw [branchWeight_insert _ _ _ _ unseen, ite_eq_right (Finset.mem_filter.mp (survives h)).2]
  have nonnegative term (_ : term ∈ live) : 0 ≤ old term := by
    exact mul_nonneg (massNonneg term) (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr upper.le)) _)
  have tailBudget :
      α * ((heads : ℝ) + p * ((Fintype.card I : ℝ) - ((insert i marked).card : ℝ))) =
        budget - α*p := by
    rw [Finset.card_insert_of_notMem unseen, Nat.cast_add, Nat.cast_one]
    simp only [budget]
    ring
  have headBudget :
      α * (((heads+1 : ℕ) : ℝ) + p * ((Fintype.card I : ℝ) - ((insert i marked).card : ℝ))) =
        budget + α*(1-p) := by
    rw [Finset.card_insert_of_notMem unseen, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    simp only [budget]
    ring
  obtain keep | take := (finite_queue_step_potential live retained uses i old new budget α p
    lower upper survives nonnegative bound).2
  · left
    simpa only [potential, branchWeight_insert _ _ _ _ unseen, mul_ite, mul_div_assoc,
      tailBudget, old, budget, add_sub_assoc] using keep
  · right
    simpa only [potential, headBudget, old, new, budget, add_assoc] using take

/-- Eligibility can vary arbitrarily with the context. Each step either keeps
the context or removes every branch using the selected gate. There is a final
context in which every eligible gate is processed, with bounded potential
and restriction cost. -/
theorem exists_processed_restriction
    (live : C → Finset B) (uses : B → Finset I) (mass : B → ℝ) (eligible : C → Finset I)
    (restrict : C → I → C) (cost : C → ℝ) (R p α : ℝ)
    (lower : 0 < p) (upper : p < 1)
    (massNonneg : ∀ term, 0 ≤ mass term)
    (survives : ∀ c i, i ∈ eligible c → live (restrict c i) ⊆ branchesRemaining (live c) uses i)
    (headCost : ∀ c i, i ∈ eligible c → cost (restrict c i) ≤ cost c + R)
    (start : C) (marked : Finset I) (heads : ℕ) :
    ∃ final : C, ∃ processed : Finset I, ∃ taken : ℕ,
      eligible final ⊆ processed ∧ marked ⊆ processed ∧
      potential (live final) uses mass processed taken p α ≤
        potential (live start) uses mass marked heads p α ∧
      cost final + (heads : ℝ) * R ≤ cost start + (taken : ℝ) * R := by
  classical
  let output (c : C) (m : Finset I) (h : ℕ) : Prop :=
    ∃ final : C, ∃ processed : Finset I, ∃ taken : ℕ,
      eligible final ⊆ processed ∧ m ⊆ processed ∧
      potential (live final) uses mass processed taken p α ≤ potential (live c) uses mass m h p α ∧
      cost final + (h : ℝ) * R ≤ cost c + (taken : ℝ) * R
  have finish (remaining : ℕ) : ∀ (c : C) (m : Finset I) (h : ℕ),
      Fintype.card I - m.card = remaining → output c m h := by
    induction remaining using Nat.strong_induction_on with
    | ind remaining ih =>
      intro c m h count
      by_cases done : eligible c ⊆ m
      · exact ⟨c, m, h, done, Finset.Subset.rfl, le_rfl, le_rfl⟩
      · obtain ⟨i, eligibleI, unseen⟩ := Finset.not_subset.mp done
        let markedNext := insert i m
        have sizeNext : markedNext.card = m.card + 1 := Finset.card_insert_of_notMem unseen
        have decrease : Fintype.card I - markedNext.card < remaining := by
          have limit := Finset.card_le_univ markedNext
          omega
        have included : m ⊆ markedNext := Finset.subset_insert _ _
        obtain keep | take := advance (live c) (live (restrict c i)) uses mass m i h p α
          lower upper unseen massNonneg (survives c i eligibleI)
        · obtain ⟨c', m', h', all, contain, score, charged⟩ :=
            ih _ decrease c markedNext h rfl
          exact ⟨c', m', h', all, included.trans contain, score.trans keep, charged⟩
        · obtain ⟨c', m', h', all, contain, score, charged⟩ :=
            ih _ decrease (restrict c i) markedNext (h+1) rfl
          have costs := headCost c i eligibleI
          rw [Nat.cast_add, Nat.cast_one] at charged
          refine ⟨c', m', h', all, included.trans contain, score.trans take, ?_⟩
          linarith
  exact finish _ start marked heads rfl

end PEqualNP.ResolutionCover.SliceComparator.AdaptiveClauseSelection
