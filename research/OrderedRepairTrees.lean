import Mathlib

namespace PEqualNP.Research.OrderedRepairTrees

open scoped BigOperators

variable {Cell State Step : Type*} [DecidableEq Cell] [DecidableEq Step]

structure Clause (Cell : Type*) where
  positive : Finset Cell
  negative : Finset Cell

def Clause.accepts (clause : Clause Cell) (table : Finset Cell) : Prop :=
  (∃ a ∈ clause.positive, a ∈ table) ∨ (∃ a ∈ clause.negative, a ∉ table)

omit [DecidableEq Cell] in
theorem exists_added_mark {clause : Clause Cell} {current guide : Finset Cell}
    (below : current ⊆ guide) (fails : ¬ clause.accepts current)
    (agrees : clause.accepts guide) :
    ∃ a ∈ clause.positive, a ∉ current ∧ a ∈ guide := by
  rcases agrees with ⟨a, hpos, hguide⟩ | ⟨a, hneg, hguide⟩
  · exact ⟨a, hpos, fun ha => fails (Or.inl ⟨a, hpos, ha⟩), hguide⟩
  · exact (fails (Or.inr ⟨a, hneg, fun ha => hguide (below ha)⟩)).elim

theorem exists_removed_mark {clause : Clause Cell} {current guide : Finset Cell}
    (below : guide ⊆ current) (fails : ¬ clause.accepts current)
    (agrees : clause.accepts guide) :
    ∃ a ∈ clause.negative, a ∈ current ∧ a ∉ guide := by
  rcases agrees with ⟨a, hpos, hguide⟩ | ⟨a, hneg, hguide⟩
  · exact (fails (Or.inl ⟨a, hpos, below hguide⟩)).elim
  · by_cases marked : a ∈ current
    · exact ⟨a, hneg, marked, hguide⟩
    · exact (fails (Or.inr ⟨a, hneg, marked⟩)).elim

/-- Traces of a fixed length in a finite-branching tree. -/
def traces (choices : State → Finset Step) (advance : State → Step → State) :
    ℕ → State → Finset (List Step)
  | 0, _ => {[]}
  | n + 1, state =>
      (choices state).biUnion fun a => (traces choices advance n (advance state a)).image (List.cons a)

theorem traces_card_le (choices : State → Finset Step) (advance : State → Step → State)
    (r : ℕ) (bound : ∀ state, (choices state).card ≤ r) (n : ℕ) (state : State) :
    (traces choices advance n state).card ≤ r ^ n := by
  induction n generalizing state with
  | zero => simp [traces]
  | succ n ih =>
    rw [traces]
    calc
      _ ≤ ∑ a ∈ choices state, ((traces choices advance n (advance state a)).image (List.cons a)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ choices state, r ^ n :=
        Finset.sum_le_sum (fun a _ => Finset.card_image_le.trans (ih (advance state a)))
      _ ≤ r ^ (n + 1) := by
        simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_right (r ^ n) (bound state)

theorem length_of_mem_traces {choices : State → Finset Step} {advance : State → Step → State}
    {n : ℕ} {state : State} {path : List Step} (member : path ∈ traces choices advance n state) :
    path.length = n := by
  induction n generalizing state path with
  | zero => simpa [traces] using congrArg List.length (Finset.mem_singleton.mp member)
  | succ n ih =>
    rw [traces] at member
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp member
    obtain ⟨rest, hrest, rfl⟩ := Finset.mem_image.mp ha
    simp [ih hrest]

/-- A guide that can always progress yields a trace of distinct eligible coordinates. -/
theorem exists_eligible_trace (choices : State → Finset Step) (advance : State → Step → State)
    (used : State → Finset Step) (eligible : Step → Prop) (valid : ℕ → State → Prop)
    (progress : ∀ n state, valid (n + 1) state →
      ∃ a ∈ choices state, eligible a ∧ a ∉ used state ∧
        insert a (used state) ⊆ used (advance state a) ∧ valid n (advance state a))
    (n : ℕ) (state : State) (start : valid n state) :
    ∃ path ∈ traces choices advance n state, path.Nodup ∧
      ∀ a ∈ path, eligible a ∧ a ∉ used state := by
  induction n generalizing state with
  | zero =>
    exact ⟨[], by simp [traces], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, hgood, hfresh, hused, hvalid⟩ := progress n state start
    obtain ⟨rest, hrest, hnodup, hgoodRest⟩ := ih (advance state a) hvalid
    refine ⟨a :: rest, ?_, List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
    · rw [traces]
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨rest, hrest, rfl⟩⟩
    · intro haRest
      exact (hgoodRest a haRest).2 (hused (Finset.mem_insert_self a (used state)))
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | inRest
      · exact ⟨hgood, hfresh⟩
      · exact ⟨(hgoodRest b inRest).1, fun h => (hgoodRest b inRest).2
          (hused (Finset.mem_insert_of_mem h))⟩

noncomputable def markWeight [Fintype Step] (q : ℝ) (table : Step → Bool) : ℝ :=
  ∏ a, if table a then q else 1 - q

noncomputable def markMass [Fintype Step] (q : ℝ) (event : (Step → Bool) → Prop) : ℝ := by
  classical
  exact ∑ table, if event table then markWeight q table else 0

theorem fixed_marks_mass [Fintype Step] (q : ℝ) (U : Finset Step) :
    markMass q (fun table => ∀ a ∈ U, table a = true) = q ^ U.card := by
  classical
  let term (a : Step) (b : Bool) :=
    if a ∈ U ∧ b = false then (0 : ℝ) else if b then q else 1 - q
  unfold markMass
  calc
    _ = ∑ table : Step → Bool, ∏ a, term a (table a) := by
      apply Finset.sum_congr rfl
      intro table _
      by_cases marks : ∀ a ∈ U, table a = true
      · rw [ite_eq_left marks]
        unfold markWeight
        apply Finset.prod_congr rfl
        intro a _
        by_cases ha : a ∈ U
        · simp [term, ha, marks a ha]
        · simp [term, ha]
      · rw [ite_eq_right marks]
        push Not at marks
        obtain ⟨a, ha, hfalse⟩ := marks
        exact (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [term, ha, hfalse])).symm
    _ = ∏ a, ∑ b : Bool, term a b := (Fintype.prod_sum term).symm
    _ = ∏ a, if a ∈ U then q else 1 := by
      apply Finset.prod_congr rfl
      intro a _
      by_cases ha : a ∈ U <;> simp [term, ha]
    _ = q ^ U.card := by simp

/-- The mass of tables containing some distinct-coordinate trace is at most
the number of traces times the independent mark probability of one trace. -/
theorem eligible_trace_mass_le [Fintype Step] (choices : State → Finset Step)
    (advance : State → Step → State) (r : ℕ) (bound : ∀ s, (choices s).card ≤ r)
    (n : ℕ) (state : State) (q : ℝ) (nonneg : 0 ≤ q) (atMostOne : q ≤ 1) :
    markMass q (fun table => ∃ path ∈ traces choices advance n state,
      path.Nodup ∧ ∀ a ∈ path, table a = true) ≤ (r : ℝ)^n * q^n := by
  classical
  let good := (traces choices advance n state).filter List.Nodup
  let event (path : List Step) (table : Step → Bool) := ∀ a ∈ path, table a = true
  have nonnegative (table : Step → Bool) : 0 ≤ markWeight q table := by
    apply Finset.prod_nonneg
    intro a _
    split <;> linarith
  unfold markMass
  calc
    _ ≤ ∑ table : Step → Bool, ∑ path ∈ good, if event path table then markWeight q table else 0 := by
      apply Finset.sum_le_sum
      intro table _
      split_ifs with h
      · obtain ⟨path, member, distinct, marked⟩ := h
        have inGood : path ∈ good := Finset.mem_filter.mpr ⟨member, distinct⟩
        have markedEvent : event path table := marked
        simpa only [ite_eq_left markedEvent] using
          (Finset.single_le_sum (s := good)
            (f := fun p => if event p table then markWeight q table else 0)
            (fun p _ => by split <;> simp_all) inGood)
      · exact Finset.sum_nonneg (fun p _ => by split <;> simp_all)
    _ = ∑ path ∈ good, markMass q (event path) := by
      rw [Finset.sum_comm]
      unfold markMass
      refine Finset.sum_congr rfl fun path _ => Finset.sum_congr rfl fun table _ => ?_
      by_cases h : event path table
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h]
    _ = (good.card : ℝ) * q^n := by
      have weight (path : List Step) (hp : path ∈ good) :
          markMass q (event path) = q^n := by
        obtain ⟨member, distinct⟩ := Finset.mem_filter.mp hp
        have equal : event path = (fun table => ∀ a ∈ path.toFinset, table a = true) := by
          funext table
          simp [event]
        rw [equal, fixed_marks_mass, List.toFinset_card_of_nodup distinct, length_of_mem_traces member]
      simp [Finset.sum_congr rfl weight]
    _ ≤ (r : ℝ)^n * q^n := by
      have h : good.card ≤ r^n :=
        (Finset.card_filter_le _ _).trans (traces_card_le choices advance r bound n state)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (pow_nonneg nonneg _)

end PEqualNP.Research.OrderedRepairTrees

#print axioms PEqualNP.Research.OrderedRepairTrees.exists_added_mark
#print axioms PEqualNP.Research.OrderedRepairTrees.exists_removed_mark
#print axioms PEqualNP.Research.OrderedRepairTrees.traces_card_le
#print axioms PEqualNP.Research.OrderedRepairTrees.length_of_mem_traces
#print axioms PEqualNP.Research.OrderedRepairTrees.exists_eligible_trace
#print axioms PEqualNP.Research.OrderedRepairTrees.fixed_marks_mass
#print axioms PEqualNP.Research.OrderedRepairTrees.eligible_trace_mass_le
