import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.AdaptiveRowLikelihood

variable {Row Col Output : Type*}

abbrev RawAnswer (Row Col : Type*) := Row × Col × Bool

inductive ReadTree (Row Col Output : Type*) where
  | leaf (output : Output)
  | read (row : Row) (col : Col)
      (onFalse onTrue : ReadTree Row Col Output)

def ReadTree.depth : ReadTree Row Col Output → ℕ
  | .leaf _ => 0
  | .read _ _ onFalse onTrue => max onFalse.depth onTrue.depth + 1

def ReadTree.transcript : ReadTree Row Col Output → (Row → Col → Bool) →
    List (RawAnswer Row Col)
  | .leaf _, _ => []
  | .read i j onFalse onTrue, table =>
    let answer := table i j
    (i, j, answer) :: (if answer then onTrue.transcript table else onFalse.transcript table)

theorem ReadTree.transcript_length_le_depth (tree : ReadTree Row Col Output)
    (table : Row → Col → Bool) :
    (tree.transcript table).length ≤ tree.depth := by
  induction tree with
  | leaf output => simp [ReadTree.depth, ReadTree.transcript]
  | read i j onFalse onTrue hFalse hTrue =>
    cases h : table i j
    · simpa [ReadTree.depth, ReadTree.transcript, h] using
        Nat.add_le_add_right (hFalse.trans (le_max_left _ onTrue.depth)) 1
    · simpa [ReadTree.depth, ReadTree.transcript, h] using
        Nat.add_le_add_right (hTrue.trans (le_max_right onFalse.depth _)) 1

def Consistent (table : Row → Col → Bool) (path : List (RawAnswer Row Col)) : Prop :=
  ∀ answer ∈ path, table answer.1 answer.2.1 = answer.2.2

private theorem consistent_cons (table : Row → Col → Bool) (answer : RawAnswer Row Col)
    (tail : List (RawAnswer Row Col)) :
    Consistent table (answer :: tail) ↔
      table answer.1 answer.2.1 = answer.2.2 ∧ Consistent table tail := by
  constructor
  · intro h
    exact ⟨h _ (by simp), fun next hn => h next (List.mem_cons_of_mem _ hn)⟩
  · rintro ⟨hfirst, htail⟩ next hnext
    rcases List.mem_cons.mp hnext with rfl | hn
    · exact hfirst
    · exact htail next hn

/-- Fixing the raw answers on a realized adaptive path gives exactly that transcript. -/
theorem ReadTree.transcript_eq_iff_consistent (tree : ReadTree Row Col Output)
    (table other : Row → Col → Bool) :
    tree.transcript other = tree.transcript table ↔
      Consistent other (tree.transcript table) := by
  induction tree with
  | leaf output => simp [ReadTree.transcript, Consistent]
  | read i j onFalse onTrue hFalse hTrue =>
    cases hx : table i j <;> cases hy : other i j <;>
      simp [ReadTree.transcript, hx, hy, consistent_cons, hFalse, hTrue]

def RowConsistent (row : Row) (cells : Col → Bool) (path : List (RawAnswer Row Col)) : Prop :=
  ∀ answer ∈ path, answer.1 = row → cells answer.2.1 = answer.2.2

theorem consistent_iff_forall_row (table : Row → Col → Bool)
    (path : List (RawAnswer Row Col)) :
    Consistent table path ↔ ∀ row, RowConsistent row (table row) path := by
  constructor
  · intro h row answer ha hi
    subst row
    exact h answer ha
  · intro h answer ha
    exact h answer.1 answer ha rfl

noncomputable def RowReads (row : Row) (path : List (RawAnswer Row Col)) : ℕ :=
  open Classical in (path.filter fun answer => decide (answer.1 = row)).length

theorem sum_row_reads [Fintype Row] (path : List (RawAnswer Row Col)) :
    ∑ row, RowReads row path = path.length := by
  classical
  induction path with
  | nil => simp [RowReads]
  | cons answer tail ih =>
    have step (row : Row) :
        RowReads row (answer :: tail) = RowReads row tail + if row = answer.1 then 1 else 0 := by
      by_cases h : row = answer.1
      · simp [RowReads, ← h]
      · simp [RowReads, h, Ne.symm h]
    rw [Finset.sum_congr rfl fun row _ => step row, Finset.sum_add_distrib, ih]
    simp

noncomputable def RowWeight [Fintype Col] (weight : Row → (Col → Bool) → ℝ)
    (row : Row) (path : List (RawAnswer Row Col)) : ℝ := by
  classical
  exact ∑ cells, if RowConsistent row cells path then weight row cells else 0

noncomputable def TranscriptWeight [Fintype Row] [Fintype Col]
    (weight : Row → (Col → Bool) → ℝ) (tree : ReadTree Row Col Output)
    (table : Row → Col → Bool) : ℝ := by
  classical
  exact ∑ other, if tree.transcript other = tree.transcript table then
      ∏ row, weight row (other row) else 0

/-- The weight of an adaptive transcript under a product law factors over its rows. -/
theorem transcript_weight_eq_prod [Fintype Row] [Fintype Col]
    (weight : Row → (Col → Bool) → ℝ) (tree : ReadTree Row Col Output)
    (table : Row → Col → Bool) :
    TranscriptWeight weight tree table =
      ∏ row, RowWeight weight row (tree.transcript table) := by
  classical
  rw [TranscriptWeight, show (∏ row, RowWeight weight row (tree.transcript table)) =
    ∏ row, ∑ cells, if RowConsistent row cells (tree.transcript table) then
      weight row cells else 0 from rfl, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro other _
  have hpath := (tree.transcript_eq_iff_consistent table other).trans
    (consistent_iff_forall_row other (tree.transcript table))
  by_cases h : ∀ row, RowConsistent row (other row) (tree.transcript table)
  · simp [hpath.mpr h, h]
  · obtain ⟨row, hrow⟩ := not_forall.mp h
    rw [ite_eq_right (fun ht => h (hpath.mp ht))]
    symm
    apply Finset.prod_eq_zero (i := row) (Finset.mem_univ row)
    simp [hrow]

theorem abs_sum_le_one_heavy [Fintype Row] (queries : Row → ℕ) (values : Row → ℝ)
    (budget : ℕ) (small large : ℝ)
    (hbudget : (∑ row, queries row) ≤ budget)
    (hs : 0 ≤ small) (hl : 0 ≤ large)
    (hsmall : ∀ row, queries row ≤ budget / 2 → |values row| ≤ small)
    (hlarge : ∀ row, |values row| ≤ large) :
    |∑ row, values row| ≤ large + Fintype.card Row * small := by
  classical
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  by_cases h : ∃ row, budget / 2 < queries row
  · obtain ⟨i, hi⟩ := h
    have other_small (row : Row) (hne : row ≠ i) : queries row ≤ budget / 2 := by
      have hsub : ({i, row} : Finset Row) ⊆ Finset.univ := Finset.subset_univ _
      have hpair := (Finset.sum_le_sum_of_subset (f := queries) hsub).trans hbudget
      rw [Finset.sum_pair (Ne.symm hne)] at hpair
      omega
    have hpointwise (row : Row) : |values row| ≤ (if row = i then large else 0) + small := by
      by_cases he : row = i
      · simp only [he, ite_true]
        exact (hlarge i).trans (by linarith)
      · simpa [he] using hsmall row (other_small row he)
    simpa [Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) fun row _ => hpointwise row
  · push Not at h
    calc
      ∑ row, |values row| ≤ ∑ _row : Row, small := Finset.sum_le_sum fun row _ => hsmall row (h row)
      _ ≤ large + Fintype.card Row * small := by simp [nsmul_eq_mul, hl]

/-- A global read budget permits one row to pay the large error bound. -/
theorem transcript_log_ratio_le [Fintype Row] [Fintype Col]
    (p q : Row → (Col → Bool) → ℝ) (tree : ReadTree Row Col Output)
    (table : Row → Col → Bool) (budget : ℕ) (small large : ℝ)
    (hdepth : tree.depth ≤ budget) (hs : 0 ≤ small) (hl : 0 ≤ large)
    (hp : ∀ row, 0 < RowWeight p row (tree.transcript table))
    (hq : ∀ row, 0 < RowWeight q row (tree.transcript table))
    (hsmall : ∀ row, RowReads row (tree.transcript table) ≤ budget / 2 →
      |Real.log (RowWeight q row (tree.transcript table) /
        RowWeight p row (tree.transcript table))| ≤ small)
    (hlarge : ∀ row, |Real.log (RowWeight q row (tree.transcript table) /
      RowWeight p row (tree.transcript table))| ≤ large) :
    |Real.log (TranscriptWeight q tree table / TranscriptWeight p tree table)| ≤
      large + Fintype.card Row * small := by
  rw [transcript_weight_eq_prod, transcript_weight_eq_prod, ← Finset.prod_div_distrib,
    Real.log_prod (fun row _ => (div_pos (hq row) (hp row)).ne')]
  apply abs_sum_le_one_heavy (fun row => RowReads row (tree.transcript table)) _ budget
    small large _ hs hl hsmall hlarge
  rw [sum_row_reads]
  exact (tree.transcript_length_le_depth table).trans hdepth

#print axioms ReadTree.transcript_eq_iff_consistent
#print axioms transcript_weight_eq_prod
#print axioms transcript_log_ratio_le

end PEqualNP.Research.AdaptiveRowLikelihood
