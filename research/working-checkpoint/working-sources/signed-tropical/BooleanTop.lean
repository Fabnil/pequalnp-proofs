import PeakTerms
import MonotoneSchedule

namespace PEqualNP.SignedTropical

open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (Sig input bor)
open PEqualNP.Outside.L_meta_61135.Inputs (raw constSignal)
open PEqualNP.MetaComplexity (Monotone2)

variable {v s : ℕ}

private noncomputable def termSignals (C : Circuit v s) (g : Fin s) : List (Sig v) :=
  (C.peakTerm g).toList.map C.atomValue

private theorem conjunction_termSignals (C : Circuit v s) (g : Fin s) :
    conjunction (termSignals C g) = C.topBit g := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [C.topBit_true, ← C.peakTerm_spec g x]
  simp only [conjunction, termSignals, List.all_eq_true, List.mem_map, Finset.mem_toList]
  constructor
  · intro h a ha
    exact h _ ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

private def maximumPrefix (C : Circuit v s) (j : ℕ) : Finset (Fin s) :=
  C.maximumGates.filter (fun g => g.val < j)

private noncomputable def available (C : Circuit v s) (j : ℕ) : Set (Sig v) :=
  initial v ∪ C.topBit '' (↑(maximumPrefix C j) : Set (Fin s))

private theorem initial_available (C : Circuit v s) (j : ℕ) : initial v ⊆ available C j :=
  Set.subset_union_left

private theorem atom_available (C : Circuit v s) (g : Fin s) {j : ℕ} (previous : g.val < j)
    (a : Circuit.Atom v s) (member : a ∈ C.peakTerm g) : C.atomValue a ∈ available C j := by
  cases a with
  | inl i =>
    apply initial_available C j
    exact Or.inl ⟨i, rfl⟩
  | inr i =>
    obtain ⟨hm, order⟩ := C.peakTerm_maximum_before g i member
    exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨hm, order.trans_lt previous⟩, rfl⟩

private theorem schedule_term (C : Circuit v s) {j k : ℕ} {S : Set (Sig v)}
    (H : MonotoneScheduled v k S) (ready : available C j ⊆ S) (g : Fin s)
    (earlier : g.val < j) :
    MonotoneScheduled v (k + (C.peakTerm g).card) (insert (C.topBit g) S) := by
  have members : ∀ f ∈ termSignals C g, f ∈ S := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    exact ready (atom_available C g earlier a (Finset.mem_toList.mp ha))
  have htrue : constSignal true ∈ S := ready (initial_available C j (Or.inr ⟨true, rfl⟩))
  have extend := H.conjunctionGates (termSignals C g) members htrue
  rw [conjunction_termSignals] at extend
  simpa only [termSignals, List.length_map, Finset.length_toList] using extend

private noncomputable def branch (C : Circuit v s) (g i : Fin s) : Sig v := by
  classical
  exact if eval C (fun _ => 1) i = eval C (fun _ => 1) g then C.topBit i else constSignal false

private theorem schedule_branch (C : Circuit v s) {k : ℕ} {S : Set (Sig v)}
    (H : MonotoneScheduled v k S) {g i : Fin s} (order : i.val < g.val)
    (ready : available C g.val ⊆ S) :
    ∃ used ≤ v + C.maxCount, MonotoneScheduled v (k + used) (insert (branch C g i) S) := by
  classical
  by_cases tied : eval C (fun _ => 1) i = eval C (fun _ => 1) g
  · refine ⟨(C.peakTerm i).card, C.peakTerm_card_le i, ?_⟩
    simpa only [branch, ite_eq_left tied] using schedule_term C H ready i order
  · have hfalse : constSignal false ∈ S :=
      ready (initial_available C g.val (Or.inr ⟨false, rfl⟩))
    refine ⟨0, Nat.zero_le _, ?_⟩
    simpa only [branch, ite_eq_right tied, Nat.add_zero, Set.insert_eq_of_mem hfalse] using H

private theorem branch_true (C : Circuit v s) (g i : Fin s) (x : Fin v → Bool) :
    branch C g i x = true ↔ eval C (fun _ => 1) i = eval C (fun _ => 1) g ∧ C.Top x i := by
  classical
  by_cases tied : eval C (fun _ => 1) i = eval C (fun _ => 1) g <;>
    simp [branch, tied, constSignal]

private theorem schedule_maximum (C : Circuit v s) {k : ℕ} {S : Set (Sig v)}
    (H : MonotoneScheduled v k S) (g : Fin s) (hg : g ∈ C.maximumGates)
    (ready : available C g.val ⊆ S) :
    ∃ used ≤ 2*(v + C.maxCount) + 1, MonotoneScheduled v (k + used) (insert (C.topBit g) S) := by
  have isMax := (C.mem_maximumGates g).mp hg
  cases op : C.gates g with
  | input i => simp [Circuit.isMaximum, op] at isMax
  | constant c => simp [Circuit.isMaximum, op] at isMax
  | add l r => simp [Circuit.isMaximum, op] at isMax
  | scale c positive z => simp [Circuit.isMaximum, op] at isMax
  | maximum l r =>
    let left := branch C g (child g l)
    let right := branch C g (child g r)
    obtain ⟨usedL, boundL, stepL⟩ := schedule_branch C H (child_lt g l) ready
    obtain ⟨usedR, boundR, stepR⟩ := schedule_branch C stepL (child_lt g r)
      (fun _ hf => Set.mem_insert_of_mem _ (ready hf))
    have step := stepR.orGate (f := left) (g := right)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
    have computes : bor left right = C.topBit g := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [C.topBit_true, top_iff C x g, op]
      simp [bor, left, right, branch_true]
    refine ⟨usedL + usedR + 1, by omega, ?_⟩
    rw [← computes, ← Nat.add_assoc, ← Nat.add_assoc]
    exact step.restrict (Set.insert_subset_insert fun _ hf =>
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf))

private theorem maximumPrefix_insert (C : Circuit v s) (g : Fin s) (hg : g ∈ C.maximumGates) :
    maximumPrefix C (g.val+1) = insert g (maximumPrefix C g.val) := by
  ext i
  by_cases same : i = g
  · subst i
    simp [maximumPrefix, hg]
  · have unequal : i.val ≠ g.val := fun h => same (Fin.ext h)
    simp only [maximumPrefix, Finset.mem_filter, Finset.mem_insert, same, false_or]
    constructor
    · rintro ⟨member, before⟩
      exact ⟨member, by omega⟩
    · rintro ⟨member, before⟩
      exact ⟨member, by omega⟩

private theorem maximumPrefix_unchanged (C : Circuit v s) (j : ℕ)
    (none : ¬ ∃ g ∈ C.maximumGates, g.val = j) :
    maximumPrefix C (j+1) = maximumPrefix C j := by
  ext i
  simp only [maximumPrefix, Finset.mem_filter]
  constructor
  · rintro ⟨hi, before⟩
    have different : i.val ≠ j := fun same => none ⟨i, hi, same⟩
    exact ⟨hi, by omega⟩
  · rintro ⟨hi, before⟩
    exact ⟨hi, by omega⟩

private theorem available_insert (C : Circuit v s) (g : Fin s) (hg : g ∈ C.maximumGates) :
    available C (g.val+1) = insert (C.topBit g) (available C g.val) := by
  rw [available, available, maximumPrefix_insert C g hg, Finset.coe_insert,
    Set.image_insert_eq, Set.union_insert]

private theorem schedule_prefix (C : Circuit v s) (j : ℕ) :
    ∃ used ≤ (maximumPrefix C j).card * (2*(v + C.maxCount) + 1),
      MonotoneScheduled v used (available C j) := by
  classical
  induction j with
  | zero => exact ⟨0, Nat.zero_le _, by simpa [available, maximumPrefix] using initialSchedule v⟩
  | succ j ih =>
    obtain ⟨used, bound, scheduled⟩ := ih
    by_cases active : ∃ g ∈ C.maximumGates, g.val = j
    · obtain ⟨g, hg, rfl⟩ := active
      obtain ⟨more, moreBound, next⟩ := schedule_maximum C scheduled g hg Set.Subset.rfl
      have absent : g ∉ maximumPrefix C g.val := by simp [maximumPrefix]
      refine ⟨used + more, ?_, available_insert C g hg ▸ next⟩
      rw [maximumPrefix_insert C g hg, Finset.card_insert_of_notMem absent, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add bound moreBound
    · have same := maximumPrefix_unchanged C j active
      refine ⟨used, by simpa only [same] using bound, ?_⟩
      simpa only [available, same] using scheduled

/-- The Boolean size bound depends on the number of maximum gates and inputs. -/
def booleanBudget (v a : ℕ) : ℕ := a*(2*(v+a)+1)+(v+a)

/-- Equality with the all-one value is recognized by a fan-in-two monotone
Boolean circuit. Addition and positive scaling gates do not enter the budget. -/
theorem monotone_top_test (C : Circuit v s) :
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, Admissible v (booleanBudget v C.maxCount) D ∧
      Monotone2 D ∧ ∀ X, D.eval (input X) = true ↔ C.Top X C.output := by
  obtain ⟨used, count, stage⟩ := schedule_prefix C s
  have all : maximumPrefix C s = C.maximumGates := by
    ext i
    simp [maximumPrefix]
  have limit : used ≤ C.maxCount * (2*(v + C.maxCount) + 1) := by
    simpa only [all, Circuit.maxCount] using count
  have final := schedule_term C stage Set.Subset.rfl C.output C.output.isLt
  obtain ⟨D, fit, monotone, correct⟩ := final.realize (Set.mem_insert _ _)
  have within : used + (C.peakTerm C.output).card ≤ booleanBudget v C.maxCount :=
    Nat.add_le_add limit (C.peakTerm_card_le _)
  refine ⟨D, ⟨fit.1, fit.2.1, fit.2.2.1, fit.2.2.2.trans within⟩, monotone, ?_⟩
  intro X
  rw [correct X, C.topBit_true]

end PEqualNP.SignedTropical
