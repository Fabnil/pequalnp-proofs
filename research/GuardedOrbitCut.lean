import IndexedCutReadout
import Mathlib.Logic.Function.Iterate

namespace PEqualNP.ResolutionCover.SliceComparator

variable {m L : ℕ}

/-- The backward labels are coherent because the suffix of an edge can be prepended. -/
noncomputable def backwardCut (G : LayeredCutGraph m L) (i : Fin (L + 1))
    (x : LayeredWord m) : Bool := by
  classical
  exact decide (¬ G.ReachesFinish i x)

theorem backwardCut_valid (G : LayeredCutGraph m L) (safe : ¬ G.HasFullPath) :
    LayeredGraphCut G (backwardCut G) := by
  classical
  constructor
  · intro x starts
    exact decide_eq_true fun suffix => safe (G.fullPath_of_reaches_both (G.reaches_zero starts) suffix)
  · intro x finishes
    exact decide_eq_false fun noSuffix => noSuffix (G.reachesFinish_last finishes)
  · intro i x y edge
    apply Bool.le_iff_imp.mpr
    intro marked
    exact decide_eq_true fun suffix => (of_decide_eq_true marked) (G.reachesFinish_step edge suffix)

theorem LayeredGraphCut.rejects_reachesFinish {G : LayeredCutGraph m L}
    {c : Fin (L + 1) → LayeredWord m → Bool} (cut : LayeredGraphCut G c)
    {i : Fin (L + 1)} {x : LayeredWord m} (suffix : G.ReachesFinish i x) : c i x = false := by
  obtain ⟨path, atProbe, finishes, steps⟩ := suffix
  rw [← atProbe]
  refine Fin.reverseInduction (motive := fun k =>
    (∀ j : Fin L, k.val ≤ j.val → G.edge j (path j.castSucc) (path j.succ) = true) →
      c k (path k) = false) ?_ ?_ i steps
  · intro _
    exact cut.rejects _ finishes
  · intro j later reaches
    have next := later (fun k after => reaches k (Nat.le_trans (Nat.le_succ j.val) after))
    have le := cut.step j (reaches j le_rfl)
    rw [next] at le
    exact le_antisymm le (Bool.false_le _)

namespace GuardedOrbitCut

noncomputable def graph (next : LayeredWord m → LayeredWord m)
    (allowed A B : LayeredWord m → Bool) (L : ℕ) : LayeredCutGraph m L where
  start := A
  finish := B
  edge := fun _ x y => by
    classical
    exact allowed x && decide (next x = y)

theorem edge_iff (next : LayeredWord m → LayeredWord m) (allowed A B : LayeredWord m → Bool)
    (i : Fin L) (x y : LayeredWord m) :
    (graph next allowed A B L).edge i x y = true ↔ allowed x = true ∧ next x = y := by
  classical
  simp [graph]

open Function in
/-- The unique candidate suffix ends in the finish set and passes each guard. -/
def CanFinish (next : LayeredWord m → LayeredWord m) (allowed B : LayeredWord m → Bool)
    (i : Fin (L + 1)) (x : LayeredWord m) : Prop :=
  B ((next^[L - i.val]) x) = true ∧
    ∀ j < L - i.val, allowed ((next^[j]) x) = true

open Function in
theorem suffix_iff_canFinish (next : LayeredWord m → LayeredWord m)
    (allowed A B : LayeredWord m → Bool) (i : Fin (L + 1)) (x : LayeredWord m) :
    (graph next allowed A B L).ReachesFinish i x ↔ CanFinish next allowed B i x := by
  have inHorizon : i.val ≤ L := Nat.le_of_lt_succ i.isLt
  constructor
  · rintro ⟨path, start, finish, edges⟩
    have orbit (j : ℕ) (fits : j ≤ L - i.val) :
        path ⟨i.val + j, by omega⟩ = (next^[j]) x := by
      induction j with
      | zero => exact start
      | succ j ih =>
        let k : Fin L := ⟨i.val + j, by omega⟩
        have follow := (edge_iff next allowed A B k _ _).mp (edges k (Nat.le_add_right _ _))
        rw [iterate_succ_apply', ← ih (by omega)]
        exact follow.2.symm
    constructor
    · have atLast : (⟨i.val + (L - i.val), by omega⟩ : Fin (L + 1)) = Fin.last L :=
        Fin.ext (Nat.add_sub_of_le inHorizon)
      have reached := orbit (L - i.val) le_rfl
      rw [atLast] at reached
      change B (path (Fin.last L)) = true at finish
      rwa [← reached]
    · intro j before
      let k : Fin L := ⟨i.val + j, by omega⟩
      have live := (edge_iff next allowed A B k _ _).mp (edges k (Nat.le_add_right _ _))
      rw [← orbit j (by omega)]
      exact live.1
  · rintro ⟨finish, legal⟩
    let path (t : Fin (L + 1)) := (next^[t.val - i.val]) x
    refine ⟨path, by simp [path], finish, ?_⟩
    intro k after
    apply (edge_iff next allowed A B k _ _).mpr
    constructor
    · exact legal (k.val - i.val) (by have bound := k.isLt; omega)
    · change next ((next^[k.val - i.val]) x) = (next^[k.val + 1 - i.val]) x
      rw [show k.val + 1 - i.val = (k.val - i.val) + 1 by omega, iterate_succ_apply']

open PEqualNP.Outside.L_lib_823 (Cb)

theorem cb_of_guarded_checkpoint {h n g : ℕ}
    (next : LayeredWord m → LayeredWord m) (allowed A B : LayeredWord m → Bool)
    {code : Fin (L + 1) → LayeredWord h} {F : ((Fin h ⊕ Fin m) → Bool) → Bool}
    (cut : IndexedCutCircuit (graph next allowed A B L) code g F)
    (i : Fin (L + 1)) (ports : Fin m → Fin n ⊕ Bool) {predicate : LayeredWord n → Bool}
    (positive : ∀ x, predicate x = true →
      (graph next allowed A B L).Reaches i (pinnedCutState ports x))
    (negative : ∀ x, predicate x = false → CanFinish next allowed B i (pinnedCutState ports x)) :
    Cb (Fin n) (g + 2) predicate := by
  apply cut.cb_of_forced_checkpoint i ports
  intro c coherent x
  cases sign : predicate x
  · exact coherent.rejects_reachesFinish ((suffix_iff_canFinish _ _ _ _ _ _).mpr (negative x sign))
  · exact coherent.accepts_reaches (positive x sign)

end GuardedOrbitCut

end PEqualNP.ResolutionCover.SliceComparator
