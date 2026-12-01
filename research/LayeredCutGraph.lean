import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic

namespace PEqualNP.ResolutionCover.SliceComparator

abbrev LayeredWord (m : ℕ) := Fin m → Bool

structure LayeredCutGraph (m L : ℕ) where
  start : LayeredWord m → Bool
  finish : LayeredWord m → Bool
  edge : Fin L → LayeredWord m → LayeredWord m → Bool

variable {m L : ℕ}

namespace LayeredCutGraph

variable (G : LayeredCutGraph m L)

structure FullPath (path : Fin (L+1) → LayeredWord m) : Prop where
  starts : G.start (path 0) = true
  finishes : G.finish (path (Fin.last L)) = true
  edges : ∀ i, G.edge i (path i.castSucc) (path i.succ) = true

def HasFullPath : Prop := ∃ path, G.FullPath path

/-- A prefix witness constrains the states through the named layer. -/
def Reaches (i : Fin (L+1)) (x : LayeredWord m) : Prop :=
  ∃ path : Fin (L+1) → LayeredWord m, G.start (path 0) = true ∧ path i = x ∧
    ∀ j : Fin L, j.val < i.val → G.edge j (path j.castSucc) (path j.succ) = true

/-- A suffix starts at its named layer and ends in a finish state. -/
def ReachesFinish (i : Fin (L+1)) (x : LayeredWord m) : Prop :=
  ∃ path : Fin (L+1) → LayeredWord m, path i = x ∧ G.finish (path (Fin.last L)) = true ∧
    ∀ j : Fin L, i.val ≤ j.val → G.edge j (path j.castSucc) (path j.succ) = true

theorem reaches_zero {x : LayeredWord m} (starts : G.start x = true) : G.Reaches 0 x := by
  refine ⟨fun _ => x,starts,rfl,?_⟩
  intro j before
  exact (Nat.not_lt_zero j.val before).elim

theorem reachesFinish_last {x : LayeredWord m} (finishes : G.finish x = true) :
    G.ReachesFinish (Fin.last L) x := by
  refine ⟨fun _ => x,rfl,finishes,?_⟩
  intro j after
  exact (Nat.not_le_of_lt j.isLt after).elim

theorem reaches_step {i : Fin L} {x y : LayeredWord m}
    (reach : G.Reaches i.castSucc x) (edge : G.edge i x y = true) : G.Reaches i.succ y := by
  obtain ⟨path,start,arrives,steps⟩ := reach
  let next (j : Fin (L+1)) := if j = i.succ then y else path j
  have atZero : (0 : Fin (L+1)) ≠ i.succ := by
    intro equal
    have values : 0 = i.val+1 := congrArg Fin.val equal
    omega
  refine ⟨next,by simpa [next,atZero] using start,by simp [next],?_⟩
  intro j before
  by_cases same : j = i
  · subst j
    have distinct : i.castSucc ≠ i.succ := by
      intro equal
      have values : i.val = i.val+1 := congrArg Fin.val equal
      omega
    simpa [next,distinct,arrives] using edge
  · have notEqual : j.val ≠ i.val := fun equal => same (Fin.ext equal)
    have older : j.val < i.val := by
      change j.val < i.val+1 at before
      omega
    have left : j.castSucc ≠ i.succ := by
      intro equal
      have values : j.val = i.val+1 := congrArg Fin.val equal
      omega
    have right : j.succ ≠ i.succ := by
      intro equal
      have values : j.val+1 = i.val+1 := congrArg Fin.val equal
      omega
    simpa [next,left,right] using steps j older

theorem reachesFinish_step {i : Fin L} {x y : LayeredWord m}
    (edge : G.edge i x y = true) (reach : G.ReachesFinish i.succ y) :
    G.ReachesFinish i.castSucc x := by
  obtain ⟨path,arrives,finish,steps⟩ := reach
  let prev (j : Fin (L+1)) := if j = i.castSucc then x else path j
  have atLast : Fin.last L ≠ i.castSucc := by
    intro equal
    have values : L = i.val := congrArg Fin.val equal
    have bound := i.isLt
    omega
  refine ⟨prev,by simp [prev],by simpa [prev,atLast] using finish,?_⟩
  intro j after
  by_cases same : j = i
  · subst j
    have distinct : i.succ ≠ i.castSucc := by
      intro equal
      have values : i.val+1 = i.val := congrArg Fin.val equal
      omega
    simpa [prev,distinct,arrives] using edge
  · have notEqual : j.val ≠ i.val := fun equal => same (Fin.ext equal)
    have later : i.val+1 ≤ j.val := by
      change i.val ≤ j.val at after
      omega
    have left : j.castSucc ≠ i.castSucc := fun equal =>
      notEqual (congrArg (fun k : Fin (L+1) => k.val) equal)
    have right : j.succ ≠ i.castSucc := by
      intro equal
      have values : j.val+1 = i.val := congrArg Fin.val equal
      omega
    simpa [prev,left,right] using steps j later

/-- Prefixes and suffixes at the same state compose to a full path. -/
theorem fullPath_of_reaches_both {i : Fin (L+1)} {x : LayeredWord m}
    (left : G.Reaches i x) (right : G.ReachesFinish i x) : G.HasFullPath := by
  obtain ⟨p,start,startAt,first⟩ := left
  obtain ⟨q,finishAt,finish,last⟩ := right
  let joined (j : Fin (L+1)) := if j.val ≤ i.val then p j else q j
  have later (j : Fin (L+1)) (after : i.val ≤ j.val) : joined j = q j := by
    by_cases before : j.val ≤ i.val
    · have eq : j = i := Fin.ext (Nat.le_antisymm before after)
      subst j
      simp [joined,startAt,finishAt]
    · simp only [joined,ite_eq_right before]
  have lastIn : i.val ≤ (Fin.last L).val := Nat.le_of_lt_succ i.isLt
  refine ⟨joined,⟨by simpa [joined] using start,by rw [later _ lastIn]; exact finish,?_⟩⟩
  intro j
  by_cases earlier : j.val < i.val
  · have keepA : (j.castSucc).val ≤ i.val := Nat.le_of_lt earlier
    have keepB : j.succ.val ≤ i.val := Nat.succ_le_of_lt earlier
    simpa only [joined,ite_eq_left keepA,ite_eq_left keepB] using first j earlier
  · have after := Nat.le_of_not_gt earlier
    rw [later j.castSucc after,later j.succ (Nat.le_trans after (Nat.le_succ j.val))]
    exact last j after

theorem hasFullPath_iff_at_layer (i : Fin (L+1)) : G.HasFullPath ↔
    ∃ x, G.Reaches i x ∧ G.ReachesFinish i x := by
  constructor
  · rintro ⟨path,valid⟩
    exact ⟨path i,⟨path,valid.starts,rfl,fun j _ => valid.edges j⟩,
      ⟨path,rfl,valid.finishes,fun j _ => valid.edges j⟩⟩
  · rintro ⟨x,left,right⟩
    exact G.fullPath_of_reaches_both left right

noncomputable def reachableCut (i : Fin (L+1)) (x : LayeredWord m) : Bool := by
  classical
  exact decide (G.Reaches i x)

end LayeredCutGraph

/-- A Boolean label on each layer separates the designated endpoints and
propagates along every edge. -/
structure LayeredGraphCut (G : LayeredCutGraph m L) (c : Fin (L+1) → LayeredWord m → Bool) : Prop where
  accepts : ∀ x, G.start x = true → c 0 x = true
  rejects : ∀ x, G.finish x = true → c (Fin.last L) x = false
  step : ∀ i ⦃x y⦄, G.edge i x y = true → c i.castSucc x ≤ c i.succ y

namespace LayeredGraphCut

variable {G : LayeredCutGraph m L} {c : Fin (L+1) → LayeredWord m → Bool}

theorem accepts_reaches (cut : LayeredGraphCut G c) {i : Fin (L+1)} {x : LayeredWord m}
    (reach : G.Reaches i x) : c i x = true := by
  obtain ⟨path,start,arrives,steps⟩ := reach
  rw [← arrives]
  have propagate (k : Fin (L+1)) :
      (∀ j : Fin L, j.val < k.val → G.edge j (path j.castSucc) (path j.succ) = true) →
        c k (path k) = true := by
    refine Fin.induction (motive := fun k =>
      (∀ j : Fin L, j.val < k.val → G.edge j (path j.castSucc) (path j.succ) = true) →
        c k (path k) = true) ?_ ?_ k
    · intro _
      exact cut.accepts _ start
    · intro j earlier haveSteps
      have known := earlier (fun k before => haveSteps k (Nat.lt_trans before (Nat.lt_succ_self _)))
      have edge := haveSteps j (Nat.lt_succ_self _)
      exact Bool.le_iff_imp.mp (cut.step j edge) known
  exact propagate i steps

theorem no_fullPath (cut : LayeredGraphCut G c) : ¬ G.HasFullPath := by
  rintro ⟨path,valid⟩
  have yes := cut.accepts_reaches (i:=Fin.last L) ⟨path,valid.starts,rfl,fun j _ => valid.edges j⟩
  rw [cut.rejects _ valid.finishes] at yes
  exact Bool.noConfusion yes

end LayeredGraphCut

theorem LayeredCutGraph.reachableCut_valid (G : LayeredCutGraph m L) (noFull : ¬ G.HasFullPath) :
    LayeredGraphCut G G.reachableCut := by
  classical
  constructor
  · intro x starts
    exact decide_eq_true (G.reaches_zero starts)
  · intro x finishes
    exact decide_eq_false fun reach => noFull (G.fullPath_of_reaches_both reach (G.reachesFinish_last finishes))
  · intro i x y edge
    apply Bool.le_iff_imp.mpr
    intro reached
    exact decide_eq_true (G.reaches_step (of_decide_eq_true reached) edge)

theorem layeredGraphCut_exists_iff (G : LayeredCutGraph m L) :
    (∃ c, LayeredGraphCut G c) ↔ ¬ G.HasFullPath := by
  constructor
  · rintro ⟨c,valid⟩
    exact valid.no_fullPath
  · intro noFull
    exact ⟨G.reachableCut,G.reachableCut_valid noFull⟩

end PEqualNP.ResolutionCover.SliceComparator
