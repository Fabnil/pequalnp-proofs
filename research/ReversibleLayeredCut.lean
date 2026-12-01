import LayeredCutGraph
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Fin.Basic

namespace PEqualNP.ResolutionCover.SliceComparator.ReversibleLayeredCut

variable {m L : ℕ}

/-- The portion of the initial slice labeled true, transported to each layer. -/
def label (transport : Fin (L + 1) → Equiv.Perm (LayeredWord m))
    (A : LayeredWord m → Bool) (i : Fin (L + 1)) (x : LayeredWord m) : Bool :=
  A ((transport i).symm x)

/-- Each step carries a state from its old encoding to its new encoding. -/
noncomputable def graph (transport : Fin (L + 1) → Equiv.Perm (LayeredWord m))
    (A : LayeredWord m → Bool) : LayeredCutGraph m L where
  start := label transport A 0
  finish := fun y => !(label transport A (Fin.last L) y)
  edge := fun i x y => by
    classical
    exact decide (transport i.succ ((transport i.castSucc).symm x) = y)

theorem graph_edge_iff (transport : Fin (L + 1) → Equiv.Perm (LayeredWord m))
    (A : LayeredWord m → Bool) (i : Fin L) (x y : LayeredWord m) :
    (graph transport A).edge i x y = true ↔
      transport i.succ ((transport i.castSucc).symm x) = y := by
  classical
  exact decide_eq_true_iff

theorem graph_cut (transport : Fin (L + 1) → Equiv.Perm (LayeredWord m))
    (A : LayeredWord m → Bool) : LayeredGraphCut (graph transport A) (label transport A) := by
  constructor
  · intro x starts
    exact starts
  · intro x finishes
    change !label transport A (Fin.last L) x = true at finishes
    simpa using finishes
  · intro i x y edge
    rw [← (graph_edge_iff transport A i x y).mp edge]
    simp [label]

/-- Complementary labels on the ends of each reversible trajectory force the cut everywhere. -/
theorem graph_cut_unique (transport : Fin (L + 1) → Equiv.Perm (LayeredWord m))
    (A : LayeredWord m → Bool) {c : Fin (L + 1) → LayeredWord m → Bool}
    (cut : LayeredGraphCut (graph transport A) c) :
    c = label transport A := by
  funext i x
  let z := (transport i).symm x
  let value (j : Fin (L + 1)) := c j (transport j z)
  have edge (j : Fin L) : (graph transport A).edge j
      (transport j.castSucc z) (transport j.succ z) = true :=
    (graph_edge_iff transport A j _ _).mpr (by simp)
  have increasing : Monotone value :=
    Fin.monotone_iff_le_succ.mpr fun j => cut.step j (edge j)
  suffices value i = A z by simpa [value, z, label] using this
  cases init : A z with
  | false =>
    have finish : (graph transport A).finish (transport (Fin.last L) z) = true := by
      simp [graph, label, init]
    have atEnd : value (Fin.last L) = false := cut.rejects _ finish
    have leEnd := increasing (Fin.le_last i)
    rw [atEnd] at leEnd
    exact le_antisymm leEnd (Bool.false_le _)
  | true =>
    have start : (graph transport A).start (transport 0 z) = true := by
      simp [graph, label, init]
    have atStart : value 0 = true := cut.accepts _ start
    have geStart := increasing (Fin.zero_le i)
    rw [atStart] at geStart
    exact le_antisymm (Bool.le_true _) geStart

theorem graph_safe (transport : Fin (L + 1) → Equiv.Perm (LayeredWord m))
    (A : LayeredWord m → Bool) : ¬ (graph transport A).HasFullPath :=
  (graph_cut transport A).no_fullPath

/-- Composition in execution order. -/
def execute {α : Type*} : List (Equiv.Perm α) → Equiv.Perm α
  | [] => Equiv.refl α
  | p :: rest => p.trans (execute rest)

theorem execute_append {α : Type*} (xs ys : List (Equiv.Perm α)) :
    execute (xs ++ ys) = (execute xs).trans (execute ys) := by
  induction xs with
  | nil => simp [execute]
  | cons p xs ih =>
    simp [execute, ih, Equiv.trans_assoc]

def mirror {α : Type*} (steps : List (Equiv.Perm α)) : List (Equiv.Perm α) :=
  steps ++ steps.reverse.map Equiv.symm

theorem execute_mirror {α : Type*} (steps : List (Equiv.Perm α)) :
    execute (mirror steps) = Equiv.refl α := by
  induction steps with
  | nil => rfl
  | cons p tail ih =>
    have split : mirror (p :: tail) = (p :: mirror tail) ++ [p.symm] := by
      simp [mirror, List.append_assoc]
    rw [split, execute_append]
    ext x
    simp [execute, ih]

def prefixPerm {α : Type*} (steps : List (Equiv.Perm α))
    (i : Fin (steps.length + 1)) : Equiv.Perm α :=
  execute (steps.take i.val)

theorem prefixPerm_next {α : Type*} (steps : List (Equiv.Perm α))
    (i : Fin steps.length) :
    prefixPerm steps i.succ = (prefixPerm steps i.castSucc).trans steps[i.val] := by
  change execute (steps.take (i.val + 1)) =
    (execute (steps.take i.val)).trans steps[i.val]
  rw [List.take_succ_eq_append_getElem i.isLt, execute_append]
  simp [execute]

def midpoint {α : Type*} (steps : List (Equiv.Perm α)) : Fin ((mirror steps).length + 1) :=
  ⟨steps.length, by simp [mirror]; omega⟩

theorem prefixPerm_midpoint {α : Type*} (steps : List (Equiv.Perm α)) :
    prefixPerm (mirror steps) (midpoint steps) = execute steps := by
  simp [prefixPerm, mirror, midpoint]

noncomputable def mirroredGraph (steps : List (Equiv.Perm (LayeredWord m)))
    (A : LayeredWord m → Bool) : LayeredCutGraph m (mirror steps).length :=
  graph (prefixPerm (mirror steps)) A

theorem mirroredGraph_start (steps : List (Equiv.Perm (LayeredWord m)))
    (A : LayeredWord m → Bool) : (mirroredGraph steps A).start = A := by
  funext x
  simp [mirroredGraph, graph, label, prefixPerm, execute]

theorem mirroredGraph_finish (steps : List (Equiv.Perm (LayeredWord m)))
    (A : LayeredWord m → Bool) : (mirroredGraph steps A).finish = fun x => !A x := by
  funext x
  simp [mirroredGraph, graph, label, prefixPerm, execute_mirror]

theorem mirroredGraph_edge_iff (steps : List (Equiv.Perm (LayeredWord m)))
    (A : LayeredWord m → Bool) (i : Fin (mirror steps).length) (x y : LayeredWord m) :
    (mirroredGraph steps A).edge i x y = true ↔ (mirror steps)[i.val] x = y := by
  rw [mirroredGraph, graph_edge_iff, prefixPerm_next]
  simp

theorem mirroredGraph_unique_cut (steps : List (Equiv.Perm (LayeredWord m)))
    (A : LayeredWord m → Bool) :
    ∃! c, LayeredGraphCut (mirroredGraph steps A) c :=
  ⟨label (prefixPerm (mirror steps)) A, graph_cut _ _, fun _ => graph_cut_unique _ _⟩

theorem mirroredGraph_midpoint_forced (steps : List (Equiv.Perm (LayeredWord m)))
    (A : LayeredWord m → Bool) {c : Fin ((mirror steps).length + 1) → LayeredWord m → Bool}
    (cut : LayeredGraphCut (mirroredGraph steps A) c) (x : LayeredWord m) :
    c (midpoint steps) x = A ((execute steps).symm x) := by
  rw [graph_cut_unique _ _ cut, label, prefixPerm_midpoint]

end PEqualNP.ResolutionCover.SliceComparator.ReversibleLayeredCut
