import CutInterfaceAbstraction
import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.AffineParityCut

open scoped BigOperators

abbrev F₂ := ZMod 2
abbrev Variables (m L : ℕ) := Fin (L+1) × Fin m

def bit (a : Bool) : F₂ := if a then 1 else 0

def asBool (a : F₂) : Bool := decide (a = 1)

@[simp] theorem asBool_bit (a : Bool) : asBool (bit a) = a := by
  cases a <;> decide

@[simp] theorem bit_asBool (a : F₂) : bit (asBool a) = a := by
  have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases binary a with rfl | rfl <;> decide

def dot {V : Type} [Fintype V] (a x : V → F₂) : F₂ :=
  ∑ v, a v * x v

/-- Event zero is the start check. Event i+1 is the edge from i to i+1.
Event L+1 is the finish check. Each row reads only its local state bits. -/
structure Blocks (I : Type) (m L : ℕ) where
  event : I → Fin (L+2)
  coeff : I → Variables m L → F₂
  rhs : I → F₂
  within : ∀ r v, coeff r v ≠ 0 →
    v.1.val ≤ (event r).val ∧ (event r).val ≤ v.1.val+1

variable {I : Type} {m L : ℕ}

def onLayer (i : Fin (L+1)) (x : LayeredWord m) (v : Variables m L) : F₂ :=
  if v.1 = i then bit (x v.2) else 0

def onEdge (i : Fin L) (x y : LayeredWord m) : Variables m L → F₂ :=
  onLayer i.castSucc x + onLayer i.succ y

namespace Blocks

variable (A : Blocks I m L)

def Checks (e : ℕ) (x : Variables m L → F₂) : Prop :=
  ∀ r, (A.event r).val = e → dot (A.coeff r) x = A.rhs r

noncomputable def graph : LayeredCutGraph m L := by
  classical
  exact ⟨fun x => decide (A.Checks 0 (onLayer 0 x)),
    fun x => decide (A.Checks (L+1) (onLayer (Fin.last L) x)),
    fun i x y => decide (A.Checks (i.val+1) (onEdge i x y))⟩

@[simp] theorem accepts_iff (x : LayeredWord m) :
    A.graph.start x = true ↔ A.Checks 0 (onLayer 0 x) := by
  simp [graph]

@[simp] theorem finishes_iff (x : LayeredWord m) :
    A.graph.finish x = true ↔ A.Checks (L+1) (onLayer (Fin.last L) x) := by
  simp [graph]

@[simp] theorem edge_iff (i : Fin L) (x y : LayeredWord m) :
    A.graph.edge i x y = true ↔ A.Checks (i.val+1) (onEdge i x y) := by
  simp [graph]

theorem row_eq {r : I} {x y : Variables m L → F₂}
    (agrees : ∀ v, A.coeff r v ≠ 0 → x v = y v) :
    dot (A.coeff r) x = dot (A.coeff r) y := by
  apply Finset.sum_congr rfl
  intro v _
  by_cases nonzero : A.coeff r v ≠ 0
  · rw [agrees v nonzero]
  · simp [not_ne_iff.mp nonzero]

theorem checks_congr {e : ℕ} {x y : Variables m L → F₂}
    (agree : ∀ r v, (A.event r).val = e → A.coeff r v ≠ 0 → x v = y v) :
    A.Checks e x ↔ A.Checks e y := by
  constructor <;> intro h r event
  · rw [← A.row_eq (agree r · event)]
    exact h r event
  · rw [A.row_eq (agree r · event)]
    exact h r event

/-- The word read on a layer is the restriction of a whole valuation. -/
def word (x : Variables m L → F₂) (i : Fin (L+1)) : LayeredWord m :=
  fun j => asBool (x (i,j))

theorem checks_start {x : Variables m L → F₂} :
    A.Checks 0 (onLayer 0 (word x 0)) ↔ A.Checks 0 x := by
  apply A.checks_congr
  intro r v available live
  rcases v with ⟨i,j⟩
  have first : i.val ≤ (A.event r).val := (A.within r (i,j) live).1
  have here : i = (0 : Fin (L+1)) := by
    apply Fin.ext
    change i.val = 0 % (L+1)
    rw [Nat.zero_mod]
    rw [available] at first
    exact Nat.eq_zero_of_le_zero first
  subst i
  simp [onLayer,word]

theorem checks_finish {x : Variables m L → F₂} :
    A.Checks (L+1) (onLayer (Fin.last L) (word x (Fin.last L))) ↔ A.Checks (L+1) x := by
  apply A.checks_congr
  intro r v available live
  rcases v with ⟨i,j⟩
  have last : (A.event r).val ≤ i.val+1 := (A.within r (i,j) live).2
  have cap := i.isLt
  have here : i = Fin.last L := Fin.ext (by simp; omega)
  subst i
  simp [onLayer,word]

theorem checks_edge {x : Variables m L → F₂} (i : Fin L) :
    A.Checks (i.val+1) (onEdge i (word x i.castSucc) (word x i.succ)) ↔
      A.Checks (i.val+1) x := by
  apply A.checks_congr
  intro r v available live
  obtain ⟨left,right⟩ := A.within r v live
  have apart : i.castSucc ≠ i.succ := by
    intro equal
    have := congrArg Fin.val equal
    simp at this
  rcases v with ⟨k,j⟩
  have states : k = i.castSucc ∨ k = i.succ := by
    change k.val ≤ (A.event r).val at left
    change (A.event r).val ≤ k.val+1 at right
    by_cases old : k.val = i.val
    · exact Or.inl (Fin.ext old)
    · exact Or.inr (Fin.ext (by change k.val = i.val+1; omega))
  rcases states with rfl | rfl <;> simp [onEdge,onLayer,word,apart,Ne.symm apart]

theorem fullPath_of_solution {x : Variables m L → F₂}
    (solution : ∀ r, dot (A.coeff r) x = A.rhs r) : A.graph.HasFullPath := by
  refine ⟨word x, ⟨?_, ?_, ?_⟩⟩
  · exact (A.accepts_iff _).mpr ((A.checks_start).mpr (fun r _ => solution r))
  · exact (A.finishes_iff _).mpr ((A.checks_finish).mpr (fun r _ => solution r))
  · intro i
    exact (A.edge_iff i _ _).mpr ((A.checks_edge i).mpr (fun r _ => solution r))

theorem solution_of_fullPath (path : A.graph.HasFullPath) :
    ∃ x : Variables m L → F₂, ∀ r, dot (A.coeff r) x = A.rhs r := by
  obtain ⟨p,hp⟩ := path
  let x : Variables m L → F₂ := fun v => bit (p v.1 v.2)
  have back : word x = p := by
    funext i j
    simp [word,x]
  refine ⟨x, fun r => ?_⟩
  by_cases first : (A.event r).val = 0
  · apply (A.checks_start (x:=x)).mp _ r first
    rw [back]
    exact (A.accepts_iff _).mp hp.starts
  by_cases last : (A.event r).val = L+1
  · apply (A.checks_finish (x:=x)).mp _ r last
    rw [back]
    exact (A.finishes_iff _).mp hp.finishes
  · let i : Fin L := ⟨(A.event r).val-1, by have := (A.event r).isLt; omega⟩
    have event : (A.event r).val = i.val+1 := by dsimp [i]; omega
    apply (A.checks_edge (x:=x) i).mp _ r event
    rw [back]
    exact (A.edge_iff i _ _).mp (hp.edges i)

theorem fullPath_iff :
    A.graph.HasFullPath ↔ ∃ x : Variables m L → F₂, ∀ r, dot (A.coeff r) x = A.rhs r :=
  ⟨A.solution_of_fullPath, fun ⟨_,h⟩ => A.fullPath_of_solution h⟩

end Blocks
end PEqualNP.ResolutionCover.SliceComparator.AffineParityCut
