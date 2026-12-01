import LayeredCutGraph
import Mathlib.Data.Finset.Basic

namespace PEqualNP.ResolutionCover.SliceComparator.CutInterfaceAbstraction

variable {m L : ℕ}

def Agree (visible : Finset (Fin m)) (x y : LayeredWord m) : Prop :=
  ∀ j ∈ visible, x j = y j

def Supported (visible : Fin (L+1) → Finset (Fin m))
    (c : Fin (L+1) → LayeredWord m → Bool) : Prop :=
  ∀ i x y, Agree (visible i) x y → c i x = c i y

/-- At an interface, adjacent blocks agree only on the designated coordinates.
Full-width words represent the smaller abstract states. -/
noncomputable def forget (G : LayeredCutGraph m L) (visible : Fin (L+1) → Finset (Fin m)) :
    LayeredCutGraph m L := by
  classical
  exact {
    start := fun x => decide (∃ u, G.start u = true ∧ Agree (visible 0) u x)
    edge := fun i x y => decide (∃ u v, G.edge i u v = true ∧
      Agree (visible i.castSucc) u x ∧ Agree (visible i.succ) v y)
    finish := fun x => decide (∃ u, G.finish u = true ∧ Agree (visible (Fin.last L)) u x)
  }

variable (G : LayeredCutGraph m L) (visible : Fin (L+1) → Finset (Fin m))

@[simp] theorem forget_start (x : LayeredWord m) :
    (forget G visible).start x = true ↔ ∃ u, G.start u = true ∧ Agree (visible 0) u x := by
  simp [forget]

@[simp] theorem forget_finish (x : LayeredWord m) :
    (forget G visible).finish x = true ↔
      ∃ u, G.finish u = true ∧ Agree (visible (Fin.last L)) u x := by
  simp [forget]

@[simp] theorem forget_edge (i : Fin L) (x y : LayeredWord m) :
    (forget G visible).edge i x y = true ↔ ∃ u v, G.edge i u v = true ∧
      Agree (visible i.castSucc) u x ∧ Agree (visible i.succ) v y := by
  simp [forget]

theorem cut_of_supported {c : Fin (L+1) → LayeredWord m → Bool}
    (valid : LayeredGraphCut G c) (support : Supported visible c) :
    LayeredGraphCut (forget G visible) c := by
  constructor
  · intro x start
    obtain ⟨u,validStart,agree⟩ := (forget_start G visible x).mp start
    rw [← support 0 u x agree]
    exact valid.accepts u validStart
  · intro x finish
    obtain ⟨u,validFinish,agree⟩ := (forget_finish G visible x).mp finish
    rw [← support (Fin.last L) u x agree]
    exact valid.rejects u validFinish
  · intro i x y edge
    obtain ⟨u,v,validEdge,left,right⟩ := (forget_edge G visible i x y).mp edge
    rw [← support i.castSucc u x left, ← support i.succ v y right]
    exact valid.step i validEdge

private def mask (S : Finset (Fin m)) (x : LayeredWord m) : LayeredWord m :=
  fun j => if j ∈ S then x j else false

private theorem agree_mask (S : Finset (Fin m)) (x : LayeredWord m) :
    Agree S x (mask S x) := by
  intro j member
  simp [mask,member]

private theorem mask_eq {S : Finset (Fin m)} {x y : LayeredWord m} (agree : Agree S x y) :
    mask S x = mask S y := by
  funext j
  by_cases member : j ∈ S
  · simpa [mask,member] using agree j member
  · simp [mask,member]

/-- The prescribed interface coordinates suffice exactly when the resulting
abstract graph has no start-to-finish path. -/
theorem exists_supported_cut_iff :
    (∃ c, LayeredGraphCut G c ∧ Supported visible c) ↔ ¬ (forget G visible).HasFullPath := by
  constructor
  · rintro ⟨c,valid,support⟩
    exact (cut_of_supported G visible valid support).no_fullPath
  · intro safe
    let c (i : Fin (L+1)) (x : LayeredWord m) :=
      (forget G visible).reachableCut i (mask (visible i) x)
    have valid := (forget G visible).reachableCut_valid safe
    refine ⟨c, ?_, ?_⟩
    · constructor
      · intro x sx
        exact valid.accepts _ ((forget_start G visible _).mpr ⟨x,sx,agree_mask _ _⟩)
      · intro x fx
        exact valid.rejects _ ((forget_finish G visible _).mpr ⟨x,fx,agree_mask _ _⟩)
      · intro i x y edge
        exact valid.step i ((forget_edge G visible i _ _).mpr
          ⟨x,y,edge,agree_mask _ _,agree_mask _ _⟩)
    · intro i x y agree
      dsimp only [c]
      rw [mask_eq agree]

end PEqualNP.ResolutionCover.SliceComparator.CutInterfaceAbstraction
