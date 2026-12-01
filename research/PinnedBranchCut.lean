import LayeredCutGraph
import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.PinnedBranchCut

variable {P : Type} {m L : ℕ}

/-- A branch assignment agrees with the actual values on its current pins. -/
def Matches (layer : P → Fin (L+1)) (port : P → Fin m)
    (a : P → Bool) (i : Fin (L+1)) (x : LayeredWord m) : Prop :=
  ∀ p, layer p = i → a p = x (port p)

private def patch (layer : P → Fin (L+1)) (port : P → Fin m)
    (past : P → Bool) (i : Fin (L+1)) (x : LayeredWord m) (p : P) : Bool :=
  if layer p = i then x (port p) else past p

private theorem patch_matches (layer : P → Fin (L+1)) (port : P → Fin m)
    (past : P → Bool) (i : Fin (L+1)) (x : LayeredWord m) :
    Matches layer port (patch layer port past i x) i x := by
  intro p on
  simp only [patch, ite_eq_left on]

/-- Choose values for the past pins. All future branches must accept, with
the current pins evaluated on the actual state. -/
def Accepts (layer : P → Fin (L+1)) (port : P → Fin m)
    (labels : (P → Bool) → Fin (L+1) → LayeredWord m → Bool)
    (i : Fin (L+1)) (x : LayeredWord m) : Prop :=
  ∃ past : P → Bool, ∀ branch : P → Bool,
    (∀ p, layer p < i → branch p = past p) →
    Matches layer port branch i x → labels branch i x = true

noncomputable def label (layer : P → Fin (L+1)) (port : P → Fin m)
    (labels : (P → Bool) → Fin (L+1) → LayeredWord m → Bool)
    (i : Fin (L+1)) (x : LayeredWord m) : Bool :=
  @decide (Accepts layer port labels i x) (Classical.propDecidable _)

theorem label_true_iff (layer : P → Fin (L+1)) (port : P → Fin m)
    (labels : (P → Bool) → Fin (L+1) → LayeredWord m → Bool)
    (i : Fin (L+1)) (x : LayeredWord m) :
    label layer port labels i x = true ↔ Accepts layer port labels i x := by
  simp [label]

/-- Coherent cuts for all frozen-pin branches glue to a coherent cut for
the original graph, when checks in a matching branch cover the real checks. -/
theorem coherent_of_frozen_branches (G : LayeredCutGraph m L)
    (layer : P → Fin (L+1)) (port : P → Fin m)
    (graphs : (P → Bool) → LayeredCutGraph m L)
    (labels : (P → Bool) → Fin (L+1) → LayeredWord m → Bool)
    (valid : ∀ branch, LayeredGraphCut (graphs branch) (labels branch))
    (covers_start : ∀ a x, Matches layer port a 0 x →
      G.start x = true → (graphs a).start x = true)
    (covers_finish : ∀ a x, Matches layer port a (Fin.last L) x →
      G.finish x = true → (graphs a).finish x = true)
    (covers_edge : ∀ a (i : Fin L) x y, Matches layer port a i.castSucc x →
      Matches layer port a i.succ y →
      G.edge i x y = true → (graphs a).edge i x y = true) :
    LayeredGraphCut G (label layer port labels) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x starts
    apply (label_true_iff layer port labels 0 x).2
    refine ⟨fun _ => false, ?_⟩
    intro branch _ current
    exact (valid branch).accepts x (covers_start branch x current starts)
  · intro x finishes
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨past, all⟩ := (label_true_iff layer port labels (Fin.last L) x).1 yes
    let branch := patch layer port past (Fin.last L) x
    have before : ∀ p, layer p < Fin.last L → branch p = past p := by
      intro p prior
      simp only [branch, patch, ite_eq_right (ne_of_lt prior)]
    have current := patch_matches layer port past (Fin.last L) x
    have accepted := all branch before current
    have rejected := (valid branch).rejects x (covers_finish branch x current finishes)
    exact Bool.false_ne_true (rejected.symm.trans accepted)
  · intro i x y edge
    apply Bool.le_iff_imp.mpr
    intro accepted
    obtain ⟨past, all⟩ := (label_true_iff layer port labels i.castSucc x).1 accepted
    apply (label_true_iff layer port labels i.succ y).2
    refine ⟨patch layer port past i.castSucc x, ?_⟩
    intro branch agrees current
    have older : ∀ p, layer p < i.castSucc → branch p = past p := by
      intro p prior
      have earlier : layer p < i.succ := by
        change (layer p).val < i.val at prior
        change (layer p).val < i.val+1
        omega
      simpa only [patch, ite_eq_right (ne_of_lt prior)] using agrees p earlier
    have prev : Matches layer port branch i.castSucc x := by
      intro p at_i
      have earlier : layer p < i.succ := by rw [at_i]; exact Fin.castSucc_lt_succ
      simpa only [patch, ite_eq_left at_i] using agrees p earlier
    exact Bool.le_iff_imp.mp ((valid branch).step i
      (covers_edge branch i x y prev current edge)) (all branch older prev)

end PEqualNP.ResolutionCover.SliceComparator.PinnedBranchCut
