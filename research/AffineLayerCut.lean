import AffinePathBlocks
import AffineContradiction

namespace PEqualNP.ResolutionCover.SliceComparator.AffineParityCut

open scoped BigOperators

variable {I : Type} [Fintype I] {m L : ℕ}

namespace Blocks

variable (A : Blocks I m L)

def combineCoeff (u : I → F₂) (v : Variables m L) : F₂ :=
  ∑ r, u r * A.coeff r v

def combineRhs (u : I → F₂) : F₂ := ∑ r, u r * A.rhs r

def Combines (u : I → F₂) (x : Variables m L → F₂) : Prop :=
  dot (A.combineCoeff u) x = A.combineRhs u

theorem dot_combine (u : I → F₂) (x : Variables m L → F₂) :
    dot (A.combineCoeff u) x = ∑ r, u r * dot (A.coeff r) x := by
  simp only [dot, combineCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

theorem combines_add {u w : I → F₂} {x : Variables m L → F₂}
    (left : A.Combines u x) (right : A.Combines w x) : A.Combines (u+w) x := by
  unfold Combines at *
  rw [A.dot_combine] at *
  simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib, combineRhs] using congrArg₂ (·+·) left right

def Inconsistent (u : I → F₂) : Prop :=
  (∀ v, A.combineCoeff u v = 0) ∧ A.combineRhs u = 1

def prefixWeight (u : I → F₂) (i : ℕ) (r : I) : F₂ :=
  if (A.event r).val ≤ i then u r else 0

def eventWeight (u : I → F₂) (i : ℕ) (r : I) : F₂ :=
  if (A.event r).val = i then u r else 0

omit [Fintype I] in
theorem prefix_succ (u : I → F₂) (i : ℕ) :
    A.prefixWeight u (i+1) = A.prefixWeight u i + A.eventWeight u (i+1) := by
  funext r
  by_cases earlier : (A.event r).val ≤ i
  · have event : (A.event r).val ≠ i+1 := by omega
    simp [prefixWeight,eventWeight,earlier,earlier.trans (Nat.le_succ i),event]
  · by_cases now : (A.event r).val = i+1
    · simp [prefixWeight,eventWeight,now]
    · have later : ¬ (A.event r).val ≤ i+1 := by omega
      simp [prefixWeight,eventWeight,earlier,now,later]

private theorem combines_checks (u : I → F₂) {e : ℕ} {x : Variables m L → F₂}
    (valid : A.Checks e x) : A.Combines (A.eventWeight u e) x := by
  unfold Combines combineRhs
  rw [A.dot_combine]
  apply Finset.sum_congr rfl
  intro r _
  by_cases now : (A.event r).val = e
  · rw [valid r now]
  · simp [eventWeight,now]

theorem prefix_coeff_vanishes {u : I → F₂} (cert : A.Inconsistent u)
    (i : Fin (L+1)) (v : Variables m L) (aside : v.1 ≠ i) :
    A.combineCoeff (A.prefixWeight u i.val) v = 0 := by
  have different : v.1.val ≠ i.val := fun h => aside (Fin.ext h)
  rcases lt_or_gt_of_ne different with before | after
  · rw [← cert.1 v]
    apply Finset.sum_congr rfl
    intro r _
    by_cases used : (A.event r).val ≤ i.val
    · simp [prefixWeight,used]
    · have zero : A.coeff r v = 0 := by
        by_contra live
        have bound := (A.within r v live).2
        omega
      simp [zero]
  · apply Finset.sum_eq_zero
    intro r _
    by_cases used : (A.event r).val ≤ i.val
    · have zero : A.coeff r v = 0 := by
        by_contra live
        have bound := (A.within r v live).1
        omega
      simp [zero]
    · simp [prefixWeight,used]

def layerCoeff (u : I → F₂) (i : Fin (L+1)) (j : Fin m) : F₂ :=
  A.combineCoeff (A.prefixWeight u i.val) (i,j)

def layerRhs (u : I → F₂) (i : Fin (L+1)) : F₂ :=
  A.combineRhs (A.prefixWeight u i.val)

noncomputable def cut (u : I → F₂) (i : Fin (L+1)) (x : LayeredWord m) : Bool :=
  decide (dot (A.layerCoeff u i) (bit ∘ x) = A.layerRhs u i)

@[simp] theorem cut_true (u : I → F₂) (i : Fin (L+1)) (x : LayeredWord m) :
    A.cut u i x = true ↔ dot (A.layerCoeff u i) (bit ∘ x) = A.layerRhs u i := by
  simp [cut]

theorem prefix_combines_iff {u : I → F₂} (cert : A.Inconsistent u)
    {i : Fin (L+1)} {x : LayeredWord m} {v : Variables m L → F₂}
    (reads : ∀ j, v (i,j) = bit (x j)) :
    A.Combines (A.prefixWeight u i.val) v ↔ A.cut u i x = true := by
  have value : dot (A.combineCoeff (A.prefixWeight u i.val)) v =
      dot (A.layerCoeff u i) (bit ∘ x) := by
    simp only [dot, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun j _ => by rw [reads j]; rfl
    · intro k _ other
      exact Finset.sum_eq_zero fun j _ => by
        rw [A.prefix_coeff_vanishes cert i (k,j) other, zero_mul]
    · simp
  simp only [Combines,value,cut_true,layerRhs]

theorem cut_valid {u : I → F₂} (cert : A.Inconsistent u) :
    LayeredGraphCut A.graph (A.cut u) := by
  constructor
  · intro x accepts
    refine (A.prefix_combines_iff cert (v:=onLayer 0 x) (fun j => by simp [onLayer])).mp ?_
    have same : A.prefixWeight u 0 = A.eventWeight u 0 := by
      funext r
      simp [prefixWeight,eventWeight]
    change A.Combines (A.prefixWeight u 0) (onLayer 0 x)
    rw [same]
    exact A.combines_checks u ((A.accepts_iff x).mp accepts)
  · intro x finishes
    apply Bool.eq_false_iff.mpr
    intro yes
    let z := onLayer (Fin.last L) x
    have before : A.Combines (A.prefixWeight u L) z :=
      (A.prefix_combines_iff cert (i:=Fin.last L) (fun j => by simp [z,onLayer])).mpr yes
    have last := A.combines_checks u ((A.finishes_iff x).mp finishes)
    have all : A.prefixWeight u (L+1) = u := by
      funext r
      have h : (A.event r).val ≤ L+1 := by have := (A.event r).isLt; omega
      simp [prefixWeight,h]
    have impossible : A.Combines u z := by
      rw [← all, A.prefix_succ]
      exact A.combines_add before last
    have zero : dot (A.combineCoeff u) z = 0 := by simp [dot,cert.1]
    unfold Combines at impossible
    rw [zero,cert.2] at impossible
    exact zero_ne_one impossible
  · intro i x y edge
    apply Bool.le_iff_imp.mpr
    intro yes
    let z := onEdge i x y
    have apart : i.castSucc ≠ i.succ := fun eq => by
      have := congrArg Fin.val eq
      simp at this
    have before : A.Combines (A.prefixWeight u i.val) z :=
      (A.prefix_combines_iff cert (i:=i.castSucc) (fun j => by
        simp [z,onEdge,onLayer,apart])).mpr yes
    have next := A.combines_checks u ((A.edge_iff i x y).mp edge)
    refine (A.prefix_combines_iff cert (i:=i.succ) (v:=z) (x:=y) (fun j => by
      simp [z,onEdge,onLayer,Ne.symm apart])).mp ?_
    change A.Combines (A.prefixWeight u (i.val+1)) z
    rw [A.prefix_succ]
    exact A.combines_add before next

theorem inconsistent_iff_safe :
    (∃ u : I → F₂, A.Inconsistent u) ↔ ¬ A.graph.HasFullPath := by
  constructor
  · rintro ⟨u,cert⟩
    exact (A.cut_valid cert).no_fullPath
  · intro safe
    apply (no_solution_iff A.coeff A.rhs).mp
    rintro ⟨x,solution⟩
    exact safe (A.fullPath_of_solution solution)

end Blocks
end PEqualNP.ResolutionCover.SliceComparator.AffineParityCut
