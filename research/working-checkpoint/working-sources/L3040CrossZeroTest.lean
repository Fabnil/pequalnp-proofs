import PEqualNP.Defs.LineDegree
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

namespace PEqualNP.Outside.L_meta_3040.L3040Aux
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def cut3040Gate (n : Nat) (C : Circuit) (g : Gate) : Gate :=
  if g.op.eval [] = true ∧ g.inputs.length = 2 ∧
      (g.inputs.all fun i => decide (0 < (C.lineDegrees (n+n) (Finset.Ico n (n+n))).getD i 0)) = true
    then ⟨.or, []⟩ else g

def cut3040 (n : Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (cut3040Gate n C), C.output⟩

private theorem cut3040_getD_le {a b : List Nat}
    (related : List.Forall₂ (· ≤ ·) a b) (i : Nat) : a.getD i 0 ≤ b.getD i 0 := by
  by_cases ha : i < a.length
  · have hb : i < b.length := related.length_eq ▸ ha
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    exact related.get ha hb
  · have hb : b.length ≤ i := related.length_eq ▸ Nat.le_of_not_gt ha
    rw [List.getD_eq_default _ _ (Nat.le_of_not_gt ha), List.getD_eq_default _ _ hb]

private theorem cut3040_gateDegree_le (g : Gate) {a b : List Nat}
    (related : List.Forall₂ (· ≤ ·) a b) : g.lineDegree a ≤ g.lineDegree b := by
  have bounds (inputs : List Nat) :
      ((inputs.map fun i => a.getD i 0).sum ≤ (inputs.map fun i => b.getD i 0).sum) ∧
      ((inputs.map fun i => a.getD i 0).foldr max 0 ≤
        (inputs.map fun i => b.getD i 0).foldr max 0) := by
    induction inputs with
    | nil => simp
    | cons i inputs ih =>
      exact ⟨Nat.add_le_add (cut3040_getD_le related i) ih.1,
        max_le_max (cut3040_getD_le related i) ih.2⟩
  unfold Gate.lineDegree
  split
  · exact (bounds g.inputs).1
  · exact (bounds g.inputs).2

private theorem cut3040_fold_le (n : Nat) (C : Circuit) (gs : List Gate) {a b : List Nat}
    (related : List.Forall₂ (· ≤ ·) a b) :
    List.Forall₂ (· ≤ ·)
      ((gs.map (cut3040Gate n C)).foldl (fun d g => d ++ [g.lineDegree d]) a)
      (gs.foldl (fun d g => d ++ [g.lineDegree d]) b) := by
  induction gs generalizing a b with
  | nil => exact related
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    apply List.rel_append related
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    unfold cut3040Gate
    split
    · have emptyDegree : (⟨.or, []⟩ : Gate).lineDegree a = 0 := by
        unfold Gate.lineDegree
        split <;> rfl
      rw [emptyDegree]
      exact Nat.zero_le _
    · exact cut3040_gateDegree_le g related

private theorem cut3040_lineDegrees_le (n : Nat) (C : Circuit) (i : Nat) :
    ((cut3040 n C).lineDegrees (n+n) (Finset.Ico n (n+n))).getD i 0 ≤
      (C.lineDegrees (n+n) (Finset.Ico n (n+n))).getD i 0 := by
  unfold Circuit.lineDegrees cut3040
  exact cut3040_getD_le (cut3040_fold_le n C C.gates (List.forall₂_refl _)) i

private theorem cut3040_gateAt (n : Nat) (C : Circuit) (j : Nat) :
    gateAt (cut3040 n C) j = cut3040Gate n C (gateAt C j) := by
  exact List.getD_map C.gates ⟨.or, []⟩ (n := j) (cut3040Gate n C)

theorem cut3040_crossZero (n : Nat) (C : Circuit) (_mono : Monotone2 C) :
    Set.ncard {j : Nat | j < (cut3040 n C).gates.length ∧
      (gateAt (cut3040 n C) j).op = .and ∧
      (gateAt (cut3040 n C) j).inputs.length = 2 ∧
      ∀ i ∈ (gateAt (cut3040 n C) j).inputs,
        0 < ((cut3040 n C).lineDegrees (n+n) (Finset.Ico n (n+n))).getD i 0} ≤ 0 := by
  calc
    _ = (∅ : Set Nat).ncard := by
      congr 1
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro j h
      change _ ∧ _ ∧ _ ∧ _ at h
      rw [cut3040_gateAt, cut3040Gate] at h
      split at h
      · exact GateOp.noConfusion h.2.1
      · rename_i notCut
        apply notCut
        refine ⟨?_, h.2.2.1, List.all_eq_true.mpr ?_⟩
        · rw [h.2.1]
          rfl
        · intro i hi
          exact decide_eq_true ((h.2.2.2 i hi).trans_le (cut3040_lineDegrees_le n C i))
    _ ≤ 0 := by simp

#print axioms cut3040_crossZero
end PEqualNP.Outside.L_meta_3040.L3040Aux
