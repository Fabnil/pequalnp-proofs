import HornBlocks
import HornSelectorCircuit

namespace PEqualNP.ResolutionCover.SliceComparator.HornCut

open PEqualNP.ResolutionCover.MinPlus (MonotoneDecides)
open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {I : Type} {m L : ℕ}

namespace Blocks

variable (A : Blocks I m L)

/-- A path after forgetting interface coordinates supplies a model of the
split rules. Each non-shared atom is read from its own block. -/
theorem split_model_of_forget_fullPath (visible : Interface m L)
    (full : (CutInterfaceAbstraction.forget A.graph visible).HasFullPath) :
    ∃ w : Ports m L → Bool, ∀ r, (A.splitRules visible r).Holds w := by
  classical
  obtain ⟨path,run⟩ := full
  have atEveryStage (e : Fin (L+2)) : ∃ z : Var m L → Bool,
      A.Checks e.val z ∧ ∀ v : Var m L, AtStage v.1 e.val → v.2 ∈ visible v.1 →
        z v = path v.1 v.2 := by
    by_cases first : e.val = 0
    · obtain ⟨u,hstart,agree⟩ := (CutInterfaceAbstraction.forget_start _ _ _).mp run.starts
      refine ⟨onState u,first.symm ▸ (A.start_iff u).mp hstart,?_⟩
      rintro ⟨k,j⟩ touches kept
      have hk : k = 0 := stage_zero (first ▸ touches)
      subst k
      exact agree j kept
    · by_cases finish : e.val = L+1
      · obtain ⟨u,hfinish,agree⟩ := (CutInterfaceAbstraction.forget_finish _ _ _).mp run.finishes
        refine ⟨onState u,finish.symm ▸ (A.end_iff u).mp hfinish,?_⟩
        rintro ⟨k,j⟩ touches kept
        have hk : k = Fin.last L := stage_finish (finish ▸ touches)
        subst k
        exact agree j kept
      · let i : Fin L := ⟨e.val-1,by have h := e.isLt; omega⟩
        have stage : e.val = i.val+1 := by dsimp [i]; omega
        obtain ⟨u,v,ok,left,right⟩ := (CutInterfaceAbstraction.forget_edge _ _ i _ _).mp (run.edges i)
        refine ⟨onEdge i u v,stage.symm ▸ (A.edge_iff i u v).mp ok,?_⟩
        rintro ⟨k,j⟩ touches kept
        rcases stage_edge (i:=i) (stage ▸ touches) with rfl | rfl
        · simpa [onEdge] using left j kept
        · simpa [onEdge] using right j kept
  choose z hz using atEveryStage
  let copyEvent (p : Ports m L) : Fin (L+2) :=
    ⟨p.1.1.val + p.2.toNat,by
      have bound := p.1.1.isLt
      cases p.2 <;> simp [Bool.toNat] <;> omega⟩
  let w (p : Ports m L) : Bool :=
    if p.1.2 ∈ visible p.1.1 then path p.1.1 p.1.2 else z (copyEvent p) p.1
  refine ⟨w,fun r => ?_⟩
  rw [splitRules, Rule.holds_rename]
  apply (Rule.holds_congr _ ?_).mpr ((hz (A.event r)).1 r rfl)
  intro v used
  have touches := A.within r v used
  by_cases kept : v.2 ∈ visible v.1
  · simpa [w,Function.comp_def,splitKey,kept] using ((hz (A.event r)).2 v touches kept).symm
  · have whereRead : copyEvent (splitKey visible (A.event r).val v) = A.event r := by
      apply Fin.ext
      by_cases later : v.1.val < (A.event r).val
      · simp [copyEvent,splitKey,kept,later,Bool.toNat]
        exact Nat.le_antisymm (by omega) touches.2
      · simp [copyEvent,splitKey,kept,later,Bool.toNat]
        exact Nat.le_antisymm touches.1 (by omega)
    simp [w,splitKey,kept,show copyEvent (v,decide (v.1.val < (A.event r).val)) =
        A.event r by simpa [splitKey,kept] using whereRead]

abbrev Selector (m L : ℕ) := Fin (Fintype.card (Var m L))

noncomputable def selectorIndex : Var m L ≃ Selector m L := Fintype.equivFin _

noncomputable def selected (x : Selector m L → Bool) : Interface m L :=
  fun i => Finset.univ.filter (fun j => x (selectorIndex (i,j)) = true)

@[simp] theorem mem_selected (x : Selector m L → Bool) (v : Var m L) :
    v.2 ∈ selected x v.1 ↔ x (selectorIndex v) = true := by simp [selected]

noncomputable def selectorWord (visible : Interface m L) : Selector m L → Bool :=
  fun k =>
    let v := (selectorIndex (m:=m) (L:=L)).symm k
    decide (v.2 ∈ visible v.1)

@[simp] theorem selected_selectorWord (visible : Interface m L) :
    selected (selectorWord visible) = visible := by
  ext i j
  simp [selected,selectorWord]

/-- The Hamming weight is the sum of the retained coordinate counts. -/
theorem selector_weight (x : Selector m L → Bool) :
    (Finset.univ.filter (fun k => x k = true)).card =
      ∑ i : Fin (L+1), (selected x i).card := by
  rw [← Finset.card_sigma]
  let encode := (selectorIndex (m:=m) (L:=L)).symm.trans (Equiv.sigmaEquivProd _ _).symm
  apply Finset.card_equiv encode
  intro k
  change k ∈ Finset.univ.filter (fun j => x j = true) ↔
    (⟨(selectorIndex.symm k).1,(selectorIndex.symm k).2⟩ : Σ _i : Fin (L+1), Fin m) ∈
      Finset.univ.sigma (selected x)
  rw [Finset.mem_sigma]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_selected,Equiv.apply_symm_apply]

private noncomputable def joinRule (p : Ports m L) :
    GuardedRule (Selector m L) (Ports m L) where
  guards := [selectorIndex p.1]
  rule := ⟨[p],some (p.1,!p.2)⟩

variable [Fintype I]

/-- Fully split the interfaces, then conditionally join each pair of copies
with two selector-controlled Horn implications. -/
noncomputable def selectorRules : List (GuardedRule (Selector m L) (Ports m L)) :=
  (Finset.univ : Finset I).toList.map (fun r => ⟨[], A.splitRules (fun _ => ∅) r⟩) ++
    (Finset.univ : Finset (Ports m L)).toList.map joinRule

theorem selector_has_model_iff (x : Selector m L → Bool) :
    GuardedClosure.HasModel A.selectorRules x ↔
      ∃ w : Ports m L → Bool, ∀ r, (A.splitRules (selected x) r).Holds w := by
  classical
  constructor
  · rintro ⟨w,model⟩
    have joined (v : Var m L) (keep : x (selectorIndex v) = true) : w (v,false) = w (v,true) := by
      have transfer (bit : Bool) (h : w (v,bit) = true) : w (v,!bit) = true := by
        have used : joinRule (v,bit) ∈ A.selectorRules := by
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨(v,bit), by simp, rfl⟩
        have active : (joinRule (v,bit)).Enabled x := by
          simp [GuardedRule.Enabled,joinRule,keep]
        have pass := model _ used active
        exact (Rule.holds_some_iff rfl _).mp pass (by simpa [joinRule] using h)
      cases hf : w (v,false) <;> cases ht : w (v,true) <;> try rfl
      · simpa [hf] using transfer true ht
      · simpa [ht] using transfer false hf
    refine ⟨w,fun r => ?_⟩
    have row := model ⟨[],A.splitRules (fun _ => ∅) r⟩ (by
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨r, by simp, rfl⟩) (by simp [GuardedRule.Enabled])
    rw [splitRules,Rule.holds_rename] at row ⊢
    apply (Rule.holds_congr (A.rules r) ?_).mp row
    intro v _
    by_cases keep : x (selectorIndex v) = true
    · cases later : decide (v.1.val < (A.event r).val) <;>
        simp [splitKey,later,mem_selected,keep,joined v keep]
    · simp [splitKey,mem_selected,keep]
  · rintro ⟨u,model⟩
    let w (p : Ports m L) := if x (selectorIndex p.1) then u (p.1,false) else u p
    refine ⟨w,?_⟩
    intro row inRules active
    rcases List.mem_append.mp inRules with unguarded | equality
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp unguarded
      change (A.splitRules (fun _ => ∅) r).Holds w
      have good := model r
      rw [splitRules,Rule.holds_rename] at good ⊢
      apply (Rule.holds_congr (A.rules r) ?_).mp good
      intro v _
      by_cases keep : x (selectorIndex v) = true <;>
        simp [w,splitKey,mem_selected,keep]
    · obtain ⟨⟨v,bit⟩,_,rfl⟩ := List.mem_map.mp equality
      have keep : x (selectorIndex v) = true := by simpa [GuardedRule.Enabled,joinRule] using active
      apply (Rule.holds_some_iff rfl _).mpr
      simp [joinRule,w,keep]

/-- The selector word is accepted exactly for feasible support intervals. -/
theorem monotone_decides_supported_cut :
    MonotoneDecides ((Fintype.card (Ports m L)+1)*GuardedClosure.roundBudget A.selectorRules)
      (fun x => ∃ c, LayeredGraphCut A.graph c ∧ CutInterfaceAbstraction.Supported (selected x) c) := by
  obtain ⟨c,legal,mono,sound⟩ := GuardedClosure.monotone_decides_no_model A.selectorRules
  refine ⟨c,legal,mono,fun x => ?_⟩
  rw [sound]
  change (¬ GuardedClosure.HasModel A.selectorRules x) ↔
    ∃ cut, LayeredGraphCut A.graph cut ∧ CutInterfaceAbstraction.Supported (selected x) cut
  rw [CutInterfaceAbstraction.exists_supported_cut_iff, A.selector_has_model_iff]
  constructor
  · intro bad yes
    exact bad (A.split_model_of_forget_fullPath _ yes)
  · intro bad
    rintro ⟨w,model⟩
    exact bad (A.forget_fullPath_of_split model)

/-- Minimum satisfying weight for one monotone circuit is exactly minimum
total support for the Horn cut. The same circuit works at every budget. -/
theorem exists_compiled_total_support :
    ∃ C : Circuit,
      Admissible (Fintype.card (Var m L))
        ((Fintype.card (Ports m L)+1)*GuardedClosure.roundBudget A.selectorRules) C ∧
      Monotone2 C ∧ ∀ k : ℕ,
      (∃ x : Selector m L → Bool, C.eval (input x) = true ∧
        (Finset.univ.filter (fun j => x j = true)).card ≤ k) ↔
      (∃ visible : Interface m L, ∃ c, LayeredGraphCut A.graph c ∧
        CutInterfaceAbstraction.Supported visible c ∧
        (∑ i : Fin (L+1), (visible i).card) ≤ k) := by
  obtain ⟨C,legal,mono,sound⟩ := A.monotone_decides_supported_cut
  refine ⟨C,legal,mono,fun k => ⟨?_,?_⟩⟩
  · rintro ⟨x,accept,weight⟩
    obtain ⟨c,cut,support⟩ := (sound x).mp accept
    exact ⟨selected x,c,cut,support,(selector_weight x) ▸ weight⟩
  · rintro ⟨visible,c,cut,support,budget⟩
    let x := selectorWord visible
    have chosen : selected x = visible := selected_selectorWord visible
    refine ⟨x,(sound x).mpr ⟨c,cut,chosen.symm ▸ support⟩,?_⟩
    rw [selector_weight,chosen]
    exact budget

end Blocks
end PEqualNP.ResolutionCover.SliceComparator.HornCut
