import HornBlocks
import HornFirstFailure

namespace PEqualNP.ResolutionCover.SliceComparator.HornCut.Blocks

variable {I : Type} {m L : ℕ}
variable (A : Blocks I m L) (visible : Interface m L)
variable (D : Refutation (A.splitRules visible))

/-- Inspect the visible derived atoms on this layer in derivation order.
The first false atom identifies the side responsible for the failed step. -/
noncomputable def priority (i : Fin (L+1)) (x : LayeredWord m) : Bool :=
  decide (i.val < (A.event (D.producer (D.first (seenAt visible i) (onState x ∘ Prod.fst)))).val)

private theorem priority_true (i : Fin (L+1)) (x : LayeredWord m) :
    A.priority visible D i x = true ↔
      i.val < (A.event (D.producer (D.first (seenAt visible i) (onState x ∘ Prod.fst)))).val := by
  simp [priority]

private theorem priority_false (i : Fin (L+1)) (x : LayeredWord m) :
    A.priority visible D i x = false ↔
      (A.event (D.producer (D.first (seenAt visible i) (onState x ∘ Prod.fst)))).val ≤ i.val := by
  simp [priority]

private theorem hidden_owner {p : Ports m L} {e f : ℕ}
    (hidden : p.1.2 ∉ visible p.1.1)
    (here : seenBy visible e p) (there : seenBy visible f p) : f = e := by
  have side : decide (p.1.1.val < e) = decide (p.1.1.val < f) := by
    simpa [splitKey,hidden] using congrArg Prod.snd (here.2.symm.trans there.2)
  obtain ⟨l₁,l₂⟩ := here.1
  obtain ⟨r₁,r₂⟩ := there.1
  by_cases after : p.1.1.val < e
  · have also : p.1.1.val < f := by simpa [after] using side.symm
    omega
  · have also : ¬ p.1.1.val < f := by simpa [after] using side.symm
    omega

private theorem seen_at_of_visible {p : Ports m L} {e : ℕ} {i : Fin (L+1)}
    (h : seenBy visible e p) (keep : p.1.2 ∈ visible p.1.1) (layer : p.1.1 = i) :
    seenAt visible i p := by
  have side := congrArg Prod.snd h.2
  refine ⟨layer, ?_, ?_⟩
  · rw [← layer]
    exact keep
  · simpa [splitKey,keep] using side

private theorem local_conflict {e : ℕ} {x : Var m L → Bool} (valid : A.Checks e x)
    (event : (A.event (D.producer (D.first (seenBy visible e) (x ∘ Prod.fst)))).val = e) :
    False := by
  let p := D.first (seenBy visible e) (x ∘ Prod.fst)
  apply D.producer_false (seenBy visible e) (x ∘ Prod.fst) _ (A.checks_split valid event)
  intro v body
  have used := A.split_within (visible:=visible) (r:=D.producer p) (Or.inl body)
  simpa only [p,event] using used

private theorem end_zero_owner (x : LayeredWord m) (rejected : A.priority visible D 0 x = false) :
    (A.event (D.producer (D.first (seenBy visible 0) (onState x ∘ Prod.fst)))).val = 0 := by
  let j := D.first (seenBy visible 0) (onState x ∘ Prod.fst)
  have agrees (p : Ports m L) (seen : seenAt visible 0 p) :
      seenBy visible 0 p ∧ (onState x ∘ Prod.fst) p = (onState x ∘ Prod.fst) p :=
    ⟨seenAt_subset (by simp [AtStage]) seen,rfl⟩
  have fromLayer (bad : D.Fails (seenAt visible 0) (onState x ∘ Prod.fst) j) :
      (A.event (D.producer j)).val = 0 := by
    have order := (A.priority_false visible D 0 x).mp rejected
    rw [D.first_eq_of_subset agrees bad] at order
    exact Nat.eq_zero_of_le_zero (by simpa using order)
  have failed := D.first_fails (seenBy visible 0) (onState x ∘ Prod.fst)
  change D.Fails _ _ j at failed
  cases head : (A.splitRules visible (D.producer j)).head with
  | none => exact fromLayer (by simp [Refutation.Fails,head])
  | some p =>
    simp only [Refutation.Fails,head] at failed
    by_cases keep : p.1.2 ∈ visible p.1.1
    · have atLayer := seen_at_of_visible visible failed.1 keep (stage_zero failed.1.1)
      exact fromLayer (by simpa only [Refutation.Fails,head] using And.intro atLayer failed.2)
    · exact hidden_owner visible keep failed.1 (A.split_within (Or.inr head))

private theorem last_owner (x : LayeredWord m) (accepted : A.priority visible D (Fin.last L) x = true) :
    (A.event (D.producer (D.first (seenBy visible (L+1)) (onState x ∘ Prod.fst)))).val = L+1 := by
  let j := D.first (seenBy visible (L+1)) (onState x ∘ Prod.fst)
  have agrees (p : Ports m L) (seen : seenAt visible (Fin.last L) p) :
      seenBy visible (L+1) p ∧ (onState x ∘ Prod.fst) p = (onState x ∘ Prod.fst) p :=
    ⟨seenAt_subset (by simp [AtStage]) seen,rfl⟩
  have fromLayer (bad : D.Fails (seenAt visible (Fin.last L)) (onState x ∘ Prod.fst) j) :
      (A.event (D.producer j)).val = L+1 := by
    have order := (A.priority_true visible D (Fin.last L) x).mp accepted
    rw [D.first_eq_of_subset agrees bad] at order
    have cap := (A.event (D.producer j)).isLt
    change L < (A.event (D.producer j)).val at order
    omega
  have failed := D.first_fails (seenBy visible (L+1)) (onState x ∘ Prod.fst)
  change D.Fails _ _ j at failed
  cases head : (A.splitRules visible (D.producer j)).head with
  | none => exact fromLayer (by simp [Refutation.Fails,head])
  | some p =>
    simp only [Refutation.Fails,head] at failed
    by_cases keep : p.1.2 ∈ visible p.1.1
    · have atLayer := seen_at_of_visible visible failed.1 keep (stage_finish failed.1.1)
      exact fromLayer (by simpa only [Refutation.Fails,head] using And.intro atLayer failed.2)
    · exact hidden_owner visible keep failed.1 (A.split_within (Or.inr head))

private theorem edge_owner (i : Fin L) (x y : LayeredWord m)
    (accepted : A.priority visible D i.castSucc x = true)
    (rejected : A.priority visible D i.succ y = false) :
    (A.event (D.producer
      (D.first (seenBy visible (i.val+1)) (onEdge i x y ∘ Prod.fst)))).val = i.val+1 := by
  let z : Ports m L → Bool := onEdge i x y ∘ Prod.fst
  let seen := seenBy visible (i.val+1)
  let j := D.first seen z
  have oldAgree (p : Ports m L) (h : seenAt visible i.castSucc p) :
      seen p ∧ z p = (onState x ∘ Prod.fst) p :=
    ⟨seenAt_subset (by simp [AtStage]) h, by simp [z,onEdge,onState,h.1]⟩
  have newAgree (p : Ports m L) (h : seenAt visible i.succ p) :
      seen p ∧ z p = (onState y ∘ Prod.fst) p :=
    ⟨seenAt_subset (by simp [AtStage]) h, by simp [z,onEdge,onState,h.1]⟩
  have fromOld (bad : D.Fails (seenAt visible i.castSucc) (onState x ∘ Prod.fst) j) :
      i.val < (A.event (D.producer j)).val := by
    have order := (A.priority_true visible D i.castSucc x).mp accepted
    rw [D.first_eq_of_subset oldAgree bad] at order
    exact order
  have fromNew (bad : D.Fails (seenAt visible i.succ) (onState y ∘ Prod.fst) j) :
      (A.event (D.producer j)).val ≤ i.val+1 := by
    have order := (A.priority_false visible D i.succ y).mp rejected
    rw [D.first_eq_of_subset newAgree bad] at order
    exact order
  have failed := D.first_fails seen z
  change D.Fails seen z j at failed
  cases head : (A.splitRules visible (D.producer j)).head with
  | none =>
    have lo := fromOld (by simp [Refutation.Fails,head])
    have hi := fromNew (by simp [Refutation.Fails,head])
    change (A.event (D.producer j)).val = i.val+1
    omega
  | some p =>
    simp only [Refutation.Fails,head] at failed
    have owner := A.split_within (Or.inr head)
    by_cases keep : p.1.2 ∈ visible p.1.1
    · rcases stage_edge (i:=i) failed.1.1 with old | next
      · have atLayer := seen_at_of_visible visible failed.1 keep old
        have no := (oldAgree p atLayer).2.symm.trans failed.2
        have lo := fromOld (by simpa only [Refutation.Fails,head] using And.intro atLayer no)
        have hi : (A.event (D.producer j)).val ≤ i.val+1 := by simpa [old] using owner.1.2
        change (A.event (D.producer j)).val = i.val+1
        omega
      · have atLayer := seen_at_of_visible visible failed.1 keep next
        have no := (newAgree p atLayer).2.symm.trans failed.2
        have hi := fromNew (by simpa only [Refutation.Fails,head] using And.intro atLayer no)
        have lo : i.val+1 ≤ (A.event (D.producer j)).val := by simpa [next] using owner.1.1
        change (A.event (D.producer j)).val = i.val+1
        omega
    · exact hidden_owner visible keep failed.1 owner

theorem priority_valid : LayeredGraphCut A.graph (A.priority visible D) := by
  constructor
  · intro x good
    apply Bool.eq_true_of_not_eq_false
    intro rejected
    exact A.local_conflict visible D ((A.start_iff x).mp good) (A.end_zero_owner visible D x rejected)
  · intro x good
    apply Bool.eq_false_iff.mpr
    intro accepted
    exact A.local_conflict visible D ((A.end_iff x).mp good) (A.last_owner visible D x accepted)
  · intro i x y good
    apply Bool.le_iff_imp.mpr
    intro accepted
    apply Bool.eq_true_of_not_eq_false
    intro rejected
    exact A.local_conflict visible D ((A.edge_iff i x y).mp good)
      (A.edge_owner visible D i x y accepted rejected)

theorem priority_supported : CutInterfaceAbstraction.Supported visible (A.priority visible D) := by
  intro i x y agree
  have used (p : Ports m L) (h : seenAt visible i p) : (onState y ∘ Prod.fst) p = (onState x ∘ Prod.fst) p :=
    (agree p.1.2 h.2.1).symm
  have same := D.first_eq_of_subset (seen:=seenAt visible i)
    (x:=onState x ∘ Prod.fst) (other:=seenAt visible i) (y:=onState y ∘ Prod.fst)
    (fun p h => ⟨h,used p h⟩)
    (D.fails_of_agree (fun p h => ⟨h,(used p h).symm⟩) (D.first_fails _ _))
  simp only [priority,same]

/-- A prescribed support footprint can be realized by one ordered Horn
refutation. Its labels inspect only derived atoms in the footprint. -/
theorem exists_priority_cut_of_supported {c : Fin (L+1) → LayeredWord m → Bool}
    (valid : LayeredGraphCut A.graph c)
    (support : CutInterfaceAbstraction.Supported visible c) :
    ∃ D : Refutation (A.splitRules visible), LayeredGraphCut A.graph (A.priority visible D) ∧
      CutInterfaceAbstraction.Supported visible (A.priority visible D) := by
  have safe := (CutInterfaceAbstraction.cut_of_supported A.graph visible valid support).no_fullPath
  have noModel : ¬ ∃ x, ∀ r, (A.splitRules visible r).Holds x := by
    rintro ⟨x,yes⟩
    exact safe (A.forget_fullPath_of_split yes)
  obtain ⟨certificate⟩ := exists_refutation_of_no_model _ noModel
  exact ⟨certificate,A.priority_valid visible certificate,A.priority_supported visible certificate⟩

end PEqualNP.ResolutionCover.SliceComparator.HornCut.Blocks
