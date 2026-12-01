import HornRefutation
import CutInterfaceAbstraction
import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.HornCut

namespace Rule

variable {V W : Type}

def Uses (R : Rule V) (v : V) : Prop := v ∈ R.body ∨ R.head = some v

def rename (R : Rule V) (f : V → W) : Rule W :=
  ⟨R.body.map f, R.head.map f⟩

theorem holds_rename (R : Rule V) (f : V → W) (x : W → Bool) :
    (R.rename f).Holds x ↔ R.Holds (x ∘ f) := by
  unfold Holds
  constructor
  · intro h body
    have liftBody : ∀ w ∈ (R.rename f).body, x w = true := by
      intro w member
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp member
      exact body v hv
    obtain ⟨w,head,yes⟩ := h liftBody
    cases hv : R.head with
    | none => simp [rename,hv] at head
    | some v =>
      have value : f v = w := Option.some.inj (by simpa [rename,hv] using head)
      exact ⟨v,rfl,by simpa only [Function.comp_apply,value] using yes⟩
  · intro h body
    have read (v : V) (hv : v ∈ R.body) : (x ∘ f) v = true :=
      body (f v) (List.mem_map.mpr ⟨v,hv,rfl⟩)
    obtain ⟨v,head,yes⟩ := h read
    exact ⟨f v, by simp [rename,head], yes⟩

theorem uses_rename (R : Rule V) (f : V → W) {w : W}
    (used : (R.rename f).Uses w) : ∃ v, R.Uses v ∧ f v = w := by
  rcases used with body | head
  · obtain ⟨v,hv,equal⟩ := List.mem_map.mp body
    exact ⟨v,Or.inl hv,equal⟩
  · cases hv : R.head with
    | none => simp [rename,hv] at head
    | some v => exact ⟨v,Or.inr hv,Option.some.inj (by simpa [rename,hv] using head)⟩

theorem holds_congr (R : Rule V) {x y : V → Bool}
    (agrees : ∀ v, R.Uses v → x v = y v) : R.Holds x ↔ R.Holds y := by
  constructor
  · intro h body
    obtain ⟨v,head,yes⟩ := h (fun v hv => (agrees v (Or.inl hv)).trans (body v hv))
    exact ⟨v,head,(agrees v (Or.inr head)).symm.trans yes⟩
  · intro h body
    obtain ⟨v,head,yes⟩ := h (fun v hv => (agrees v (Or.inl hv)).symm.trans (body v hv))
    exact ⟨v,head,(agrees v (Or.inr head)).trans yes⟩

end Rule

abbrev Var (m L : ℕ) := Fin (L+1) × Fin m
abbrev Ports (m L : ℕ) := Var m L × Bool
abbrev Interface (m L : ℕ) := Fin (L+1) → Finset (Fin m)

def AtStage {L : ℕ} (layer : Fin (L+1)) (e : ℕ) : Prop :=
  layer.val ≤ e ∧ e ≤ layer.val+1

theorem stage_zero {L : ℕ} {layer : Fin (L+1)} (h : AtStage layer 0) :
    layer = 0 := by
  apply Fin.ext
  change layer.val = 0 % (L+1)
  rw [Nat.zero_mod]
  exact Nat.eq_zero_of_le_zero h.1

theorem stage_finish {L : ℕ} {layer : Fin (L+1)} (h : AtStage layer (L+1)) :
    layer = Fin.last L := by
  apply Fin.ext
  change layer.val = L
  have cap := layer.isLt
  have atMost := h.2
  omega

theorem stage_edge {L : ℕ} {layer : Fin (L+1)} {i : Fin L}
    (h : AtStage layer (i.val+1)) : layer = i.castSucc ∨ layer = i.succ := by
  obtain ⟨lo,hi⟩ := h
  by_cases equal : layer.val = i.val
  · exact Or.inl (Fin.ext equal)
  · exact Or.inr (Fin.ext (by change layer.val = i.val+1; omega))

/-- A Horn rule is placed in the block that can read all of its variables. -/
structure Blocks (I : Type) (m L : ℕ) where
  rules : I → Rule (Var m L)
  event : I → Fin (L+2)
  within : ∀ r v, (rules r).Uses v → AtStage v.1 (event r).val

variable {I : Type} {m L : ℕ}

def onState (x : LayeredWord m) (v : Var m L) : Bool := x v.2

def onEdge (i : Fin L) (x y : LayeredWord m) (v : Var m L) : Bool :=
  if v.1.val = i.val then x v.2 else y v.2

def splitKey (visible : Interface m L) (e : ℕ) (v : Var m L) : Ports m L :=
  (v, if v.2 ∈ visible v.1 then false else decide (v.1.val < e))

def seenAt (visible : Interface m L) (i : Fin (L+1)) (p : Ports m L) : Prop :=
  p.1.1 = i ∧ p.1.2 ∈ visible i ∧ p.2 = false

def seenBy (visible : Interface m L) (e : ℕ) (p : Ports m L) : Prop :=
  AtStage p.1.1 e ∧ p = splitKey visible e p.1

theorem seenAt_subset {visible : Interface m L} {i : Fin (L+1)} {e : ℕ} {p : Ports m L}
    (touch : AtStage i e) (seen : seenAt visible i p) : seenBy visible e p := by
  rcases p with ⟨v,b⟩
  obtain ⟨same,keep,off⟩ := seen
  change v.1 = i at same
  change b = false at off
  subst i b
  exact ⟨touch, by simp [splitKey,keep]⟩

namespace Blocks

variable (A : Blocks I m L)

def Checks (e : ℕ) (x : Var m L → Bool) : Prop :=
  ∀ r, (A.event r).val = e → (A.rules r).Holds x

noncomputable def graph : LayeredCutGraph m L := by
  classical
  exact ⟨fun x => decide (A.Checks 0 (onState x)),
    fun x => decide (A.Checks (L+1) (onState x)),
    fun i x y => decide (A.Checks (i.val+1) (onEdge i x y))⟩

@[simp] theorem start_iff (x : LayeredWord m) :
    A.graph.start x = true ↔ A.Checks 0 (onState x) := by simp [graph]

@[simp] theorem end_iff (x : LayeredWord m) :
    A.graph.finish x = true ↔ A.Checks (L+1) (onState x) := by simp [graph]

@[simp] theorem edge_iff (i : Fin L) (x y : LayeredWord m) :
    A.graph.edge i x y = true ↔ A.Checks (i.val+1) (onEdge i x y) := by simp [graph]

def splitRules (visible : Interface m L) (r : I) : Rule (Ports m L) :=
  (A.rules r).rename (splitKey visible (A.event r).val)

theorem split_within {visible : Interface m L} {r : I} {p : Ports m L}
    (used : (A.splitRules visible r).Uses p) : seenBy visible (A.event r).val p := by
  obtain ⟨v,hv,rfl⟩ := Rule.uses_rename _ _ used
  exact ⟨A.within r v hv,rfl⟩

theorem checks_split {visible : Interface m L} {x : Var m L → Bool}
    {e : ℕ} (checks : A.Checks e x) {r : I} (inBlock : (A.event r).val = e) :
    (A.splitRules visible r).Holds (x ∘ Prod.fst) :=
  (Rule.holds_rename _ _ _).mpr (checks r inBlock)

theorem forget_fullPath_of_split {visible : Interface m L} {assignment : Ports m L → Bool}
    (valid : ∀ r, (A.splitRules visible r).Holds assignment) :
    (CutInterfaceAbstraction.forget A.graph visible).HasFullPath := by
  let representative (i : Fin (L+1)) (j : Fin m) := assignment ((i,j),false)
  let localWord (e : ℕ) (i : Fin (L+1)) (j : Fin m) := assignment (splitKey visible e (i,j))
  have agree (e : ℕ) (i : Fin (L+1)) :
      CutInterfaceAbstraction.Agree (visible i) (localWord e i) (representative i) := by
    intro j member
    simp [localWord,representative,splitKey,member]
  have checks {e : ℕ} {x : Var m L → Bool}
      (reads : ∀ v, AtStage v.1 e → x v = assignment (splitKey visible e v)) :
      A.Checks e x := by
    intro r event
    have row := (Rule.holds_rename _ _ _).mp (valid r)
    apply (Rule.holds_congr _ ?_).mp row
    intro v used
    have within := A.within r v used
    rw [event] at within
    rw [Function.comp_apply, event]
    exact (reads v within).symm
  refine ⟨representative, ⟨?_,?_,?_⟩⟩
  · apply (CutInterfaceAbstraction.forget_start A.graph visible _).mpr
    refine ⟨localWord 0 0, (A.start_iff _).mpr (checks ?_), agree 0 0⟩
    intro v atStart
    rcases v with ⟨i,j⟩
    obtain rfl := stage_zero atStart
    rfl
  · apply (CutInterfaceAbstraction.forget_finish A.graph visible _).mpr
    refine ⟨localWord (L+1) (Fin.last L), (A.end_iff _).mpr (checks ?_), agree _ _⟩
    intro v atFinish
    rcases v with ⟨i,j⟩
    obtain rfl := stage_finish atFinish
    rfl
  · intro i
    apply (CutInterfaceAbstraction.forget_edge A.graph visible i _ _).mpr
    let e := i.val+1
    refine ⟨localWord e i.castSucc, localWord e i.succ,
      (A.edge_iff i _ _).mpr (checks ?_), agree e i.castSucc, agree e i.succ⟩
    intro v atEdge
    rcases v with ⟨k,j⟩
    rcases stage_edge (i:=i) atEdge with rfl | rfl
    · simp [onEdge,e,localWord]
    · simp [onEdge,e,localWord]

end Blocks
end PEqualNP.ResolutionCover.SliceComparator.HornCut
