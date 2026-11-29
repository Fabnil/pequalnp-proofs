import SparseBase

namespace PEqualNP.ResolutionCover

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61134.Clause (Allowed)

variable {v m : Nat} {len : Fin m → Nat}

def clauseHolds (F : Formula v m len) (Y : Fin v → Bool) (h : Fin m) : Prop :=
  ∃ j : Fin (len h), Y (F h j).1 = (F h j).2

def clauseScope (F : Formula v m len) (h : Fin m) : Finset (Fin v) :=
  Finset.univ.image (fun j => (F h j).1)

private theorem clauseScope_mem (F : Formula v m len) (h : Fin m) (j : Fin (len h)) :
    (F h j).1 ∈ clauseScope F h := Finset.mem_image_of_mem _ (Finset.mem_univ j)

private noncomputable def repair (F : Formula v m len) (Y : Fin v → Bool) : Formula v m len := by
  classical
  exact fun h j => if clauseHolds F Y h then F h j else ((F h j).1, Y (F h j).1)

private theorem repair_var (F : Formula v m len) (Y : Fin v → Bool)
    (h : Fin m) (j : Fin (len h)) : (repair F Y h j).1 = (F h j).1 := by
  unfold repair
  split <;> rfl

private theorem repair_owner (F : Formula v m len) (Y : Fin v → Bool) :
    owner (repair F Y) = owner F := by
  funext s
  rcases s with i | ⟨h, j⟩
  · rfl
  · exact repair_var F Y h j

private theorem fiberNext_congr {f g : Slot v len → Fin v} (same : f = g)
    (hf : ∀ i, f (.inl i) = i) (hg : ∀ i, g (.inl i) = i) (s : Slot v len) :
    fiberNext f Sum.inl hf s = fiberNext g Sum.inl hg s := by
  subst g
  rfl

private theorem repair_cycle (F : Formula v m len) (Y : Fin v → Bool)
    (s : Slot v len) (b : Bool) : cycleTrip (repair F Y) s b = cycleTrip F s b := by
  have same : nextSlot (repair F Y) s = nextSlot F s :=
    fiberNext_congr (repair_owner F Y) (fun _ => rfl) (fun _ => rfl) s
  simp only [cycleTrip, same]

private theorem repair_sat (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) : Satisfies ∅ (repair F Y) (fun _ => false) Y := by
  refine ⟨by simp, ?_⟩
  intro h
  by_cases holds : clauseHolds F Y h
  · have witness := holds
    obtain ⟨j, hj⟩ := witness
    exact ⟨j, by simpa [repair, holds] using hj⟩
  · exact ⟨⟨0, positive h⟩, by simp [repair, holds]⟩

private def rowClause (t : Triple v len) : Option (Fin m) :=
  match t.2.1 with
  | .inr (.inr o) => some o.1
  | _ => none

private def keepRow (F : Formula v m len) (Y : Fin v → Bool) (t : Triple v len) : Prop :=
  ∀ h, rowClause t = some h → clauseHolds F Y h

private noncomputable def fullSelection (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) : Finset (Triple v len) :=
  selected (repair F Y) (repair_sat F positive Y)

/-- A total row selection. A false clause supplies no clause rows. -/
noncomputable def rawSelection (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) : Finset (Triple v len) := by
  classical
  exact (fullSelection F positive Y).filter (keepRow F Y)

private theorem mem_fullSelection {F : Formula v m len} {positive : ∀ h, 0 < len h}
    {Y : Fin v → Bool} {t : Triple v len} :
    t ∈ fullSelection F positive Y ↔
      (∃ s, t = cycleTrip F s (Y (owner F s))) ∨
      (∃ i, t = pinTrip i false (Y i)) ∨
      (∃ h j, t = clauseTrip h j (canonical (repair F Y) (repair_sat F positive Y) h j)
        (Y (F h j).1)) := by
  unfold fullSelection selected
  rw [mem_witness]
  simp only [repair_var, repair_owner, repair_cycle]

theorem rawSelection_subset (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) : rawSelection F positive Y ⊆ Board ∅ F := by
  classical
  intro t ht
  have original := Finset.mem_filter.mp ht
  refine mem_board.mpr ?_
  rcases mem_fullSelection.mp original.1 with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨h, j, rfl⟩
  · exact Or.inl ⟨s, _, rfl⟩
  · exact Or.inr (Or.inl ⟨i, false, Y i, by simp, rfl⟩)
  · let a := canonical (repair F Y) (repair_sat F positive Y) h j
    have sat : clauseHolds F Y h := original.2 h rfl
    have allowed := (canonical_placement (repair F Y) (repair_sat F positive Y)).2 h j
    have here : Allowed (fun _ => literal F h j (Y (F h j).1)) j a.val := by
      simp only [repair_var] at allowed
      have all (l : Fin (len h)) : literal (repair F Y) h l (Y (F h l).1) =
          literal F h l (Y (F h l).1) := by simp [literal, repair, sat]
      simpa only [Allowed, all] using allowed
    exact Or.inr (Or.inr ⟨h, j, a, _, here, rfl⟩)

theorem raw_cycle_mem (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (s : Slot v len) (b : Bool) :
    cycleTrip F s b ∈ rawSelection F positive Y ↔ b = Y (owner F s) := by
  classical
  rw [rawSelection, Finset.mem_filter]
  have before : cycleTrip F s b ∈ fullSelection F positive Y ↔ b = Y (owner F s) := by
    unfold fullSelection
    rw [← repair_cycle F Y s b, selected_cycle_mem, repair_owner]
  rw [before]
  simp [keepRow, rowClause, cycleTrip]

theorem raw_pin_mem (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (i : Fin v) (p b : Bool) :
    pinTrip i p b ∈ rawSelection F positive Y ↔ p = false ∧ b = Y i := by
  classical
  rw [rawSelection, Finset.mem_filter, fullSelection, selected_pin_mem]
  simp [keepRow, rowClause, pinTrip]

theorem raw_clause_mem (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (h : Fin m) (j p : Fin (len h)) (b : Bool)
    (valid : Allowed (fun _ => literal F h j b) j p.val) :
    clauseTrip h j p b ∈ rawSelection F positive Y ↔
    clauseHolds F Y h ∧ b = Y (F h j).1 ∧
      (if 0 < j.val ∧ p.val = j.val then
        ∃ k : Fin (len h), k.val < j.val ∧ Y (F h k).1 = (F h k).2
      else ¬ ∃ k : Fin (len h), k.val < j.val ∧ Y (F h k).1 = (F h k).2) := by
  classical
  rw [rawSelection, Finset.mem_filter]
  have keep : keepRow F Y (clauseTrip h j p b) ↔ clauseHolds F Y h := by
    simp [keepRow, rowClause, clauseTrip]
  rw [keep, and_comm]
  apply and_congr_right
  intro holds
  have valid' : Allowed (fun _ => literal (repair F Y) h j b) j p.val := by
    simpa [literal, repair, holds] using valid
  unfold fullSelection
  rw [selected_clause_mem (repair F Y) (repair_sat F positive Y) h j p b valid']
  simp [literal, repair, holds]

abbrev RawVertex (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Left v len ⊕ Middle v len ⊕ Right v len

def touches (w : RawVertex v len) (t : Triple v len) : Prop :=
  w = .inl t.1 ∨ w = .inr (.inl t.2.1) ∨ w = .inr (.inr t.2.2)

def needed : RawVertex v len → Prop
  | .inl a => Required (fun _ => false) a
  | .inr _ => True

def guards : RawVertex v len → Option (Fin m)
  | .inl (.inr (.inr (.inl o))) => some o.1
  | .inl (.inr (.inr (.inr h))) => some h
  | .inr (.inl (.inr (.inr o))) => some o.1
  | .inr (.inr (.inr o, _)) => some o.1
  | _ => none

def vertexSupport (F : Formula v m len) : RawVertex v len → Finset (Fin v)
  | .inl (.inl s) => {owner F s}
  | .inl (.inr (.inl (i, _))) => {i}
  | .inl (.inr (.inr (.inl o))) => clauseScope F o.1
  | .inl (.inr (.inr (.inr h))) => clauseScope F h
  | .inr (.inl (.inl s)) => {owner F s}
  | .inr (.inl (.inr (.inl i))) => {i}
  | .inr (.inl (.inr (.inr o))) => clauseScope F o.1
  | .inr (.inr (.inl i, _)) => {i}
  | .inr (.inr (.inr o, _)) => clauseScope F o.1

theorem vertexSupport_le (F : Formula v m len) {d : Nat} (hd : 1 ≤ d)
    (size : ∀ h, len h ≤ d) (w : RawVertex v len) : (vertexSupport F w).card ≤ d := by
  have cap (h : Fin m) : (clauseScope F h).card ≤ d :=
    Finset.card_image_le.trans (by simpa using size h)
  rcases w with (s | (⟨i,b⟩ | (o | h))) | ((s | (i | o)) | ⟨i | o,b⟩) <;>
    simp only [vertexSupport, Finset.card_singleton] <;> first | exact hd | exact cap _

private theorem cycle_var_touched (F : Formula v m len) (s : Slot v len) (b : Bool)
    {w : RawVertex v len} (hit : touches w (cycleTrip F s b)) :
    owner F s ∈ vertexSupport F w := by
  rcases hit with rfl | rfl | rfl
  · simp [cycleTrip, vertexSupport]
  · have same : owner F (nextSlot F s) = owner F s :=
      fiberNext_owner (owner F) Sum.inl (fun _ => rfl) s
    cases b <;> simp [cycleTrip, vertexSupport, same]
  · rcases s with i | ⟨h,j⟩
    · simp [cycleTrip, vertexSupport, owner]
    · exact clauseScope_mem F h j

theorem raw_selection_agrees (F : Formula v m len) (positive : ∀ h, 0 < len h)
    {Y Z : Fin v → Bool} {w : RawVertex v len} (agree : Set.EqOn Y Z ↑(vertexSupport F w))
    {t : Triple v len} (row : t ∈ Board ∅ F) (hit : touches w t) :
    t ∈ rawSelection F positive Y ↔ t ∈ rawSelection F positive Z := by
  rcases mem_board.mp row with ⟨s,b,rfl⟩ | ⟨i,p,b,_,rfl⟩ | ⟨h,j,p,b,valid,rfl⟩
  · rw [raw_cycle_mem,raw_cycle_mem,agree (cycle_var_touched F s b hit)]
  · have seen : i ∈ vertexSupport F w := by
      rcases hit with rfl | rfl | rfl <;> simp [pinTrip,pinPort,vertexSupport]
    rw [raw_pin_mem,raw_pin_mem,agree seen]
  · have scope : vertexSupport F w = clauseScope F h := by
      rcases hit with rfl | rfl | rfl <;> rfl
    have fixed (k : Fin (len h)) : Y (F h k).1 = Z (F h k).1 :=
      agree (scope.symm ▸ clauseScope_mem F h k)
    simp only [raw_clause_mem F positive _ h j p b valid, clauseHolds, fixed]

private theorem right_separate {W : Finset (Triple v len)}
    (covers : Covers (fun _ => false) W) :
    Set.InjOn (fun t : Triple v len => t.2.2) (W : Set (Triple v len)) := by
  classical
  have eq : (W.image (fun t => t.2.2)) = Finset.univ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact covers.2.2.2 c
  apply Finset.injOn_of_card_image_eq
  apply le_antisymm Finset.card_image_le
  rw [eq, Finset.card_univ, card_right]
  exact covers.1

private theorem keep_touched (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (w : RawVertex v len)
    (ready : ∀ h, guards w = some h → clauseHolds F Y h)
    {t : Triple v len} (ht : t ∈ fullSelection F positive Y) (hit : touches w t) :
    keepRow F Y t := by
  rcases mem_fullSelection.mp ht with ⟨s,rfl⟩ | ⟨i,rfl⟩ | ⟨h,j,rfl⟩
  · simp [keepRow, rowClause, cycleTrip]
  · simp [keepRow, rowClause, pinTrip]
  · have related : guards w = rowClause (clauseTrip (v := v) h j
        (canonical (repair F Y) (repair_sat F positive Y) h j) (Y (F h j).1)) := by
      rcases hit with rfl | rfl | rfl <;> rfl
    intro g hg
    exact ready g (related.trans hg)

/-- Each fiber is correct as soon as its own source clause holds. -/
theorem raw_fiber_exact (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (w : RawVertex v len)
    (ready : ∀ h, guards w = some h → clauseHolds F Y h) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((rawSelection F positive Y).filter (touches w)).card = if needed w then 1 else 0 := by
  classical
  let W := fullSelection F positive Y
  have full : Covers (fun _ => false) W :=
    (selected_solves (repair F Y) (repair_sat F positive Y)).2.1
  have eq : ((rawSelection F positive Y).filter (touches w)) = W.filter (touches w) := by
    ext t
    simp only [rawSelection, Finset.mem_filter, W]
    exact ⟨fun ⟨⟨mem,_⟩,hit⟩ => ⟨mem,hit⟩,
      fun ⟨mem,hit⟩ => ⟨⟨mem,keep_touched F positive Y w ready mem hit⟩,hit⟩⟩
  rw [eq]
  have cover : needed w ↔ ∃ t ∈ W, touches w t := by
    rcases w with a | (b | c)
    · simpa [touches, needed, eq_comm] using full.2.1 a
    · simp only [touches, needed, Sum.inr.injEq, Sum.inl.injEq, Sum.inl_ne_inr,
        Sum.inr_ne_inl, false_or, or_false, true_iff]
      simpa only [eq_comm] using full.2.2.1 b
    · simp only [touches, needed, Sum.inr.injEq, Sum.inr_ne_inl, false_or, true_iff]
      simpa only [eq_comm] using full.2.2.2 c
  have unique : (W.filter (touches w)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht u hu
    obtain ⟨mt, atT⟩ := Finset.mem_filter.mp ht
    obtain ⟨mu, atU⟩ := Finset.mem_filter.mp hu
    rcases w with a | (b | c)
    · simp [touches] at atT atU
      exact separate_left full mt mu (atT.symm.trans atU)
    · simp [touches] at atT atU
      exact separate_middle full mt mu (atT.symm.trans atU)
    · simp [touches] at atT atU
      exact right_separate full mt mu (atT.symm.trans atU)
  by_cases active : needed w
  · obtain ⟨t,mt,hit⟩ := cover.mp active
    rw [ite_eq_left active]
    exact le_antisymm unique (Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨mt,hit⟩⟩)
  · rw [ite_eq_right active]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have present := Finset.mem_filter.mp ht
    exact active (cover.mpr ⟨t,present.1,present.2⟩)

end PEqualNP.ResolutionCover
