import SwitchPortCollapse

namespace PEqualNP.SwitchSize

open PEqualNP.Outside.L_meta_61145 (Triple Menu Switch SlotIn IsPort IsActive BoardValid
  chosen chosen_subset chosen_exact)
open scoped symmDiff

variable {h s : Nat}

noncomputable def closedMenu (s : Nat) : Menu (s+1) := fun i =>
  @Finset.filter _ (fun j : Fin (s+1) => SlotIn s i j.val ∧ ¬ (i=0 ∧ j.val=1))
    (fun _ => Classical.propDecidable _) Finset.univ

theorem active_closed_iff (s : Nat) (i : Fin 3) (j : Nat) :
    IsActive 0 (closedMenu s) i j ↔ SlotIn s i j ∧ ¬ (i=0 ∧ j=1) := by
  constructor
  · rintro (⟨a,member,rfl⟩ | ⟨lower,upper⟩)
    · exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp member).2
    · exact (Nat.not_lt_of_ge lower (by simpa only [Nat.add_zero] using upper)).elim
  · rintro ⟨inside,kept⟩
    have bound : j < s+1 := by
      unfold SlotIn at inside
      split at inside
      · exact inside
      · exact Nat.lt_succ_of_lt inside
    refine Or.inl ⟨⟨j,bound⟩,?_,rfl⟩
    exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
      ⟨Finset.mem_univ _,inside,kept⟩

noncomputable def closedMode (S : Switch h s) (b : Bool) : Finset Triple :=
  (chosen S b).image closeTriple

theorem closed_mode_sub (S : Switch h s) (b : Bool) :
    closedMode S b ⊆ closedBoard S.board := by
  intro t ht
  obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨u,chosen_subset S b hu,eq⟩

theorem closed_mode_card (h2 : 2 ≤ h) (S : Switch h s) (b : Bool) :
    (closedMode S b).card = s := by
  calc
    _ = (chosen S b).card := Finset.card_image_of_injOn
      (fun _ t _ u eq => closeTriple_injOn h2 S.far (chosen_subset S b t) (chosen_subset S b u) eq)
    _ = s := by
      cases b
      · exact S.card_passive
      · exact S.card_active

theorem closed_mode_disjoint (h2 : 2 ≤ h) (S : Switch h s) :
    Disjoint (closedMode S false) (closedMode S true) := by
  apply Finset.disjoint_left.mpr
  intro t hp ha
  obtain ⟨p,mp,ep⟩ := Finset.mem_image.mp hp
  obtain ⟨a,ma,ea⟩ := Finset.mem_image.mp ha
  have eq := closeTriple_injOn h2 S.far (chosen_subset S false mp) (chosen_subset S true ma)
    (ep.trans ea.symm)
  exact Finset.disjoint_left.mp S.disjoint mp (eq.symm ▸ ma)

theorem closed_mode_symmDiff_card (h2 : 2 ≤ h) (S : Switch h s) :
    (closedMode S false ∆ closedMode S true).card = 2*s := by
  have apart := closed_mode_disjoint h2 S
  rw [Finset.symmDiff_eq_union apart,Finset.card_union_of_disjoint apart,
    closed_mode_card h2 S false,closed_mode_card h2 S true]
  omega

private noncomputable def portion (B : Finset Triple) (p : Triple → Prop) : Finset Triple :=
  @Finset.filter _ p (fun _ => Classical.propDecidable _) B

private theorem mem_portion {B : Finset Triple} {p : Triple → Prop} {t : Triple} :
    t ∈ portion B p ↔ t ∈ B ∧ p t :=
  @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

private theorem closed_mode_fiber_card (h2 : 2 ≤ h) (S : Switch h s) (b : Bool)
    (i : Fin 3) (j : Nat) :
    (portion (closedMode S b) (fun t => t i=j)).card =
      (portion (chosen S b) (fun t => closeLabel i (t i)=j)).card := by
  have preimage : portion (closedMode S b) (fun t => t i=j) =
      (portion (chosen S b) (fun t => closeLabel i (t i)=j)).image closeTriple := by
    apply Finset.ext
    intro t
    rw [mem_portion,Finset.mem_image]
    constructor
    · rintro ⟨member,hit⟩
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp member
      exact ⟨u,mem_portion.mpr ⟨hu,hit⟩,rfl⟩
    · rintro ⟨u,member,rfl⟩
      have hit := mem_portion.mp member
      exact ⟨Finset.mem_image.mpr ⟨u,hit.1,rfl⟩,hit.2⟩
  rw [preimage]
  apply Finset.card_image_of_injOn
  intro t ht u hu eq
  exact closeTriple_injOn h2 S.far
    (chosen_subset S b (mem_portion.mp ht).1)
    (chosen_subset S b (mem_portion.mp hu).1) eq

private theorem closeLabel_zero_iff (j : Nat) : closeLabel 0 j = 0 ↔ j = 0 ∨ j = 1 := by
  by_cases one : j=1 <;> simp [closeLabel,one]

private theorem chosen_port_card (S : Switch h s) (b : Bool) :
    (portion (chosen S b) (fun t => closeLabel 0 (t 0)=0)).card = 1 := by
  let M := chosen S b
  let L := portion M (fun t => t 0=0)
  let R := portion M (fun t => t 0=1)
  have split : portion M (fun t => closeLabel 0 (t 0)=0) = L ∪ R := by
    ext t
    simp only [L,R,mem_portion,Finset.mem_union,closeLabel_zero_iff,and_or_left]
  have apart : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    have left := (mem_portion.mp ht).2
    have right := (mem_portion.mp hu).2
    exact Nat.zero_ne_one (left.symm.trans right)
  change (portion M (fun t => closeLabel 0 (t 0)=0)).card = 1
  rw [split,Finset.card_union_of_disjoint apart]
  cases b
  · have left := (S.port_counts 0).1
    have right := (S.port_counts 1).1
    rw [ite_eq_left (show (0 : Fin 2).val = 0 from rfl)] at left
    rw [ite_eq_right (show (1 : Fin 2).val ≠ 0 by decide)] at right
    change L.card = 1 at left
    change R.card = 0 at right
    omega
  · have left := (S.port_counts 0).2
    have right := (S.port_counts 1).2
    rw [ite_eq_right (show (0 : Fin 2).val ≠ 1 by decide)] at left
    rw [ite_eq_left (show (1 : Fin 2).val = 1 from rfl)] at right
    change L.card = 0 at left
    change R.card = 1 at right
    omega

private theorem closeLabel_not_one (j : Nat) : closeLabel 0 j ≠ 1 := by
  by_cases one : j=1 <;> simp [closeLabel,one]

private theorem closeLabel_eq_other {i : Fin 3} {j : Nat}
    (other0 : ¬ (i=0 ∧ j=0)) (other1 : ¬ (i=0 ∧ j=1)) (a : Nat) :
    closeLabel i a = j ↔ a = j := by
  by_cases collapsed : i=0 ∧ a=1
  · rw [closeLabel,ite_eq_left collapsed]
    exact ⟨fun at0 => (other0 ⟨collapsed.1,at0.symm⟩).elim,
      fun at1 => (other1 ⟨collapsed.1,at1.symm.trans collapsed.2⟩).elim⟩
  · simp [closeLabel,collapsed]

theorem closed_mode_valid (h2 : 2 ≤ h) (hs : 0 < s) (S : Switch h s) (b : Bool) :
    BoardValid 0 (closedMenu s) (closedMode S b) := by
  intro i j
  change (portion (closedMode S b) (fun t => t i=j)).card = _
  rw [closed_mode_fiber_card h2]
  by_cases merged : i=0 ∧ j=0
  · obtain ⟨rfl,rfl⟩ := merged
    have inside : SlotIn s 0 0 := by
      unfold SlotIn
      rw [ite_eq_left (show (0 : Fin 3) = 0 from rfl)]
      exact Nat.lt_succ_of_lt hs
    have act : IsActive 0 (closedMenu s) 0 0 := (active_closed_iff s 0 0).mpr
      ⟨inside,by simp⟩
    rw [ite_eq_left act]
    exact chosen_port_card S b
  by_cases removed : i=0 ∧ j=1
  · obtain ⟨rfl,rfl⟩ := removed
    have inactive : ¬ IsActive 0 (closedMenu s) 0 1 :=
      fun act => ((active_closed_iff s 0 1).mp act).2 ⟨rfl,rfl⟩
    have empty : portion (chosen S b) (fun t => closeLabel 0 (t 0)=1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact closeLabel_not_one (t 0) (mem_portion.mp ht).2
    rw [empty,Finset.card_empty,ite_eq_right inactive]
  have oldFiber :
      portion (chosen S b) (fun t => closeLabel i (t i)=j) =
        portion (chosen S b) (fun t => t i=j) := by
    ext t
    simp only [mem_portion,closeLabel_eq_other merged removed]
  rw [oldFiber]
  by_cases inside : SlotIn s i j
  · have act : IsActive 0 (closedMenu s) i j := (active_closed_iff s i j).mpr ⟨inside,removed⟩
    have nonport : ¬ IsPort i j := by
      rintro ⟨bank,bound⟩
      have either : j=0 ∨ j=1 := by omega
      exact either.elim (fun e => merged ⟨bank,e⟩) (fun e => removed ⟨bank,e⟩)
    rw [ite_eq_left act]
    exact chosen_exact S b i j inside nonport
  · have inactive : ¬ IsActive 0 (closedMenu s) i j :=
      fun act => inside ((active_closed_iff s i j).mp act).1
    have empty : portion (chosen S b) (fun t => t i=j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨mem,atLabel⟩ := mem_portion.mp ht
      exact inside (atLabel ▸ S.in_range t (chosen_subset S b mem) i)
    rw [empty,Finset.card_empty,ite_eq_right inactive]

end PEqualNP.SwitchSize
