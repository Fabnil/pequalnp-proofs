import SwitchClosedGirth
import SwitchClosedModes
import SubboardCovers

namespace PEqualNP.ResolutionCover.BalancedDag

open PEqualNP.Outside.L_meta_61145
  (Switch switch_exists NoShort IsPort SlotIn PrivateExact IsActive chosen chosen_subset)
open PEqualNP.SwitchSize
  (closeLabel closeTriple closedBoard closeTriple_injOn noShort_closed
    closedMode closed_mode_sub closed_mode_valid closedMenu active_closed_iff)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple incident perfectCNF perfect_iff_unique matchingCopies copyRows
  card_matchingCopies noShort_matchingCopies satisfies_matchingCopies_iff)

variable {h s : ℕ}

private noncomputable def closeRows (h2 : 2 ≤ h) (K : Switch h s) :
    ↥K.board ≃ ↥(closedBoard K.board) :=
  Equiv.ofBijective (fun t => ⟨closeTriple t.val, Finset.mem_image.mpr ⟨t.val,t.property,rfl⟩⟩) (by
    constructor
    · intro t u eq
      apply Subtype.ext
      exact closeTriple_injOn h2 K.far t.property u.property
        (congrArg (fun v : ↥(closedBoard K.board) => v.val) eq)
    · intro t
      obtain ⟨u,mem,eq⟩ := Finset.mem_image.mp t.property
      exact ⟨⟨u,mem⟩,Subtype.ext eq⟩)

private theorem closeLabel_private (i : Fin 3) (j v : ℕ) (outside : ¬ IsPort i j) :
    closeLabel i v = j ↔ v = j := by
  by_cases collapse : i=0 ∧ v=1
  · have zero : 0 ≠ j := fun eq => outside ⟨collapse.1,by omega⟩
    have one : 1 ≠ j := fun eq => outside ⟨collapse.1,by omega⟩
    simp [closeLabel,collapse,zero,one]
  · simp [closeLabel,collapse]

private noncomputable def classFiber (B : Finset Triple) (i : Fin 3) (j : ℕ) : Finset Triple :=
  @Finset.filter _ (fun t : Triple => t i=j) (fun _ => Classical.propDecidable _) B

private theorem mem_classFiber {B : Finset Triple} {i : Fin 3} {j : ℕ} {t : Triple} :
    t ∈ classFiber B i j ↔ t ∈ B ∧ t i=j :=
  @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

private theorem private_incident (K : Switch h s) (i : Fin 3) (j : ℕ)
    (inside : SlotIn s i j) (outside : ¬ IsPort i j) : incident K.board (i,j) := by
  classical
  let F := classFiber K.board i j
  have card : F.card = 2 := by
    have count := K.degrees i j inside
    rwa [ite_eq_right outside] at count
  obtain ⟨t,mem⟩ := Finset.card_pos.mp (show 0 < F.card by rw [card]; decide)
  exact ⟨t,(mem_classFiber.mp mem).1,(mem_classFiber.mp mem).2⟩

private theorem incident_closed_active (K : Switch h s) (i : Fin 3) (j : ℕ)
    (present : incident (closedBoard K.board) (i,j)) : IsActive 0 (closedMenu s) i j := by
  obtain ⟨t,mem,hit⟩ := present
  obtain ⟨u,old,rfl⟩ := Finset.mem_image.mp mem
  apply (active_closed_iff s i j).mpr
  change closeLabel i (u i) = j at hit
  by_cases collapse : i=0 ∧ u i=1
  · rw [closeLabel,ite_eq_left collapse] at hit
    subst j
    refine ⟨?_,by simp⟩
    unfold SlotIn
    rw [ite_eq_left collapse.1]
    omega
  · rw [closeLabel,ite_eq_right collapse] at hit
    subst j
    exact ⟨K.in_range u old i,collapse⟩

private noncomputable def selected {B : Finset Triple} (flags : ↥B → Bool) : Finset Triple :=
  (Finset.univ.filter (fun t : ↥B => flags t = true)).image Subtype.val

private theorem selected_subset {B : Finset Triple} (flags : ↥B → Bool) : selected flags ⊆ B := by
  intro t member
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp member
  exact r.property

private theorem mem_selected {B : Finset Triple} (flags : ↥B → Bool) (t : ↥B) :
    t.val ∈ selected flags ↔ flags t = true := by
  constructor
  · intro member
    obtain ⟨u,hit,eq⟩ := Finset.mem_image.mp member
    exact (Subtype.ext eq : u=t) ▸ (Finset.mem_filter.mp hit).2
  · intro chosen
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,chosen⟩,rfl⟩

private theorem private_exact_of_closed_cover (h2 : 2 ≤ h) (K : Switch h s)
    (flags : ↥(closedBoard K.board) → Bool) (valid : Satisfies flags (perfectCNF (closedBoard K.board))) :
    PrivateExact s (selected (flags ∘ closeRows h2 K)) := by
  classical
  intro i j inside outside
  obtain ⟨t,old,hit⟩ := private_incident K i j inside outside
  let e := closeRows h2 K
  let tClosed := e ⟨t,old⟩
  have present : incident (closedBoard K.board) (i,j) :=
    ⟨tClosed.val,tClosed.property,(closeLabel_private i j (t i) outside).mpr hit⟩
  obtain ⟨u,⟨label,chosen⟩,only⟩ := (perfect_iff_unique _ _).mp valid i j present
  let r := e.symm u
  have mapped : e r = u := e.apply_symm_apply u
  have selected_r : r.val ∈ selected (flags ∘ e) :=
    (mem_selected (flags ∘ e) r).mpr ((congrArg flags mapped).trans chosen)
  have closedHit : closeLabel i (r.val i) = j :=
    (congrArg (fun q : ↥(closedBoard K.board) => q.val i) mapped).trans label
  have originalHit := (closeLabel_private i j (r.val i) outside).mp closedHit
  change (classFiber (selected (flags ∘ e)) i j).card = 1
  apply Finset.card_eq_one_iff_existsUnique.mpr
  refine ⟨r.val,mem_classFiber.mpr ⟨selected_r,originalHit⟩,?_⟩
  intro v member
  obtain ⟨isSelected,coord⟩ := mem_classFiber.mp member
  let vOld : ↥K.board := ⟨v,selected_subset (flags ∘ e) isSelected⟩
  have sameLabel : (e vOld).val i = j := (closeLabel_private i j (v i) outside).mpr coord
  have vTrue : flags (e vOld) = true := (mem_selected (flags ∘ e) vOld).mp isSelected
  have equal : e vOld = u := only _ ⟨sameLabel,vTrue⟩
  exact congrArg (fun q : ↥K.board => q.val) (e.injective (equal.trans mapped.symm))

private theorem chosen_unique (K : Switch h s) {t : Triple} {a b : Bool}
    (first : t ∈ chosen K a) (second : t ∈ chosen K b) : a=b := by
  cases a <;> cases b
  · rfl
  · exact (Finset.disjoint_left.mp K.disjoint first second).elim
  · exact (Finset.disjoint_left.mp K.disjoint second first).elim
  · rfl

private noncomputable def chosenRows (K : Switch h s) (b : Bool) : Fin s ≃ ↥(chosen K b) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    cases b
    · exact K.card_passive
    · exact K.card_active)).symm

private noncomputable def openRows (K : Switch h s) : (Bool × Fin s) ≃ ↥K.board :=
  Equiv.ofBijective (fun p => ⟨(chosenRows K p.1 p.2).val,
    chosen_subset K p.1 (chosenRows K p.1 p.2).property⟩) (by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ eq
      have raw : (chosenRows K a i).val = (chosenRows K b j).val :=
        congrArg (fun t : ↥K.board => t.val) eq
      have also : (chosenRows K a i).val ∈ chosen K b :=
        raw.symm ▸ (chosenRows K b j).property
      have mode : a=b := chosen_unique K (chosenRows K a i).property also
      subst b
      exact Prod.ext rfl ((chosenRows K a).injective (Subtype.ext raw))
    · intro t
      have covered : t.val ∈ chosen K false ∪ chosen K true :=
        K.partition.symm ▸ t.property
      have someMode : ∃ b, t.val ∈ chosen K b := by
        rcases Finset.mem_union.mp covered with left | right
        · exact ⟨false,left⟩
        · exact ⟨true,right⟩
      obtain ⟨b,mem⟩ := someMode
      let u : ↥(chosen K b) := ⟨t.val,mem⟩
      refine ⟨(b,(chosenRows K b).symm u),Subtype.ext ?_⟩
      change ((chosenRows K b) ((chosenRows K b).symm u)).val = t.val
      rw [Equiv.apply_symm_apply])

private theorem openRows_mem_mode (K : Switch h s) (p : Bool × Fin s) (b : Bool) :
    (openRows K p).val ∈ chosen K b ↔ p.1=b := by
  have self : (openRows K p).val ∈ chosen K p.1 := (chosenRows K p.1 p.2).property
  exact ⟨chosen_unique K self,fun eq => eq ▸ self⟩

private theorem closeRows_mem_mode (h2 : 2 ≤ h) (K : Switch h s) (t : ↥K.board) (b : Bool) :
    (closeRows h2 K t).val ∈ closedMode K b ↔ t.val ∈ chosen K b := by
  constructor
  · intro member
    obtain ⟨u,mem,eq⟩ := Finset.mem_image.mp member
    have same := closeTriple_injOn h2 K.far (chosen_subset K b mem) t.property eq
    exact same ▸ mem
  · intro member
    exact Finset.mem_image.mpr ⟨t.val,member,rfl⟩

private theorem valid_of_closed_mode (h2 : 2 ≤ h) (hs : 0 < s) (K : Switch h s)
    (flags : ↥(closedBoard K.board) → Bool) (b : Bool)
    (isMode : ∀ t : ↥(closedBoard K.board), flags t = true ↔ t.val ∈ closedMode K b) :
    Satisfies flags (perfectCNF (closedBoard K.board)) := by
  classical
  apply (perfect_iff_unique _ _).mpr
  intro i j present
  let F := classFiber (closedMode K b) i j
  have one : F.card = 1 := by
    have count := closed_mode_valid h2 hs K b i j
    rwa [ite_eq_left (incident_closed_active K i j present)] at count
  obtain ⟨t,mem,only⟩ := Finset.card_eq_one_iff_existsUnique.mp one
  obtain ⟨mode,coord⟩ := mem_classFiber.mp mem
  let found : ↥(closedBoard K.board) := ⟨t,closed_mode_sub K b mode⟩
  refine ⟨found,⟨coord,(isMode found).mpr mode⟩,?_⟩
  intro u hits
  apply Subtype.ext
  exact only u.val (mem_classFiber.mpr ⟨(isMode u).mp hits.2,hits.1⟩)

private theorem closed_covers_iff (h2 : 2 ≤ h) (hs : 0 < s) (K : Switch h s)
    (flags : ↥(closedBoard K.board) → Bool) :
    Satisfies flags (perfectCNF (closedBoard K.board)) ↔
      ∃ b : Bool, ∀ p : Bool × Fin s, flags (closeRows h2 K (openRows K p)) = (p.1 == b) := by
  constructor
  · intro valid
    let lifted := flags ∘ closeRows h2 K
    have exactCover := private_exact_of_closed_cover h2 K flags valid
    have modes := (K.exact_modes _ (selected_subset lifted)).mp exactCover
    have someMode : ∃ b, selected lifted = chosen K b := by
      rcases modes with left | right
      · exact ⟨false,left⟩
      · exact ⟨true,right⟩
    obtain ⟨b,which⟩ := someMode
    refine ⟨b,fun p => Bool.eq_iff_iff.mpr ?_⟩
    rw [beq_iff_eq]
    change lifted (openRows K p) = true ↔ p.1=b
    rw [← mem_selected lifted (openRows K p),which,openRows_mem_mode]
  · rintro ⟨b,which⟩
    apply valid_of_closed_mode h2 hs K flags b
    intro t
    obtain ⟨u,rfl⟩ := (closeRows h2 K).surjective t
    obtain ⟨p,rfl⟩ := (openRows K).surjective u
    rw [which p,beq_iff_eq,closeRows_mem_mode,openRows_mem_mode]

private theorem degree_of_opposite_covers {B : Finset Triple} (flags : ↥B → Bool)
    (valid : Satisfies flags (perfectCNF B)) (other : Satisfies (fun t => !flags t) (perfectCNF B)) :
    ∀ i j, (degreeFiber B i j).card ≤ 2 := by
  classical
  intro i j
  by_cases occurs : incident B (i,j)
  · obtain ⟨x,_,uniqueX⟩ := (perfect_iff_unique B flags).mp valid i j occurs
    obtain ⟨y,_,uniqueY⟩ := (perfect_iff_unique B _).mp other i j occurs
    have sub : degreeFiber B i j ⊆ {x.val,y.val} := by
      intro t hit
      obtain ⟨mem,coord⟩ := mem_degreeFiber.mp hit
      let u : ↥B := ⟨t,mem⟩
      cases bit : flags u
      · have same := uniqueY u ⟨coord,by simp [bit]⟩
        have eq : t=y.val := congrArg (fun q : ↥B => q.val) same
        simp [eq]
      · have same := uniqueX u ⟨coord,bit⟩
        have eq : t=x.val := congrArg (fun q : ↥B => q.val) same
        simp [eq]
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · have empty : degreeFiber B i j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro t ht
      obtain ⟨mem,hit⟩ := mem_degreeFiber.mp ht
      exact occurs ⟨t,mem,hit⟩)
    simp [empty]

/-- Each copy contributes one independent Boolean choice of a full mode. -/
theorem exists_two_mode_switch_copies (h m : ℕ) (h2 : 2 ≤ h) :
    ∃ (s : ℕ) (B : Finset Triple) (row : (Fin m × Bool × Fin s) ≃ ↥B),
      0<s ∧ s≤8*2^h ∧ B.card=m*(2*s) ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card≤2) ∧
      (∀ flags, Satisfies flags (perfectCNF B) ↔ ∃ z : Fin m→Bool, ∀ p,
        flags (row p) = (p.2.1 == z p.1)) := by
  classical
  obtain ⟨s,hs,cap,⟨K⟩⟩ := switch_exists h h2
  let A := closedBoard K.board
  let B := matchingCopies m A
  let base : (Bool × Fin s) ≃ ↥A := (openRows K).trans (closeRows h2 K)
  let row : (Fin m × Bool × Fin s) ≃ ↥B :=
    ((Equiv.refl (Fin m)).prodCongr base).trans (copyRows m A)
  have cardA : A.card = 2*s := by
    simpa [Fintype.card_prod] using (Fintype.card_congr base).symm
  have cardB : B.card = m*(2*s) := by
    change (matchingCopies m A).card = _
    rw [card_matchingCopies,cardA]
  have covers (flags : ↥B → Bool) : Satisfies flags (perfectCNF B) ↔
      ∃ z : Fin m→Bool, ∀ p, flags (row p) = (p.2.1 == z p.1) := by
    change Satisfies flags (perfectCNF (matchingCopies m A)) ↔ _
    rw [satisfies_matchingCopies_iff]
    constructor
    · intro valid
      have choices (i : Fin m) := (closed_covers_iff h2 hs K _).mp (valid i)
      choose z agreement using choices
      exact ⟨z,fun p => agreement p.1 p.2⟩
    · rintro ⟨z,agreement⟩ i
      exact (closed_covers_iff h2 hs K _).mpr ⟨z i,fun p => agreement (i,p)⟩
  let flags (t : ↥B) : Bool := !((row.symm t).2.1)
  have modeFalse : Satisfies flags (perfectCNF B) := (covers flags).mpr
    ⟨fun _ => false,fun p => by
      change (!((row.symm (row p)).2.1)) = (p.2.1 == false)
      rw [Equiv.symm_apply_apply]
      cases p.2.1 <;> rfl⟩
  have modeTrue : Satisfies (fun t => !flags t) (perfectCNF B) := (covers _).mpr
    ⟨fun _ => true,fun p => by
      change (!(!((row.symm (row p)).2.1))) = (p.2.1 == true)
      rw [Equiv.symm_apply_apply]
      cases p.2.1 <;> rfl⟩
  exact ⟨s,B,row,hs,cap,cardB,noShort_matchingCopies m (noShort_closed K.long K.far),
    degree_of_opposite_covers flags modeFalse modeTrue,covers⟩

end PEqualNP.ResolutionCover.BalancedDag
