import ExpanderResolutionTripleCover

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.ProofComplexity.Helpers.SizeWidth (Der neg)

abbrev Triple := Fin 3 → Nat
abbrev Label := Fin 3 × Nat

noncomputable def trimBoard (B : Finset Triple) (need : Label → Prop) : Finset Triple := by
  classical
  exact B.filter (fun t => ∀ i, need (i,t i))

theorem mem_trimBoard {B : Finset Triple} {need : Label → Prop} {t : Triple} :
    t ∈ trimBoard B need ↔ t ∈ B ∧ ∀ i, need (i,t i) := by
  classical
  exact Finset.mem_filter

theorem trim_subset (B : Finset Triple) (need : Label → Prop) : trimBoard B need ⊆ B :=
  fun _ ht => (mem_trimBoard.mp ht).1

def incident (B : Finset Triple) (p : Label) : Prop :=
  ∃ t ∈ B, t p.1 = p.2

noncomputable def perfectCNF (B : Finset Triple) : Set (Clause ↥B) :=
  boardCNF B (incident B)

def embedRow (B : Finset Triple) (need : Label → Prop) : ↥(trimBoard B need) ↪ ↥B :=
  ⟨fun t => ⟨t.val,trim_subset B need t.property⟩,fun _ _ eq =>
    Subtype.ext (congrArg (fun t : ↥B => t.val) eq)⟩

@[simp] theorem embedRow_val (B : Finset Triple) (need : Label → Prop) (t : ↥(trimBoard B need)) :
    (embedRow B need t).val = t.val := rfl

def embedLiteral (B : Finset Triple) (need : Label → Prop) :
    Literal ↥(trimBoard B need) ↪ Literal ↥B :=
  ⟨fun l => (embedRow B need l.1,l.2),fun _ _ eq => Prod.ext
    ((embedRow B need).injective (congrArg (fun l : Literal ↥B => l.1) eq))
    (congrArg (fun l : Literal ↥B => l.2) eq)⟩

@[simp] theorem embedLiteral_apply (B : Finset Triple) (need : Label → Prop)
    (l : Literal ↥(trimBoard B need)) : embedLiteral B need l = (embedRow B need l.1,l.2) := rfl

def liftClause (B : Finset Triple) (need : Label → Prop) (C : Clause ↥(trimBoard B need)) :
    Clause ↥B := C.map (embedLiteral B need)

@[simp] theorem liftClause_card (B : Finset Triple) (need : Label → Prop)
    (C : Clause ↥(trimBoard B need)) : (liftClause B need C).card = C.card := Finset.card_map _

private def boardFiber (B : Finset Triple) (p : Label) : Finset ↥B :=
  Finset.univ.filter (fun t : ↥B => t.val p.1 = p.2)

private theorem mem_boardFiber {B : Finset Triple} {p : Label} {t : ↥B} :
    t ∈ boardFiber B p ↔ t.val p.1 = p.2 := by
  simp only [boardFiber,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem kept_incident_needed {B : Finset Triple} {need : Label → Prop} {p : Label}
    (used : incident (trimBoard B need) p) : need p := by
  obtain ⟨t,ht,label⟩ := used
  rcases p with ⟨i,j⟩
  have good := (mem_trimBoard.mp ht).2 i
  change t i = j at label
  rwa [←label]

private theorem removed_unit (B : Finset Triple) (need : Label → Prop) {t : ↥B}
    (removed : t.val ∉ trimBoard B need) : ({(t,false)} : Clause ↥B) ∈ boardCNF B need := by
  classical
  have bad : ¬ ∀ i, need (i,t.val i) :=
    fun all => removed (mem_trimBoard.mpr ⟨t.property,all⟩)
  obtain ⟨i,missing⟩ := not_forall.mp bad
  exact ⟨(i,t.val i),Or.inr (Or.inl ⟨missing,t,mem_boardFiber.mpr rfl,rfl⟩)⟩

private theorem erase_to_filter {V : Type} [DecidableEq V] {F : Set (Clause V)} {W : Nat}
    (keep : Literal V → Prop) [DecidablePred keep] (A : Clause V)
    (derivation : Der F W A) (width : A.card ≤ W)
    (units : ∀ l ∈ A, ¬ keep l → Der F W {neg l}) : Der F W (A.filter keep) := by
  classical
  by_cases all : ∀ l ∈ A, keep l
  · rwa [Finset.filter_eq_self.mpr all]
  · obtain ⟨l,failure⟩ := not_forall.mp all
    obtain ⟨member,bad⟩ := not_imp.mp failure
    have narrow : (A.erase l).card ≤ W := Finset.card_erase_le.trans width
    have union : A.erase l ∪ ({neg l} : Clause V).erase (neg l) = A.erase l := by simp
    have erased := Der.res l derivation (units l member bad) member (by simp)
      (by rw [union]; exact narrow)
    rw [union] at erased
    have same : (A.erase l).filter keep = A.filter keep := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun eq => bad (eq ▸ h.2),h.1⟩,h.2⟩⟩
    rw [←same]
    exact erase_to_filter keep (A.erase l) erased narrow
      (fun x hx => units x (Finset.mem_of_mem_erase hx))
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem member

private theorem lift_alo_eq_filter (B : Finset Triple) (need : Label → Prop) (p : Label) :
    liftClause B need ((boardFiber (trimBoard B need) p).image (fun t => (t,true))) =
      ((boardFiber B p).image (fun t => (t,true))).filter (fun l => l.1.val ∈ trimBoard B need) := by
  apply Finset.ext
  intro l
  change l ∈ ((boardFiber (trimBoard B need) p).image (fun t => (t,true))).map (embedLiteral B need) ↔ _
  constructor
  · intro hl
    obtain ⟨l₀,mem,rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨t,atLabel,rfl⟩ := Finset.mem_image.mp mem
    have hit : t.val p.1 = p.2 := (mem_boardFiber (p := p) (t := t)).mp atLabel
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨embedRow B need t,mem_boardFiber.mpr hit,rfl⟩,t.property⟩
  · intro hl
    obtain ⟨mem,kept⟩ := Finset.mem_filter.mp hl
    obtain ⟨t,atLabel,rfl⟩ := Finset.mem_image.mp mem
    let t₀ : ↥(trimBoard B need) := ⟨t.val,kept⟩
    have same : embedRow B need t₀ = t := Subtype.ext rfl
    have hit : t.val p.1 = p.2 := (mem_boardFiber (p := p) (t := t)).mp atLabel
    exact Finset.mem_map.mpr ⟨(t₀,true),Finset.mem_image.mpr
      ⟨t₀,mem_boardFiber.mpr hit,rfl⟩,Prod.ext same rfl⟩

private theorem trimmed_alo_der (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ D ∈ boardCNF B need, D.card ≤ 3) (p : Label) (needed : need p) :
    Der (boardCNF B need) 3
      (liftClause B need ((boardFiber (trimBoard B need) p).image (fun t => (t,true)))) := by
  let A := (boardFiber B p).image (fun t => (t,true))
  have ax : A ∈ boardCNF B need := ⟨p,Or.inl ⟨needed,rfl⟩⟩
  rw [lift_alo_eq_filter]
  apply erase_to_filter _ A (Der.ax ax (width3 A ax)) (width3 A ax)
  intro l member removed
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp member
  have ax := removed_unit B need (t := t) removed
  exact Der.ax ax (width3 _ ax)

theorem trim_required_iff (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ D ∈ boardCNF B need, D.card ≤ 3)
    (noWidth3 : ∀ π : List (Clause ↥B), IsRefutation (boardCNF B need) π →
      (∀ D ∈ π, D.card ≤ 3) → False) (p : Label) :
    incident (trimBoard B need) p ↔ need p := by
  classical
  refine ⟨kept_incident_needed,fun needed => ?_⟩
  by_contra missing
  have empty : boardFiber (trimBoard B need) p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t member
    exact missing ⟨t.val,t.property,mem_boardFiber.mp member⟩
  have derived := trimmed_alo_der B need width3 p needed
  rw [empty] at derived
  have refuted : Der (boardCNF B need) 3 ∅ := by simpa [liftClause] using derived
  obtain ⟨π,proof,emptyMem,bound⟩ := refuted.toList
  exact noWidth3 π ⟨proof,emptyMem⟩ bound

theorem trim_axiom_derivable (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ D ∈ boardCNF B need, D.card ≤ 3) (C : Clause ↥(trimBoard B need))
    (ax : C ∈ perfectCNF (trimBoard B need)) : Der (boardCNF B need) 3 (liftClause B need C) := by
  obtain ⟨p,clause⟩ := ax
  rcases clause with required | banned | conflict
  · obtain ⟨needed,rfl⟩ := required
    exact trimmed_alo_der B need width3 p (kept_incident_needed needed)
  · obtain ⟨notIncident,t,member,_⟩ := banned
    exact (notIncident ⟨t.val,t.property,mem_boardFiber.mp member⟩).elim
  · obtain ⟨t,inT,u,inU,different,rfl⟩ := conflict
    have hitT : t.val p.1 = p.2 := (mem_boardFiber (p := p) (t := t)).mp inT
    have hitU : u.val p.1 = p.2 := (mem_boardFiber (p := p) (t := u)).mp inU
    have original : ({(embedRow B need t,false),(embedRow B need u,false)} : Clause ↥B) ∈
        boardCNF B need :=
      ⟨p,Or.inr (Or.inr ⟨embedRow B need t,mem_boardFiber.mpr hitT,
        embedRow B need u,mem_boardFiber.mpr hitU,
        fun e => different ((embedRow B need).injective e),rfl⟩)⟩
    simpa [liftClause] using Der.ax original (width3 _ original)

end PEqualNP.ResolutionCover.PerfectCover
