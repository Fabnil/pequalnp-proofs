import HighGirthResolutionTripleCover

/-!
Resolution lower bounds for balanced perfect three-dimensional matching.

Every vertex in the three projections of the resulting board is demanded.
The proof eliminates rows forced to be absent and lifts the resulting
resolution derivation with maximum width equal to the old width or three,
whichever is larger. The three projected vertex sets have equal cardinality.

Check the three earlier resolution-cover files in dependency order and put
their olean directory on LEAN_PATH before checking this file.
-/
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

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.ProofComplexity.Helpers

private theorem map_erase_embedding {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (C : Finset A) (l : A) :
    (C.erase l).map e = (C.map e).erase (e l) := by
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hne, hsC⟩ := Finset.mem_erase.mp hs
    exact Finset.mem_erase.mpr
      ⟨fun eq => hne (e.injective eq), Finset.mem_map.mpr ⟨s, hsC, rfl⟩⟩
  · intro ht
    obtain ⟨hne, htC⟩ := Finset.mem_erase.mp ht
    obtain ⟨s, hsC, rfl⟩ := Finset.mem_map.mp htC
    exact Finset.mem_map.mpr
      ⟨s, Finset.mem_erase.mpr ⟨fun eq => hne (congrArg e eq), hsC⟩, rfl⟩

/-- Embedding rows in the original board commutes with resolution on the same row. -/
theorem liftClause_resolvent
    (B : Finset (Fin 3 → Nat)) (need : Fin 3 × Nat → Prop)
    {C D R : Clause ↥(trimBoard B need)} (h : IsResolvent C D R) :
    IsResolvent (liftClause B need C) (liftClause B need D) (liftClause B need R) := by
  obtain ⟨v, hvC, hvD, rfl⟩ := h
  refine ⟨embedRow B need v, ?_, ?_, ?_⟩
  · exact Finset.mem_map.mpr ⟨(v, true), hvC, rfl⟩
  · exact Finset.mem_map.mpr ⟨(v, false), hvD, rfl⟩
  · change ((C.erase (v, true) ∪ D.erase (v, false)).map (embedLiteral B need)) =
      (C.map (embedLiteral B need)).erase (embedLiteral B need (v, true)) ∪
      (D.map (embedLiteral B need)).erase (embedLiteral B need (v, false))
    simp only [Finset.map_union, map_erase_embedding]

private theorem lift_derivation_line
    (B : Finset (Fin 3 → Nat)) (need : Fin 3 × Nat → Prop)
    (width3 : ∀ D ∈ boardCNF B need, D.card ≤ 3) (w : Nat)
    {π : List (Clause ↥(trimBoard B need))}
    (valid : IsDerivation (perfectCNF (trimBoard B need)) π) :
    (∀ C ∈ π, C.card ≤ w) →
    ∀ C ∈ π, SizeWidth.Der (boardCNF B need) (max w 3) (liftClause B need C) := by
  induction valid with
  | nil =>
    intro _ C hc
    simp at hc
  | @ax π C _ ax ih =>
    intro cap D hD
    rcases List.mem_cons.mp hD with heq | hD
    · subst D
      exact SizeWidth.Der.mono (le_max_right w 3)
        (trim_axiom_derivable B need width3 C ax)
    · exact ih (fun E he => cap E (List.mem_cons_of_mem C he)) D hD
  | @res π C D R _ hC hD hR ih =>
    intro cap E hE
    have prev := ih (fun Q hQ => cap Q (List.mem_cons_of_mem R hQ))
    rcases List.mem_cons.mp hE with heq | hE
    · subst E
      obtain ⟨v, hvC, hvD, hr⟩ := liftClause_resolvent B need hR
      have width : (liftClause B need R).card ≤ max w 3 := by
        rw [liftClause_card]
        exact (cap R List.mem_cons_self).trans (le_max_left w 3)
      rw [hr] at width ⊢
      exact SizeWidth.Der.res (v, true) (prev C hC) (prev D hD) hvC hvD width
    · exact prev E hE

/-- A refutation of the trimmed perfect-cover CNF lifts with width at most `max w 3`. -/
theorem lift_trim_refutation
    (B : Finset (Fin 3 → Nat)) (need : Fin 3 × Nat → Prop)
    (width3 : ∀ D ∈ boardCNF B need, D.card ≤ 3) (w : Nat)
    (π : List (Clause ↥(trimBoard B need)))
    (valid : IsRefutation (perfectCNF (trimBoard B need)) π)
    (cap : ∀ C ∈ π, C.card ≤ w) :
    ∃ ξ, IsRefutation (boardCNF B need) ξ ∧ ∀ C ∈ ξ, C.card ≤ max w 3 := by
  have emptyDer : SizeWidth.Der (boardCNF B need) (max w 3) (∅ : Clause ↥B) := by
    simpa [liftClause] using lift_derivation_line B need width3 w valid.1 cap ∅ valid.2
  obtain ⟨ξ, derivation, empty_mem, width⟩ := emptyDer.toList
  exact ⟨ξ, ⟨derivation, empty_mem⟩, width⟩

end PEqualNP.ResolutionCover.PerfectCover

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.SparseTriples
  (Formula Left Middle budget liftPort liftPort_required liftPort_injective Required
    card_middle card_right)
open PEqualNP.SparseDegree (width count menu leftEmbed middleEmbed rightEmbed)
open PEqualNP.Outside.L_meta_61145 (IsActive)
open PEqualNP.ResolutionCover.HighGirth (coverDemand)

variable {v m : Nat} {len : Fin m → Nat}

private theorem liftPort_range (X : Fin v → Bool) (positive : ∀ h, 0 < len h)
    (a : Left v len) : (∃ b, liftPort X b = a) ↔ Required X a := by
  constructor
  · rintro ⟨b,rfl⟩
    exact liftPort_required X b
  · intro demanded
    rcases a with q | (⟨i,b⟩ | (o | h))
    · exact ⟨.inl q,rfl⟩
    · change b = X i at demanded
      subst b
      exact ⟨.inr (.inl i),rfl⟩
    · exact ⟨.inr (.inr o),rfl⟩
    · change len h = 0 at demanded
      exact (Nat.ne_of_gt (positive h) demanded).elim

/-- The fixed menu requests the same number of labels in each bank. -/
theorem card_menu (positive : ∀ h, 0 < len h) (i : Fin 3) :
    (menu (len := len) (fun _ : Fin v => false) i).card = budget v len := by
  classical
  let X : Fin v → Bool := fun _ => false
  fin_cases i
  · let asked : Finset (Left v len) := Finset.univ.filter (Required X)
    change (asked.image (leftEmbed v len)).card = _
    have image : (Finset.univ : Finset (Middle v len)).image (liftPort X) = asked := by
      ext a
      simp only [asked, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact liftPort_range X positive a
    rw [Finset.card_image_of_injective _ (leftEmbed v len).injective, ← image,
      Finset.card_image_of_injective _ (liftPort_injective X), Finset.card_univ, card_middle]
  · change (Finset.univ.image (middleEmbed v len)).card = _
    rw [Finset.card_image_of_injective _ (middleEmbed v len).injective, Finset.card_univ, card_middle]
  · change (Finset.univ.image (rightEmbed v len)).card = _
    rw [Finset.card_image_of_injective _ (rightEmbed v len).injective, Finset.card_univ, card_right]

/-- The required old labels and all internal labels of a lifted bank. -/
noncomputable def requiredLabels (s : Nat) (F : Formula v m len) (i : Fin 3) : Finset Nat :=
  (menu (len := len) (fun _ : Fin v => false) i).image Fin.val ∪
    Finset.Ico (width v len) (width v len + 3*s*count ∅ F)

theorem mem_requiredLabels (s : Nat) (F : Formula v m len) (i : Fin 3) (j : Nat) :
    j ∈ requiredLabels s F i ↔ coverDemand s F (i,j) := by
  simp only [requiredLabels, Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
    coverDemand, IsActive]

theorem card_requiredLabels (s : Nat) (F : Formula v m len)
    (positive : ∀ h, 0 < len h) (i : Fin 3) :
    (requiredLabels s F i).card = budget v len + 3*s*count ∅ F := by
  unfold requiredLabels
  have separated : Disjoint ((menu (len := len) (fun _ : Fin v => false) i).image Fin.val)
      (Finset.Ico (width v len) (width v len + 3*s*count ∅ F)) := by
    apply Finset.disjoint_left.mpr
    intro j old internal
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp old
    exact (not_lt_of_ge (Finset.mem_Ico.mp internal).1) a.isLt
  rw [Finset.card_union_of_disjoint separated, Finset.card_image_of_injective _ Fin.val_injective,
    card_menu positive, Nat.card_Ico, Nat.add_sub_cancel_left]

end PEqualNP.ResolutionCover.PerfectCover

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort)

private def candidates (B : Finset Triple) (p : Fin 3 × Nat) : Finset {t // t ∈ B} :=
  Finset.univ.filter (fun t : {t // t ∈ B} => t.val p.1 = p.2)

private noncomputable def extendFlags (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (f : {t // t ∈ trimBoard B need} → Bool) (t : {t // t ∈ B}) : Bool := by
  classical
  exact if kept : t.val ∈ trimBoard B need then f ⟨t.val,kept⟩ else false

private theorem extend_on_trim (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (f : {t // t ∈ trimBoard B need} → Bool) (t : {t // t ∈ trimBoard B need}) :
    extendFlags B need f (embedRow B need t) = f t := by
  unfold extendFlags
  have present : (embedRow B need t).val ∈ trimBoard B need := t.property
  rw [dite_eq_left present]
  exact congrArg f (Subtype.ext (embedRow_val B need t))

private theorem count_extend (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (f : {t // t ∈ trimBoard B need} → Bool) (p : Fin 3 × Nat) :
    ((candidates B p).filter (fun t => extendFlags B need f t = true)).card =
      ((candidates (trimBoard B need) p).filter (fun t => f t = true)).card := by
  classical
  have mapped :
      (candidates B p).filter (fun t => extendFlags B need f t = true) =
        ((candidates (trimBoard B need) p).filter (fun t => f t = true)).map (embedRow B need) := by
    ext t
    simp only [Finset.mem_filter, candidates, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨label,selected⟩
      by_cases keep : t.val ∈ trimBoard B need
      · let r : {x // x ∈ trimBoard B need} := ⟨t.val,keep⟩
        have same : embedRow B need r = t := Subtype.ext rfl
        refine ⟨r,⟨label,?_⟩,same⟩
        rwa [← extend_on_trim B need f r, same]
      · have excluded : extendFlags B need f t = false := by simp [extendFlags,keep]
        rw [excluded] at selected
        cases selected
    · rintro ⟨u,⟨label,selected⟩,rfl⟩
      exact ⟨label,(extend_on_trim B need f u).trans selected⟩
  rw [mapped,Finset.card_map]

/-- When all demands survive pruning, a perfect cover of the remaining board satisfies the
original demand. The extra flags are set to false. -/
theorem trim_satisfiable_source (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (full : ∀ p, incident (trimBoard B need) p ↔ need p)
    (sat : Satisfiable (perfectCNF (trimBoard B need))) : Satisfiable (boardCNF B need) := by
  classical
  obtain ⟨f,good⟩ := sat
  have counts := (satisfies_cover_iff f (candidates (trimBoard B need))
    (incident (trimBoard B need))).mp good
  refine ⟨extendFlags B need f, (satisfies_cover_iff _ (candidates B) need).mpr ?_⟩
  intro p
  rw [count_extend B need f p, counts p]
  by_cases active : need p
  · rw [ite_eq_left active, ite_eq_left ((full p).mpr active)]
  · rw [ite_eq_right active, ite_eq_right (fun h => active ((full p).mp h))]

theorem noShort_trim {h : Nat} {B : Finset Triple} (noShort : NoShort h B)
    (need : Fin 3 × Nat → Prop) : NoShort h (trimBoard B need) := by
  intro l limit
  rintro ⟨e,a,he,ha,visits⟩
  exact noShort l limit ⟨e,a,he,ha,fun j =>
    ⟨trim_subset B need (visits j).1,(visits j).2⟩⟩

theorem degree_trim (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (i : Fin 3) (j : Nat) :
    (degreeFiber (trimBoard B need) i j).card ≤ 3 := by
  have sub : degreeFiber (trimBoard B need) i j ⊆ degreeFiber B i j := by
    intro t hit
    obtain ⟨member,label⟩ := mem_degreeFiber.mp hit
    exact mem_degreeFiber.mpr ⟨trim_subset B need member,label⟩
  exact (Finset.card_le_card sub).trans (degree i j)

private noncomputable def selected (B : Finset Triple) (f : {t // t ∈ B} → Bool) :
    Finset Triple :=
  (Finset.univ.filter (fun t => f t = true)).image Subtype.val

private theorem count_selected (B : Finset Triple) (f : {t // t ∈ B} → Bool) (p : Fin 3 × Nat) :
    ((candidates B p).filter (fun t => f t = true)).card =
      (degreeFiber (selected B f) p.1 p.2).card := by
  unfold degreeFiber selected candidates
  rw [Finset.filter_image,Finset.card_image_of_injective _ Subtype.val_injective]
  simp only [Finset.filter_filter,and_comm]

/-- Satisfying the CNF is equivalent to choosing a perfect matching of the three projections. -/
theorem perfectCNF_satisfiable_iff (B : Finset Triple) :
    Satisfiable (perfectCNF B) ↔
      ∃ (W : Finset Triple), W ⊆ B ∧
        letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        ∀ i j, (degreeFiber W i j).card = if incident B (i,j) then 1 else 0 := by
  classical
  constructor
  · rintro ⟨flags,good⟩
    refine ⟨selected B flags,?_,?_⟩
    · intro t hit
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hit
      exact r.property
    · intro i j
      have count := (satisfies_cover_iff flags (candidates B) (incident B)).mp good (i,j)
      rw [count_selected] at count
      exact count
  · rintro ⟨W,contained,perfect⟩
    let flags (t : {t // t ∈ B}) : Bool := decide (t.val ∈ W)
    have all : selected B flags = W := by
      ext t
      constructor
      · intro hit
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hit
        exact of_decide_eq_true (Finset.mem_filter.mp hr).2
      · intro hit
        let r : {t // t ∈ B} := ⟨t,contained hit⟩
        exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hit⟩,rfl⟩
    refine ⟨flags,(satisfies_cover_iff flags (candidates B) (incident B)).mpr ?_⟩
    intro p
    rw [count_selected,all]
    exact perfect p.1 p.2

end PEqualNP.ResolutionCover.PerfectCover

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover.Expansion (majority_of_expansion)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree
  coverBoard_long cover_axiom_width cover_satisfiable_source expander_girth_width_floor)
open PEqualNP.ResolutionCover.TseitinCover (formula lengths source_eq lengths_positive occurrences_le)
open PEqualNP.SparseDegree (count)

private theorem bank_count {v m : Nat} {len : Fin m → Nat} (P : Finset (Fin 3 → Nat))
    (s : Nat) (F : PEqualNP.SparseTriples.Formula v m len) (positive : ∀ j, 0 < len j)
    (full : ∀ p, incident P p ↔ coverDemand s F p) (i : Fin 3) :
    (P.image (fun t => t i)).card = PEqualNP.SparseTriples.budget v len + 3*s*count ∅ F := by
  have same : P.image (fun t => t i) = requiredLabels s F i := by
    apply Finset.ext
    intro j
    exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
  rw [same]
  exact card_requiredLabels s F positive i

set_option maxHeartbeats 900000 in
/-- Ordinary perfect three-dimensional matching on three equally large banks has the same
width bound, with uniform dependence of length on the incidence-girth cutoff. -/
theorem balanced_perfect_cover_family :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h N : Nat, 2 ≤ h → 1920 ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        B.card ≤ 15876*2^h*N ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
        (∀ w (π : List (Clause {t // t ∈ B})), IsRefutation (perfectCNF B) π →
          (∀ C ∈ π, C.card ≤ w) → N ≤ 192*(w+2)) ∧
        ∀ π : List (Clause {t // t ∈ B}), IsRefutation (perfectCNF B) π →
          Real.exp (γ*(N:ℝ)/(2:ℝ)^h) ≤ (π.length:ℝ) := by
  obtain ⟨c,cpos,sizeLower⟩ := exp_size_of_linear_floor
  let base : ℝ := 144*3969*128^2*c^2
  refine ⟨4/base,by positivity,?_⟩
  intro h N two large
  obtain ⟨G,degree,expand⟩ := CubicFamily.exists_expands N (by omega)
  have hm : 2 ≤ 4*N := by omega
  obtain ⟨charge,whole⟩ := majority_of_expansion expand ∅ (by simpa using (show 0 < 4*N by omega))
  obtain ⟨s,hs,upper,⟨S⟩⟩ := switch_exists h two
  let F := formula G charge
  let B := coverBoard hs S F
  let need := coverDemand s F
  let P := trimBoard B need
  have axiomCap := cover_axiom_width B need (coverBoard_degree hs S F)
  have noSmall (π : List (Clause {t // t ∈ B})) (valid : IsRefutation (boardCNF B need) π)
      (cap : ∀ C ∈ π, C.card ≤ 3) : False := by
    have floor := expander_girth_width_floor G charge hm degree expand whole hs S 3 π valid cap
    omega
  have full : ∀ p, incident P p ↔ need p := trim_required_iff B need axiomCap noSmall
  have resilient (R : Finset (Fin (6*N))) (cap : R.card ≤ 0+1) :
      ∃ v, G.BigComp R v := majority_of_expansion expand R (by omega)
  obtain ⟨D⟩ := tseitin_duplicator G charge 0 hm resilient whole
  have positive := lengths_positive G charge D
  let k := PEqualNP.SparseTriples.budget (6*N) (lengths G charge) + 3*s*count ∅ F
  have kpos : 0 < k := by
    unfold k PEqualNP.SparseTriples.budget PEqualNP.SparseTriples.slots
    omega
  have balanced : ∀ i : Fin 3, (P.image (fun t => t i)).card = k :=
    bank_count P s F positive full
  have raw : count ∅ F ≤ 324*N := by
    have countBound : count ∅ F ≤ 6 * PEqualNP.SparseTriples.slots (6*N) (lengths G charge) :=
      PEqualNP.SparseTriples.board_card ∅ F
    have occ := occurrences_le G charge degree
    unfold PEqualNP.SparseTriples.slots at countBound
    omega
  have switchBound : 6*s+1 ≤ 49*2^h := by
    have positive : 0 < (2:Nat)^h := by positivity
    omega
  have boardBound : P.card ≤ 15876*2^h*N := by
    calc
      P.card ≤ B.card := Finset.card_le_card (trim_subset B need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs S F
      _ ≤ (6*s+1)*(324*N) := Nat.mul_le_mul_left _ raw
      _ ≤ (49*2^h)*(324*N) := Nat.mul_le_mul_right _ switchBound
      _ = 15876*2^h*N := by ring
  have degreeBound := degree_trim B need (coverBoard_degree hs S F)
  have axioms := cover_axiom_width P (incident P) degreeBound
  have unsat : ¬ Satisfiable (perfectCNF P) := by
    intro sat
    have source := cover_satisfiable_source hs S F (trim_satisfiable_source B need full sat)
    change Satisfiable (sourceCNF (formula G charge)) at source
    rw [source_eq] at source
    exact tseitin_unsat G charge source
  have widthFloor (w : Nat) (π : List (Clause {t // t ∈ P}))
      (valid : IsRefutation (perfectCNF P) π) (cap : ∀ C ∈ π, C.card ≤ w) :
      4*N ≤ 6*128*(w+2) := by
    obtain ⟨ξ,validSource,widthSource⟩ := lift_trim_refutation B need axiomCap w π valid cap
    have floor := expander_girth_width_floor G charge hm degree expand whole hs S (max w 3)
      ξ validSource widthSource
    by_cases enough : 3 ≤ w
    · simpa only [max_eq_left enough] using floor
    · rw [max_eq_right (by omega : w ≤ 3)] at floor
      omega
  refine ⟨P,k,boardBound,noShort_trim (coverBoard_long hs S F) need,kpos,
    balanced,degreeBound,axioms,unsat,?_,?_⟩
  · intro w π valid cap
    have floor := widthFloor w π valid cap
    omega
  · intro π valid
    have bound : Fintype.card {t // t ∈ P} ≤ (3969*2^h)*(4*N) := by
      rw [Fintype.card_coe]
      calc
        _ ≤ 15876*2^h*N := boardBound
        _ = (3969*2^h)*(4*N) := by ring
    have nonempty : 0 < Fintype.card {t // t ∈ P} := by
      by_contra! nonpos
      letI : IsEmpty {t // t ∈ P} := Fintype.card_eq_zero_iff.mp (by omega)
      have zeroWidth : ∀ C ∈ π, C.card ≤ 0 := by
        intro C _
        rw [Finset.eq_empty_of_isEmpty C, Finset.card_empty]
      have impossible := widthFloor 0 π valid zeroWidth
      omega
    have size := sizeLower {t // t ∈ P} (perfectCNF P)
      π (4*N) 128 (3969*2^h) valid axioms (by decide) (by omega) nonempty bound widthFloor
    have exponent :
        ((4*N:Nat):ℝ) / (144 * ((3969*2^h:Nat):ℝ) * 128^2 * c^2) =
          (4/base)*(N:ℝ)/(2:ℝ)^h := by
      push_cast
      have denom : 144 * (3969 * (2:ℝ)^h) * 128^2 * c^2 = base * (2:ℝ)^h := by
        dsimp [base]
        ring
      rw [denom, ← div_div]
      ring
    norm_num only [Nat.cast_ofNat] at exponent size
    rwa [exponent] at size

end PEqualNP.ResolutionCover.PerfectCover

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort)

private theorem board_power_le (q : Nat) {T p : ℝ} (nonnegative : 0 ≤ T) (ppos : 0 < p)
    (bound : T ≤ 30481920 * p^(q+1)) :
    T ^ (((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ)) ≤
      30481920 * p^(q-1) := by
  let e : ℝ := ((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ)
  have eNonnegative : 0 ≤ e := by unfold e; positivity
  have eAtMostOne : e ≤ 1 := by
    unfold e
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((q+1 : Nat) : ℝ))).mpr
    rw [one_mul]
    exact_mod_cast (show q-1 ≤ q+1 by omega)
  have exponent :
      ((q+1 : Nat) : ℝ) * e = ((q-1 : Nat) : ℝ) := by
    unfold e
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  have power : (p^(q+1))^e = p^(q-1) := by
    rw [← Real.rpow_natCast_mul ppos.le, exponent, Real.rpow_natCast]
  have coefficient : (30481920 : ℝ)^e ≤ 30481920 := by
    calc
      _ ≤ (30481920 : ℝ)^(1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) eAtMostOne
      _ = _ := Real.rpow_one _
  change T^e ≤ _
  calc
    _ ≤ (30481920*p^(q+1))^e := Real.rpow_le_rpow nonnegative bound eNonnegative
    _ = (30481920 : ℝ)^e * p^(q-1) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 30481920) (pow_nonneg ppos.le _), power]
    _ ≤ _ := mul_le_mul_of_nonneg_right coefficient (pow_nonneg ppos.le _)

/-- For every fixed exponent parameter, balance the banks and grow the incidence-girth cutoff. -/
theorem balanced_growing_girth_length :
    ∃ c : ℝ, 0 < c ∧ ∀ q h : Nat, 2 ≤ q → 2 ≤ h →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        B.card ≤ 30481920 * (2^h)^(q+1) ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
        (∀ w (π : List (Clause {t // t ∈ B})), IsRefutation (perfectCNF B) π →
          (∀ C ∈ π, C.card ≤ w) → 10*(2^h)^q ≤ w+2) ∧
        ∀ π : List (Clause {t // t ∈ B}), IsRefutation (perfectCNF B) π →
          Real.exp (c * (B.card : ℝ) ^ (((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ))) ≤
            (π.length : ℝ) := by
  obtain ⟨γ,γpos,family⟩ := balanced_perfect_cover_family
  let c : ℝ := 1920*γ/30481920
  have cpos : 0 < c := by unfold c; positivity
  refine ⟨c,cpos,?_⟩
  intro q h hq hmin
  let N : Nat := 1920 * ((2 : Nat)^h)^q
  have powers : 1 ≤ ((2 : Nat)^h)^q := Nat.succ_le_of_lt (by positivity)
  have large : 1920 ≤ N := by
    simpa only [N, Nat.mul_one] using Nat.mul_le_mul_left 1920 powers
  obtain ⟨B,k,card,short,kpos,balanced,degree,width,unsat,widthFloor,lengthFloor⟩ :=
    family h N hmin large
  have boardBound : B.card ≤ 30481920 * (2^h)^(q+1) := by
    calc
      B.card ≤ 15876 * 2^h * N := card
      _ = _ := by unfold N; rw [pow_succ]; ring
  refine ⟨B,k,boardBound,short,kpos,balanced,degree,width,unsat,?_,?_⟩
  · intro w π refutation cap
    have lower := widthFloor w π refutation cap
    unfold N at lower
    omega
  · let p : ℝ := (2 : ℝ)^h
    have ppos : 0 < p := by unfold p; positivity
    have Nreal : (N : ℝ) = 1920*p^q := by
      unfold p
      exact_mod_cast (show N = 1920 * ((2 : Nat)^h)^q from rfl)
    have step : q-1+1 = q := by omega
    have power : p^q = p^(q-1)*p := by rw [← pow_succ, step]
    have expo : γ * (N : ℝ) / p = 1920*γ*p^(q-1) := by
      calc
        _ = (1920*γ*p^(q-1))*p/p := by rw [Nreal, power]; ring
        _ = _ := mul_div_cancel_right₀ _ ppos.ne'
    have realCard : (B.card : ℝ) ≤ 30481920 * p^(q+1) := by
      unfold p
      exact_mod_cast boardBound
    have norm : c * (B.card : ℝ) ^ (((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ)) ≤
        γ * (N : ℝ) / p := by
      calc
        _ ≤ c * (30481920*p^(q-1)) :=
          mul_le_mul_of_nonneg_left (board_power_le q (by positivity) ppos realCard) cpos.le
        _ = _ := by
          rw [expo]
          unfold c
          rw [← mul_assoc, div_mul_cancel₀ _ (by norm_num : (30481920 : ℝ) ≠ 0)]
    intro π refutation
    exact (Real.exp_le_exp.mpr norm).trans (lengthFloor π refutation)

end PEqualNP.ResolutionCover.PerfectCover
