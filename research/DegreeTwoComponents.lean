import BranchingCoverCount

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple incident perfectCNF boardEmbedding perfect_iff_unique)

/-- A degree-two label imposes an opposite choice on its two incident rows. -/
def DegreeTwoStep (B : Finset Triple) (x y : ↥B) : Prop :=
  ∃ (i : Fin 3) (j : ℕ), x.val i = j ∧ y.val i = j ∧ (degreeFiber B i j).card = 2

abbrev DegreeTwoReach (B : Finset Triple) := Relation.ReflTransGen (DegreeTwoStep B)

private theorem degreeTwoStep_symm {B : Finset Triple} {x y : ↥B}
    (step : DegreeTwoStep B x y) : DegreeTwoStep B y x := by
  obtain ⟨i,j,hx,hy,size⟩ := step
  exact ⟨i,j,hy,hx,size⟩

private theorem degreeTwoReach_symm {B : Finset Triple} {x y : ↥B}
    (path : DegreeTwoReach B x y) : DegreeTwoReach B y x := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact (Relation.ReflTransGen.single (degreeTwoStep_symm edge)).trans ih

private def degreeTwoRelation (B : Finset Triple) : Setoid ↥B where
  r := DegreeTwoReach B
  iseqv := ⟨fun _ => .refl, degreeTwoReach_symm, fun a b => a.trans b⟩

/-- The row components obtained using just the labels of degree two. -/
abbrev DegreeTwoComponent (B : Finset Triple) := Quotient (degreeTwoRelation B)

def degreeTwoIndex (B : Finset Triple) (t : ↥B) : DegreeTwoComponent B := Quotient.mk _ t

theorem degreeTwoIndex_surjective (B : Finset Triple) :
    Function.Surjective (degreeTwoIndex B) := Quotient.mk_surjective

noncomputable instance degreeTwoComponentFintype (B : Finset Triple) :
    Fintype (DegreeTwoComponent B) := by
  letI : Finite (DegreeTwoComponent B) :=
    Finite.of_surjective (degreeTwoIndex B) (degreeTwoIndex_surjective B)
  exact Fintype.ofFinite (DegreeTwoComponent B)

theorem degreeTwoComponents_nonempty (B : Finset Triple) (connected : BoardConnected B) :
    Nonempty (DegreeTwoComponent B) := by
  obtain ⟨t,mem⟩ := connected.1
  exact ⟨degreeTwoIndex B ⟨t,mem⟩⟩

theorem degreeTwoIndex_eq_iff (B : Finset Triple) (x y : ↥B) :
    degreeTwoIndex B x = degreeTwoIndex B y ↔ DegreeTwoReach B x y :=
  ⟨Quotient.exact (s := degreeTwoRelation B), Quotient.sound (s := degreeTwoRelation B)⟩

private theorem two_rows_cover_opposite {B : Finset Triple} {flags : ↥B → Bool}
    {x y : ↥B} (distinct : x ≠ y) (i : Fin 3) (j : ℕ)
    (hx : x.val i = j) (hy : y.val i = j) (size : (degreeFiber B i j).card = 2)
    (fit : ∃! t : ↥B, t.val i = j ∧ flags t = true) : flags x = !flags y := by
  classical
  have rawDistinct : x.val ≠ y.val := fun eq => distinct (Subtype.ext eq)
  have xmem : x.val ∈ degreeFiber B i j := mem_degreeFiber.mpr ⟨x.property,hx⟩
  have ymem : y.val ∈ degreeFiber B i j := mem_degreeFiber.mpr ⟨y.property,hy⟩
  have fiber : ({x.val,y.val} : Finset Triple) = degreeFiber B i j := by
    apply Finset.eq_of_subset_of_card_le
      (Finset.insert_subset xmem (Finset.singleton_subset_iff.mpr ymem))
    simp [size, Finset.card_insert_of_notMem, rawDistinct]
  have rows (t : ↥B) (coord : t.val i = j) : t = x ∨ t = y := by
    have member : t.val ∈ degreeFiber B i j := mem_degreeFiber.mpr ⟨t.property,coord⟩
    rw [← fiber,Finset.mem_insert,Finset.mem_singleton] at member
    exact member.imp Subtype.ext Subtype.ext
  obtain ⟨selected,hs,unique⟩ := fit
  have atLeastOne : flags x = true ∨ flags y = true := by
    rcases rows selected hs.1 with eq | eq
    · exact Or.inl (eq ▸ hs.2)
    · exact Or.inr (eq ▸ hs.2)
  have atMostOne : ¬ (flags x = true ∧ flags y = true) := fun both =>
    distinct ((unique x ⟨hx,both.1⟩).trans (unique y ⟨hy,both.2⟩).symm)
  cases fx : flags x <;> cases fy : flags y <;> simp [fx,fy] at atLeastOne atMostOne ⊢

private def rowFlip {B : Finset Triple} (base flags : ↥B → Bool) (t : ↥B) : Bool :=
  if base t then !flags t else flags t

private theorem rowFlip_step {B : Finset Triple} {base flags : ↥B → Bool}
    (baseFit : Satisfies base (perfectCNF B)) (fit : Satisfies flags (perfectCNF B))
    {x y : ↥B} (edge : DegreeTwoStep B x y) : rowFlip base flags x = rowFlip base flags y := by
  by_cases same : x = y
  · rw [same]
  obtain ⟨i,j,hx,hy,size⟩ := edge
  have present : incident B (i,j) := ⟨x.val,x.property,hx⟩
  have opposite (f : ↥B → Bool) (hf : Satisfies f (perfectCNF B)) : f x = !f y :=
    two_rows_cover_opposite same i j hx hy size ((perfect_iff_unique B f).mp hf i j present)
  simp only [rowFlip, opposite base baseFit, opposite flags fit]
  cases base y <;> cases flags y <;> rfl

/-- A cover differs from the reference cover by a single bit per degree-two component. -/
def degreeTwoMode (B : Finset Triple) (base flags : ↥B → Bool)
    (baseFit : Satisfies base (perfectCNF B)) (fit : Satisfies flags (perfectCNF B)) :
    DegreeTwoComponent B → Bool :=
  Quotient.lift (rowFlip base flags) (by
    intro x y path
    change DegreeTwoReach B x y at path
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (rowFlip_step baseFit fit edge))

def flagsOfDegreeTwoMode (B : Finset Triple) (base : ↥B → Bool)
    (mode : DegreeTwoComponent B → Bool) (t : ↥B) : Bool :=
  if mode (degreeTwoIndex B t) then !base t else base t

theorem flagsOfDegreeTwoMode_reconstruct (B : Finset Triple) (base flags : ↥B → Bool)
    (baseFit : Satisfies base (perfectCNF B)) (fit : Satisfies flags (perfectCNF B))
    (t : ↥B) : flagsOfDegreeTwoMode B base (degreeTwoMode B base flags baseFit fit) t = flags t := by
  change (if rowFlip base flags t then !base t else base t) = flags t
  unfold rowFlip
  cases base t <;> cases flags t <;> rfl

private noncomputable def degreeThreeFiberRows (B : Finset Triple) (l : ↥(degreeThreeLabels B)) :
    Fin 3 ≃ ↥(degreeFiber B l.val.1 l.val.2) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    exact mem_degreeThreeLabels.mp l.property)).symm

/-- An enumeration of the three distinct incident rows of a degree-three label. -/
noncomputable def degreeThreeLabelRows (B : Finset Triple) (l : ↥(degreeThreeLabels B)) :
    Fin 3 ↪ ↥B :=
  (degreeThreeFiberRows B l).toEmbedding.trans
    (boardEmbedding (fun _ ht => (mem_degreeFiber.mp ht).1))

theorem degreeThreeLabelRows_incident (B : Finset Triple) (l : ↥(degreeThreeLabels B)) (p : Fin 3) :
    (degreeThreeLabelRows B l p).val l.val.1 = l.val.2 :=
  (mem_degreeFiber.mp ((degreeThreeFiberRows B l) p).property).2

theorem mem_degreeThreeLabelRows (B : Finset Triple) (l : ↥(degreeThreeLabels B)) (t : ↥B) :
    (∃ p, degreeThreeLabelRows B l p = t) ↔ t.val l.val.1 = l.val.2 := by
  constructor
  · rintro ⟨p,rfl⟩
    exact degreeThreeLabelRows_incident B l p
  · intro coord
    let u : ↥(degreeFiber B l.val.1 l.val.2) :=
      ⟨t.val,mem_degreeFiber.mpr ⟨t.property,coord⟩⟩
    obtain ⟨p,eq⟩ := (degreeThreeFiberRows B l).surjective u
    refine ⟨p,Subtype.ext ?_⟩
    exact congrArg (fun t : ↥(degreeFiber B l.val.1 l.val.2) => t.val) eq

theorem degreeThreeLabelRows_select_unique (B : Finset Triple) (flags : ↥B → Bool)
    (fit : Satisfies flags (perfectCNF B)) (l : ↥(degreeThreeLabels B)) :
    ∃! p, flags (degreeThreeLabelRows B l p) = true := by
  have occurs : incident B l.val :=
    ⟨(degreeThreeLabelRows B l 0).val,(degreeThreeLabelRows B l 0).property,
      degreeThreeLabelRows_incident B l 0⟩
  obtain ⟨t,ht,unique⟩ := (perfect_iff_unique B flags).mp fit l.val.1 l.val.2 occurs
  obtain ⟨p,hp⟩ := (mem_degreeThreeLabelRows B l t).mpr ht.1
  refine ⟨p,?_,?_⟩
  · change flags (degreeThreeLabelRows B l p) = true
    rw [hp]
    exact ht.2
  · intro q hq
    apply (degreeThreeLabelRows B l).injective
    exact (unique _ ⟨degreeThreeLabelRows_incident B l q,hq⟩).trans hp.symm

/-- Every proper, nonempty set of degree-two components has a crossing degree-three label. -/
theorem exists_degreeThree_boundary (B : Finset Triple) (connected : BoardConnected B)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (S : Finset (DegreeTwoComponent B))
    (nonempty : S.Nonempty) (proper : S ≠ Finset.univ) :
    ∃ (l : ↥(degreeThreeLabels B)) (p q : Fin 3),
      degreeTwoIndex B (degreeThreeLabelRows B l p) ∈ S ∧
      degreeTwoIndex B (degreeThreeLabelRows B l q) ∉ S := by
  classical
  by_contra noBoundary
  have noCross (l : ↥(degreeThreeLabels B)) (p q : Fin 3)
      (hp : degreeTwoIndex B (degreeThreeLabelRows B l p) ∈ S) :
      degreeTwoIndex B (degreeThreeLabelRows B l q) ∈ S := by
    by_contra hq
    exact noBoundary ⟨l,p,q,hp,hq⟩
  obtain ⟨inside,hin⟩ := nonempty
  have outsideExists : ∃ c : DegreeTwoComponent B, c ∉ S := by
    by_contra! all
    exact proper (Finset.eq_univ_of_forall all)
  obtain ⟨outside,hout⟩ := outsideExists
  obtain ⟨x,rfl⟩ := degreeTwoIndex_surjective B inside
  obtain ⟨y,rfl⟩ := degreeTwoIndex_surjective B outside
  have propagate (a b : ↥B) (i : Fin 3) (same : a.val i = b.val i)
      (ha : degreeTwoIndex B a ∈ S) : degreeTwoIndex B b ∈ S := by
    by_cases equal : a.val = b.val
    · rwa [show b = a from Subtype.ext equal.symm]
    let j := a.val i
    have insideFiber : a.val ∈ degreeFiber B i j := mem_degreeFiber.mpr ⟨a.property,rfl⟩
    have outsideFiber : b.val ∈ degreeFiber B i j := mem_degreeFiber.mpr ⟨b.property,same.symm⟩
    have atLeastTwo := Finset.one_lt_card.mpr ⟨_,insideFiber,_,outsideFiber,equal⟩
    have atMostThree := degree i j
    by_cases two : (degreeFiber B i j).card = 2
    · have indexEq := (degreeTwoIndex_eq_iff B a b).mpr
        (Relation.ReflTransGen.single ⟨i,j,rfl,same.symm,two⟩)
      exact indexEq ▸ ha
    · have three : (degreeFiber B i j).card = 3 := by omega
      let l : ↥(degreeThreeLabels B) := ⟨(i,j),mem_degreeThreeLabels.mpr three⟩
      obtain ⟨p,hp⟩ := (mem_degreeThreeLabelRows B l a).mpr rfl
      obtain ⟨q,hq⟩ := (mem_degreeThreeLabelRows B l b).mpr same.symm
      exact hq ▸ noCross l p q (hp.symm ▸ ha)
  have walk {r : Triple} (path : RowReach B x.val r) :
      ∃ hr : r ∈ B, degreeTwoIndex B ⟨r,hr⟩ ∈ S := by
    induction path with
    | refl => exact ⟨x.property,hin⟩
    | tail _ step ih =>
      obtain ⟨_,memB,i,shared⟩ := step
      obtain ⟨memA,ha⟩ := ih
      exact ⟨memB,propagate ⟨_,memA⟩ ⟨_,memB⟩ i shared ha⟩
  obtain ⟨_,pathInside⟩ := walk (connected.2 x.val x.property y.val y.property)
  exact hout pathInside

end PEqualNP.ResolutionCover.ConnectedGap
