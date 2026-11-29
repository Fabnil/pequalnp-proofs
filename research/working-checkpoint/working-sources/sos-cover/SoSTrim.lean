import BalancedPerfectCoverResolution
import SoSMatching

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity (Clause Literal)
open PEqualNP.Search (SoSRefutable)
open PEqualNP.ResolutionCover.SoS
open MvPolynomial

-- The incidence and forbidden-unit identities follow the checked PCTrim proof.
private theorem sos_need_of_trim_incident {B : Finset Triple} {need : Label → Prop} {p : Label}
    (hit : incident (trimBoard B need) p) : need p := by
  obtain ⟨t,present,atLabel⟩ := hit
  rcases p with ⟨i,j⟩
  have needed := (mem_trimBoard.mp present).2 i
  change t i = j at atLabel
  rwa [← atLabel]

private theorem sos_removed_unit (B : Finset Triple) (need : Label → Prop) {t : ↥B}
    (removed : t.val ∉ trimBoard B need) : ({(t,false)} : Clause ↥B) ∈ boardCNF B need := by
  classical
  have bad : ¬ ∀ i, need (i,t.val i) :=
    fun all => removed (mem_trimBoard.mpr ⟨t.property,all⟩)
  obtain ⟨i,missing⟩ := not_forall.mp bad
  exact ⟨(i,t.val i),Or.inr (Or.inl ⟨missing,t,mem_matchingFiber.mpr rfl,rfl⟩)⟩

private theorem lift_sos_alo_eq_filter (B : Finset Triple) (need : Label → Prop) (p : Label) :
    liftClause B need ((matchingFiber (trimBoard B need) p).image (fun t => (t,true))) =
      ((matchingFiber B p).image (fun t => (t,true))).filter (fun l => l.1.val ∈ trimBoard B need) := by
  apply Finset.ext
  intro l
  change l ∈ ((matchingFiber (trimBoard B need) p).image (fun t => (t,true))).map (embedLiteral B need) ↔ _
  constructor
  · intro hl
    obtain ⟨l₀,mem,rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨t,atLabel,rfl⟩ := Finset.mem_image.mp mem
    have hit : t.val p.1 = p.2 := (mem_matchingFiber (p := p) (t := t)).mp atLabel
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨embedRow B need t,mem_matchingFiber.mpr hit,rfl⟩,t.property⟩
  · intro hl
    obtain ⟨mem,kept⟩ := Finset.mem_filter.mp hl
    obtain ⟨t,atLabel,rfl⟩ := Finset.mem_image.mp mem
    let t₀ : ↥(trimBoard B need) := ⟨t.val,kept⟩
    have same : embedRow B need t₀ = t := Subtype.ext rfl
    have hit : t.val p.1 = p.2 := (mem_matchingFiber (p := p) (t := t)).mp atLabel
    exact Finset.mem_map.mpr ⟨(t₀,true),Finset.mem_image.mpr
      ⟨t₀,mem_matchingFiber.mpr hit,rfl⟩,Prod.ext same rfl⟩

private theorem complementary_factors {V : Type} (v : V) :
    factor false v + factor true v = (1 : MvPolynomial V ℝ) := by
  have half : (C (1/2 : ℝ) : MvPolynomial V ℝ) + C (1/2 : ℝ) = 1 := by
    rw [← map_add]
    norm_num
  simp only [factor, show sign false = 1 from rfl, show sign true = -1 from rfl,
    map_one, map_neg]
  calc
    _ = (C (1/2 : ℝ) : MvPolynomial V ℝ) + C (1/2 : ℝ) := by ring
    _ = 1 := half

private theorem sos_clause_axiom {V : Type} {F : Set (Clause V)} {A : Clause V} {W : Nat}
    (ax : A ∈ F) (width : A.card ≤ W) :
    clausePoly A ∈ eqSpan (signCNF F) W :=
  axiom_mem_eqSpan (Or.inr ⟨A,ax,rfl⟩) ((clause_degree_eq A).le.trans width)

private theorem sos_filter_positive {V : Type} [DecidableEq V]
    {P : Set (MvPolynomial V ℝ)} {W : Nat}
    (keep : Literal V → Prop) [DecidablePred keep] (A : Clause V) (width : A.card ≤ W)
    (given : clausePoly A ∈ eqSpan P W)
    (units : ∀ l ∈ A, ¬ keep l → l.2 = true ∧ factor true l.1 ∈ eqSpan P 1) :
    clausePoly (A.filter keep) ∈ eqSpan P W := by
  classical
  by_cases all : ∀ l ∈ A, keep l
  · rwa [Finset.filter_eq_self.mpr all]
  obtain ⟨l,failure⟩ := not_forall.mp all
  obtain ⟨present,removed⟩ := not_imp.mp failure
  obtain ⟨positive,unit⟩ := units l present removed
  let R := A.erase l
  have shrinks : R.card < A.card := Finset.card_erase_lt_of_mem present
  have cost : 1 + (clausePoly R).totalDegree ≤ W := by
    rw [clause_degree_eq]
    omega
  have correction : clausePoly R * factor true l.1 ∈ eqSpan P W :=
    eqSpan_mono subset_rfl cost (mul_mem_eqSpan unit (clausePoly R))
  have splitFactor : clausePoly A = factor false l.1 * clausePoly R := by
    calc
      clausePoly A = clausePoly (insert l R) :=
        congrArg clausePoly (Finset.insert_erase present).symm
      _ = _ := by
        unfold clausePoly
        have fresh : l ∉ R := Finset.notMem_erase _ _
        rw [Finset.prod_insert fresh, positive]
        simp only [Bool.not_true]
  have sum := Submodule.add_mem _ given correction
  rw [splitFactor] at sum
  have cancel : factor false l.1 * clausePoly R + clausePoly R * factor true l.1 =
      clausePoly R := by
    rw [mul_comm (clausePoly R) (factor true l.1), ← add_mul, complementary_factors, one_mul]
  rw [cancel] at sum
  have same : R.filter keep = A.filter keep := by
    ext u
    simp only [R,Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,
      fun h => ⟨⟨fun eq => removed (eq ▸ h.2),h.1⟩,h.2⟩⟩
  rw [← same]
  exact sos_filter_positive keep R (shrinks.le.trans width) sum
    (fun u member => units u (Finset.mem_of_mem_erase member))
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem present

private theorem sos_alo (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3) (p : Label) (needed : need p) :
    clausePoly (liftClause B need ((matchingFiber (trimBoard B need) p).image (fun t => (t,true)))) ∈
      eqSpan (signCNF (boardCNF B need)) 3 := by
  let A := (matchingFiber B p).image (fun t => (t,true))
  have ax : A ∈ boardCNF B need := ⟨p,Or.inl ⟨needed,rfl⟩⟩
  rw [lift_sos_alo_eq_filter]
  apply sos_filter_positive _ A (width3 A ax) (sos_clause_axiom ax (width3 A ax))
  intro l member dropped
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp member
  refine ⟨rfl,?_⟩
  have unit := sos_clause_axiom (sos_removed_unit B need (t := t) dropped)
    (W := 1) (by simp)
  simpa [clausePoly] using unit

/-- Absence of a total-degree-four sum-of-squares refutation forces every required label to
occur in at least one retained triple. -/
theorem trim_required_iff_of_sos (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3)
    (noDegree2 : ¬ SoSRefutable (signCNF (boardCNF B need)) 2) (p : Label) :
    incident (trimBoard B need) p ↔ need p := by
  classical
  refine ⟨sos_need_of_trim_incident,fun needed => ?_⟩
  by_contra missing
  have empty : matchingFiber (trimBoard B need) p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t member
    exact missing ⟨t.val,t.property,mem_matchingFiber.mp member⟩
  have derived := sos_alo B need width3 p needed
  rw [empty] at derived
  let P := signCNF (boardCNF B need)
  have one : (1 : MvPolynomial ↥B ℝ) ∈ eqSpan P 3 := by
    simpa [liftClause,clausePoly] using derived
  have enlarged : (1 : MvPolynomial ↥B ℝ) ∈ eqSpan P (2*2) :=
    eqSpan_mono subset_rfl (by decide : (3 : Nat) ≤ 2*2) one
  exact noDegree2 ⟨-1,Submodule.neg_mem _ enlarged,0,AddSubmonoid.zero_mem _,by simp⟩

/-- Renamings of trimmed clause axioms have equation certificates of total degree at most three. -/
theorem trim_axiom_sos (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3) (C : Clause ↥(trimBoard B need))
    (ax : C ∈ perfectCNF (trimBoard B need)) :
    clausePoly (liftClause B need C) ∈ eqSpan (signCNF (boardCNF B need)) 3 := by
  obtain ⟨p,clause⟩ := ax
  rcases clause with required | banned | conflict
  · obtain ⟨needed,rfl⟩ := required
    exact sos_alo B need width3 p (sos_need_of_trim_incident needed)
  · obtain ⟨notIncident,t,member,_⟩ := banned
    exact (notIncident ⟨t.val,t.property,mem_matchingFiber.mp member⟩).elim
  · obtain ⟨t,inT,u,inU,different,rfl⟩ := conflict
    have hitT : t.val p.1 = p.2 := (mem_matchingFiber (p := p) (t := t)).mp inT
    have hitU : u.val p.1 = p.2 := (mem_matchingFiber (p := p) (t := u)).mp inU
    have original : ({(embedRow B need t,false),(embedRow B need u,false)} : Clause ↥B) ∈
        boardCNF B need :=
      ⟨p,Or.inr (Or.inr ⟨embedRow B need t,mem_matchingFiber.mpr hitT,
        embedRow B need u,mem_matchingFiber.mpr hitU,
        fun e => different ((embedRow B need).injective e),rfl⟩)⟩
    simpa [liftClause] using sos_clause_axiom original (width3 _ original)

private theorem perfect_axiom_nonempty (B : Finset Triple) {C : Clause ↥B}
    (ax : C ∈ perfectCNF B) : C.Nonempty := by
  obtain ⟨p,clause⟩ := ax
  rcases clause with ⟨required,rfl⟩ | ⟨_,t,_,rfl⟩ | ⟨t,_,u,_,_,rfl⟩
  · obtain ⟨t,member,hit⟩ := required
    exact ⟨(⟨t,member⟩,true),Finset.mem_image.mpr
      ⟨⟨t,member⟩,mem_matchingFiber.mpr hit,rfl⟩⟩
  · exact ⟨(t,false),Finset.mem_singleton_self _⟩
  · exact ⟨(t,false),Finset.mem_insert_self _ _⟩

private theorem sos_bind_liftClause (B : Finset Triple) (need : Label → Prop)
    (C : Clause ↥(trimBoard B need)) :
    bind₁ (fun r => X (embedRow B need r)) (clausePoly C) = clausePoly (liftClause B need C) := by
  unfold clausePoly liftClause
  rw [map_prod,Finset.prod_map]
  refine Finset.prod_congr rfl ?_
  rintro ⟨r,b⟩ _
  simp [factor]

/-- An SoS refutation of the trimmed board replays with half degree at most `D+1`. -/
theorem lift_trim_sos_refutation (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3) (D : Nat)
    (proof : SoSRefutable (signCNF (perfectCNF (trimBoard B need))) D) :
    SoSRefutable (signCNF (boardCNF B need)) (D + 1) := by
  let φ : ↥(trimBoard B need) → MvPolynomial ↥B ℝ := fun r => X (embedRow B need r)
  have degree (r : ↥(trimBoard B need)) : (φ r).totalDegree ≤ 1 := by simp [φ]
  refine replay (d := 1) (slack := 2) φ degree (by omega) ?_ proof
  rintro _ (⟨r,rfl⟩ | ⟨C,ax,rfl⟩)
  · have renamed : bind₁ φ (signAx r) ∈ signCNF (boardCNF B need) :=
      Or.inl ⟨embedRow B need r,by simp [φ,signAx]⟩
    exact axiom_mem_eqSpan renamed ((totalDegree_substitute_le φ degree _).trans (by omega))
  · have nonempty : 0 < C.card := Finset.card_pos.mpr (perfect_axiom_nonempty _ ax)
    change bind₁ (fun r => X (embedRow B need r)) (clausePoly C) ∈ _
    rw [sos_bind_liftClause]
    apply eqSpan_mono subset_rfl ?_ (trim_axiom_sos B need width3 C ax)
    rw [clause_degree_eq]
    omega

end PEqualNP.ResolutionCover.PerfectCover
