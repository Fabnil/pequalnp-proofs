import TrimAxioms
import PEqualNP.ProofComplexity.Helpers.PCToolkit

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.ProofComplexity.Helpers
  (pcDerivable_mono pcDerivable_mul_left pcDerivable_replay totalDegree_bind₁_le)
open MvPolynomial

private theorem clause_degree {V : Type} (C : Clause V) : (clausePoly C).totalDegree ≤ C.card := by
  unfold clausePoly
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ C, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro l _
      split
      · exact (totalDegree_add _ _).trans (by rw [totalDegree_one, totalDegree_X]; decide)
      · rw [totalDegree_X]
    _ = _ := by simp

private theorem clause_axiom {V : Type} {F : Set (Clause V)} {D : Nat} {C : Clause V}
    (mem : C ∈ F) (width : C.card ≤ D) : PCDerivable (cnfSystem F) D (clausePoly C) :=
  .ax (Or.inr ⟨C,mem,rfl⟩) ((clause_degree C).trans width)

private theorem twice_zero {V : Type} : (2 : MvPolynomial V (ZMod 2)) = 0 := by
  rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

/-- A unit setting a variable to zero removes its positive literal without raising degree. -/
private theorem filter_positive {V : Type} [DecidableEq V] {F : Set (Clause V)} {D : Nat}
    (keep : Literal V → Prop) [DecidablePred keep] (A : Clause V) (width : A.card ≤ D)
    (given : PCDerivable (cnfSystem F) D (clausePoly A))
    (units : ∀ l ∈ A, ¬ keep l → l.2 = true ∧ PCDerivable (cnfSystem F) D (X l.1)) :
    PCDerivable (cnfSystem F) D (clausePoly (A.filter keep)) := by
  classical
  by_cases all : ∀ l ∈ A, keep l
  · rwa [Finset.filter_eq_self.mpr all]
  obtain ⟨l,failure⟩ := not_forall.mp all
  obtain ⟨present,removed⟩ := not_imp.mp failure
  obtain ⟨positive,unit⟩ := units l present removed
  let R := A.erase l
  have shrinks : R.card < A.card := Finset.card_erase_lt_of_mem present
  have cost : (clausePoly R).totalDegree + (X l.1 : MvPolynomial V (ZMod 2)).totalDegree ≤ D := by
    rw [totalDegree_X]
    exact (Nat.add_le_add_right (clause_degree R) 1).trans (by omega)
  have correction := pcDerivable_mul_left unit (clausePoly R)
  rw [max_eq_left cost] at correction
  have factor : clausePoly A = (1+X l.1)*clausePoly R := by
    calc
      clausePoly A = clausePoly (insert l R) := congrArg clausePoly (Finset.insert_erase present).symm
      _ = _ := by
        unfold clausePoly
        rw [Finset.prod_insert (Finset.notMem_erase _ _), ite_eq_left positive]
  have sum := PCDerivable.add given correction
  rw [factor] at sum
  have cancel : (1+X l.1)*clausePoly R + clausePoly R*X l.1 = clausePoly R := by
    rw [add_mul, one_mul, mul_comm (clausePoly R) (X l.1), add_assoc,
      ← two_mul, twice_zero, zero_mul, add_zero]
  rw [cancel] at sum
  have same : R.filter keep = A.filter keep := by
    ext u
    simp only [R, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun eq => removed (eq ▸ h.2),h.1⟩,h.2⟩⟩
  rw [← same]
  exact filter_positive keep R (shrinks.le.trans width) sum
    (fun u member => units u (Finset.mem_of_mem_erase member))
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem present

private def pcFiber (B : Finset Triple) (p : Label) : Finset ↥B :=
  Finset.univ.filter (fun t : ↥B => t.val p.1 = p.2)

private theorem mem_pcFiber {B : Finset Triple} {p : Label} {t : ↥B} :
    t ∈ pcFiber B p ↔ t.val p.1 = p.2 := by simp [pcFiber]

private theorem need_of_trim_incident {B : Finset Triple} {need : Label → Prop} {p : Label}
    (hit : incident (trimBoard B need) p) : need p := by
  obtain ⟨t,present,atLabel⟩ := hit
  rcases p with ⟨i,j⟩
  have needed := (mem_trimBoard.mp present).2 i
  change t i = j at atLabel
  rwa [← atLabel]

private theorem pc_removed_unit (B : Finset Triple) (need : Label → Prop) {t : ↥B}
    (removed : t.val ∉ trimBoard B need) : ({(t,false)} : Clause ↥B) ∈ boardCNF B need := by
  classical
  have bad : ¬ ∀ i, need (i,t.val i) :=
    fun all => removed (mem_trimBoard.mpr ⟨t.property,all⟩)
  obtain ⟨i,missing⟩ := not_forall.mp bad
  exact ⟨(i,t.val i),Or.inr (Or.inl ⟨missing,t,mem_pcFiber.mpr rfl,rfl⟩)⟩

private theorem lift_pc_alo_eq_filter (B : Finset Triple) (need : Label → Prop) (p : Label) :
    liftClause B need ((pcFiber (trimBoard B need) p).image (fun t => (t,true))) =
      ((pcFiber B p).image (fun t => (t,true))).filter (fun l => l.1.val ∈ trimBoard B need) := by
  apply Finset.ext
  intro l
  change l ∈ ((pcFiber (trimBoard B need) p).image (fun t => (t,true))).map (embedLiteral B need) ↔ _
  constructor
  · intro hl
    obtain ⟨l₀,mem,rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨t,atLabel,rfl⟩ := Finset.mem_image.mp mem
    have hit : t.val p.1 = p.2 := (mem_pcFiber (p := p) (t := t)).mp atLabel
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨embedRow B need t,mem_pcFiber.mpr hit,rfl⟩,t.property⟩
  · intro hl
    obtain ⟨mem,kept⟩ := Finset.mem_filter.mp hl
    obtain ⟨t,atLabel,rfl⟩ := Finset.mem_image.mp mem
    let t₀ : ↥(trimBoard B need) := ⟨t.val,kept⟩
    have same : embedRow B need t₀ = t := Subtype.ext rfl
    have hit : t.val p.1 = p.2 := (mem_pcFiber (p := p) (t := t)).mp atLabel
    exact Finset.mem_map.mpr ⟨(t₀,true),Finset.mem_image.mpr
      ⟨t₀,mem_pcFiber.mpr hit,rfl⟩,Prod.ext same rfl⟩

private theorem pc_alo (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3) (p : Label) (needed : need p) :
    PCDerivable (cnfSystem (boardCNF B need)) 3
      (clausePoly (liftClause B need ((pcFiber (trimBoard B need) p).image (fun t => (t,true))))) := by
  let A := (pcFiber B p).image (fun t => (t,true))
  have ax : A ∈ boardCNF B need := ⟨p,Or.inl ⟨needed,rfl⟩⟩
  rw [lift_pc_alo_eq_filter]
  apply filter_positive _ A (width3 A ax) (clause_axiom ax (width3 A ax))
  intro l member dropped
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp member
  refine ⟨rfl,?_⟩
  have axUnit := pc_removed_unit B need (t := t) dropped
  simpa [clausePoly] using clause_axiom axUnit (width3 _ axUnit)

/-- A degree-three PC lower bound ensures every required label survives trimming. -/
theorem trim_required_iff_of_pc (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3)
    (noDegree3 : ¬ PCRefutable (cnfSystem (boardCNF B need)) 3) (p : Label) :
    incident (trimBoard B need) p ↔ need p := by
  classical
  refine ⟨need_of_trim_incident,fun needed => ?_⟩
  by_contra missing
  have empty : pcFiber (trimBoard B need) p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t member
    exact missing ⟨t.val,t.property,mem_pcFiber.mp member⟩
  have derived := pc_alo B need width3 p needed
  rw [empty] at derived
  exact noDegree3 (by simpa [PCRefutable,liftClause,clausePoly] using derived)

/-- Renamed clause axioms of the trimmed perfect board are derivable in degree three. -/
theorem trim_axiom_pc (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3) (C : Clause ↥(trimBoard B need))
    (ax : C ∈ perfectCNF (trimBoard B need)) :
    PCDerivable (cnfSystem (boardCNF B need)) 3 (clausePoly (liftClause B need C)) := by
  obtain ⟨p,clause⟩ := ax
  rcases clause with required | banned | conflict
  · obtain ⟨needed,rfl⟩ := required
    exact pc_alo B need width3 p (need_of_trim_incident needed)
  · obtain ⟨notIncident,t,member,_⟩ := banned
    exact (notIncident ⟨t.val,t.property,mem_pcFiber.mp member⟩).elim
  · obtain ⟨t,inT,u,inU,different,rfl⟩ := conflict
    have hitT : t.val p.1 = p.2 := (mem_pcFiber (p := p) (t := t)).mp inT
    have hitU : u.val p.1 = p.2 := (mem_pcFiber (p := p) (t := u)).mp inU
    have original : ({(embedRow B need t,false),(embedRow B need u,false)} : Clause ↥B) ∈
        boardCNF B need :=
      ⟨p,Or.inr (Or.inr ⟨embedRow B need t,mem_pcFiber.mpr hitT,
        embedRow B need u,mem_pcFiber.mpr hitU,
        fun e => different ((embedRow B need).injective e),rfl⟩)⟩
    simpa [liftClause] using clause_axiom original (width3 _ original)

private theorem bind_liftClause (B : Finset Triple) (need : Label → Prop)
    (C : Clause ↥(trimBoard B need)) :
    bind₁ (fun r => X (embedRow B need r)) (clausePoly C) = clausePoly (liftClause B need C) := by
  unfold clausePoly liftClause
  rw [map_prod,Finset.prod_map]
  refine Finset.prod_congr rfl ?_
  rintro ⟨r,b⟩ _
  cases b <;> simp [bind₁_X_right]

/-- A refutation of the trimmed board replays with degree at most `max D 3`. -/
theorem lift_trim_pc_refutation (B : Finset Triple) (need : Label → Prop)
    (width3 : ∀ C ∈ boardCNF B need, C.card ≤ 3) (D : Nat)
    (proof : PCRefutable (cnfSystem (perfectCNF (trimBoard B need))) D) :
    PCRefutable (cnfSystem (boardCNF B need)) (max D 3) := by
  let H := cnfSystem (perfectCNF (trimBoard B need))
  let G := cnfSystem (boardCNF B need)
  let cap := max D 3
  let φ : ↥(trimBoard B need) → MvPolynomial ↥B (ZMod 2) := fun r => X (embedRow B need r)
  have rename_degree (r : ↥(trimBoard B need)) : (φ r).totalDegree ≤ 1 := by simp [φ]
  have source : PCDerivable H cap 1 := pcDerivable_mono proof (le_max_left D 3) subset_rfl
  have axioms : ∀ a ∈ H, a.totalDegree ≤ cap →
      PCDerivable G (1 * cap + 0) (1 * bind₁ φ a) := by
    intro a mem deg
    simp only [one_mul,Nat.add_zero]
    rcases mem with ⟨r,rfl⟩ | ⟨C,inC,rfl⟩
    · refine .ax (Or.inl ⟨embedRow B need r,by simp [φ]⟩) ?_
      exact (totalDegree_bind₁_le φ rename_degree _).trans (by simpa using deg)
    · change PCDerivable G cap (bind₁ (fun r => X (embedRow B need r)) (clausePoly C))
      rw [bind_liftClause]
      exact pcDerivable_mono (trim_axiom_pc B need width3 C inC) (le_max_right D 3) subset_rfl
  have replay := pcDerivable_replay (T := 1) (D := cap) (s := 0) φ rename_degree 1 (by simp) axioms source
  change PCDerivable G cap 1
  simpa only [Nat.one_mul,Nat.add_zero,map_one,one_mul] using replay

end PEqualNP.ResolutionCover.PerfectCover
