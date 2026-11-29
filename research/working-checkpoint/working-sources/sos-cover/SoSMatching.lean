import SoSCNF
import BalancedPerfectCoverResolution

namespace PEqualNP.ResolutionCover.PerfectCover

open MvPolynomial
open PEqualNP.ProofComplexity (Clause ClauseSat Satisfies Satisfiable)
open PEqualNP.Search (SoSRefutable)
open PEqualNP.ResolutionCover.SoS
open scoped BigOperators

/-- The rows containing the given vertex, viewed as variables of the matching system. -/
def matchingFiber (B : Finset Triple) (p : Label) : Finset ↥B :=
  Finset.univ.filter (fun t : ↥B => t.val p.1 = p.2)

@[simp] theorem mem_matchingFiber {B : Finset Triple} {p : Label} {t : ↥B} :
    t ∈ matchingFiber B p ↔ t.val p.1 = p.2 := by
  simp [matchingFiber]

private theorem matchingFiber_card (B : Finset Triple) (p : Label) :
    (matchingFiber B p).card = (degreeFiber B p.1 p.2).card := by
  have image : (matchingFiber B p).image Subtype.val = degreeFiber B p.1 p.2 := by
    ext t
    rw [Finset.mem_image,mem_degreeFiber]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,mem_matchingFiber.mp hu⟩
    · rintro ⟨ht,hit⟩
      exact ⟨⟨t,ht⟩,mem_matchingFiber.mpr hit,rfl⟩
  rw [← image,Finset.card_image_of_injective _ Subtype.val_injective]

private theorem matchingFiber_nonempty (B : Finset Triple) (p : Label) :
    (matchingFiber B p).Nonempty ↔ incident B p := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t.val,t.property,mem_matchingFiber.mp ht⟩
  · rintro ⟨t,ht,label⟩
    exact ⟨⟨t,ht⟩,mem_matchingFiber.mpr label⟩

/-- The linear equation that exactly one row through the vertex is selected. -/
noncomputable def matchingAxiom (B : Finset Triple) (p : Label) : MvPolynomial ↥B ℝ :=
  (∑ t ∈ matchingFiber B p, factor true t) - 1

/-- The natural perfect-matching equations in sign variables. -/
noncomputable def matchingSystem (B : Finset Triple) : Set (MvPolynomial ↥B ℝ) :=
  {a | ∃ t : ↥B, a = signAx t} ∪ {a | ∃ p, incident B p ∧ a = matchingAxiom B p}

private theorem count_degree {V : Type} (rows : Finset V) :
    ((∑ t ∈ rows, factor true t) - 1).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  exact totalDegree_finsetSum_le (fun t _ => factor_degree true t)

private theorem eval_count {V : Type} (rows : Finset V) (b : V → Bool) :
    eval (fun t => sign (b t)) (∑ t ∈ rows, factor true t) =
      ((rows.filter (fun t => b t = true)).card : ℝ) := by
  simp only [map_sum,eval_factor]
  calc
    _ = ∑ t ∈ rows, (if b t = true then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      cases b t <;> rfl
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem eval_matchingAxiom (B : Finset Triple) (p : Label) (b : ↥B → Bool) :
    eval (fun t => sign (b t)) (matchingAxiom B p) =
      ((matchingFiber B p).filter (fun t => b t = true)).card - (1 : ℝ) := by
  unfold matchingAxiom
  rw [map_sub,eval_count,map_one]

theorem matchingAxiom_degree (B : Finset Triple) (p : Label) (hp : incident B p) :
    (matchingAxiom B p).totalDegree = 1 := by
  have upper : (matchingAxiom B p).totalDegree ≤ 1 := count_degree _
  by_contra different
  have hzero : (matchingAxiom B p).totalDegree = 0 := by omega
  have const := totalDegree_eq_zero_iff_eq_C.mp hzero
  have both : eval (fun _ : ↥B => sign true) (matchingAxiom B p) =
      eval (fun _ : ↥B => sign false) (matchingAxiom B p) := by
    conv_lhs => rw [const,eval_C]
    conv_rhs => rw [const,eval_C]
  have positive : 0 < (matchingFiber B p).card :=
    Finset.card_pos.mpr ((matchingFiber_nonempty B p).mpr hp)
  simp [eval_matchingAxiom] at both
  simp [both] at positive

private theorem fiberClause_scope {V : Type} [DecidableEq V] {R : Finset V} {needed : Prop}
    {A : Clause V} (ax : A ∈ fiberClauses R needed) : A.image Prod.fst ⊆ R := by
  intro t ht
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ht
  rcases ax with ⟨_,rfl⟩ | ⟨_,u,hu,rfl⟩ | ⟨u,hu,v,hv,_,rfl⟩
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hl
    exact hu
  · simpa only [Finset.mem_singleton.mp hl] using hu
  · rcases Finset.mem_insert.mp hl with rfl | one
    · exact hu
    · rw [Finset.mem_singleton.mp one]
      exact hv

private theorem matchingAxiom_span (B : Finset Triple) (p : Label) (hp : incident B p)
    (cap : (matchingFiber B p).card ≤ 3) :
    matchingAxiom B p ∈ eqSpan (signCNF (perfectCNF B)) 3 := by
  classical
  let R := matchingFiber B p
  let a : MvPolynomial ↥R ℝ := (∑ t : ↥R, factor true t) - 1
  have renamed : rename (Subtype.val : ↥R → ↥B) a = matchingAxiom B p := by
    calc
      rename _ a = (∑ t : ↥R, factor true t.val) - 1 := by simp [a,factor]
      _ = matchingAxiom B p :=
        congrArg (fun h : MvPolynomial ↥B ℝ => h-1) (Finset.sum_coe_sort R (factor true))
  have width : a.totalDegree ≤ 1 := count_degree Finset.univ
  have localCert := local_entailment (perfectCNF B) R a (by
    intro bits nonzero
    let x (t : ↥B) := if ht : t ∈ R then bits ⟨t,ht⟩ else false
    have agree (t : ↥R) : x t.val = bits t := by simp [x,t.property]
    have args : (fun t => sign (x t)) ∘ (Subtype.val : ↥R → ↥B) = fun t => sign (bits t) := by
      funext t
      simp [agree t]
    have evalSame : eval (fun t => sign (x t)) (matchingAxiom B p) =
        eval (fun t => sign (bits t)) a := by
      rw [← renamed,eval_rename,args]
    have fails : ∃ C ∈ fiberClauses R (incident B p), ¬ ClauseSat x C := by
      by_contra none
      have good : Satisfies x (fiberClauses R (incident B p)) := by
        intro C mem
        by_contra missed
        exact none ⟨C,mem,missed⟩
      have count := (satisfies_fiber_iff x R (incident B p)).mp good
      rw [ite_eq_left hp] at count
      apply nonzero
      rw [← evalSame,eval_matchingAxiom,show matchingFiber B p = R from rfl,count]
      norm_num
    obtain ⟨C,mem,falsifies⟩ := fails
    have source : C ∈ perfectCNF B := ⟨p,mem⟩
    exact PCLocal.falsifies_on_scope source (fiberClause_scope mem) agree falsifies)
  rw [renamed] at localCert
  exact eqSpan_mono Set.Subset.rfl (max_le (width.trans (by decide)) cap) localCert

/-- Every refutation of the natural matching equations replays in the clause encoding with
one additional half-degree. -/
theorem lift_matching_sos_refutation (B : Finset Triple) (D : Nat)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (proof : SoSRefutable (matchingSystem B) D) : SoSRefutable (signCNF (perfectCNF B)) (D+1) := by
  refine replay (d := 1) (slack := 2) (fun t : ↥B => X t) (by simp) (by omega) ?_ proof
  intro a ax
  simp only [bind₁_X_left,AlgHom.id_apply,Nat.one_mul]
  rcases ax with ⟨t,rfl⟩ | ⟨p,hp,rfl⟩
  · exact axiom_mem_eqSpan (Or.inl ⟨t,rfl⟩) (by omega)
  · rw [matchingAxiom_degree B p hp]
    exact matchingAxiom_span B p hp ((matchingFiber_card B p).trans_le (degree p.1 p.2))

/-- A real common zero of the natural equations is exactly a satisfying row selection. -/
theorem matchingSystem_common_zero_iff (B : Finset Triple) :
    (∃ x : ↥B → ℝ, ∀ a ∈ matchingSystem B, eval x a = 0) ↔ Satisfiable (perfectCNF B) := by
  classical
  constructor
  · rintro ⟨x,zero⟩
    let b (t : ↥B) := decide (x t = -1)
    have signs : (fun t => sign (b t)) = x := by
      funext t
      have sq := zero (signAx t) (Or.inl ⟨t,rfl⟩)
      simp only [signAx,map_sub,map_mul,eval_X,map_one] at sq
      have split : (x t-1)*(x t+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp split with left | right
      · have ht : x t = 1 := sub_eq_zero.mp left
        norm_num [b,sign,ht]
      · have ht : x t = -1 := by linarith
        norm_num [b,sign,ht]
    refine ⟨b,?_⟩
    change Satisfies b (coverCNF (matchingFiber B) (incident B))
    apply (satisfies_cover_iff b (matchingFiber B) (incident B)).mpr
    intro p
    by_cases hp : incident B p
    · have calcEq := zero (matchingAxiom B p) (Or.inr ⟨p,hp,rfl⟩)
      rw [← signs,eval_matchingAxiom,sub_eq_zero] at calcEq
      rw [ite_eq_left hp]
      exact_mod_cast calcEq
    · have empty : matchingFiber B p = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun t ht => hp ⟨t.val,t.property,mem_matchingFiber.mp ht⟩
      simp [empty,hp]
  · rintro ⟨b,sat⟩
    change Satisfies b (coverCNF (matchingFiber B) (incident B)) at sat
    have counts := (satisfies_cover_iff b (matchingFiber B) (incident B)).mp sat
    refine ⟨fun t => sign (b t),?_⟩
    rintro a (⟨t,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact eval_signAx b t
    · rw [eval_matchingAxiom,counts p,ite_eq_left hp]
      norm_num

end PEqualNP.ResolutionCover.PerfectCover
