import SoSCNF

namespace PEqualNP.ResolutionCover.LocalEncoding

open MvPolynomial PEqualNP.ProofComplexity
open PEqualNP.Search (SoSRefutable)

private noncomputable def truthPolynomial {V : Type} [Fintype V] (f : (V → Bool) → Bool) :
    MvPolynomial V ℝ := by
  classical
  exact ∑ b : V → Bool, C (SoS.sign (f b)) * SoS.indicator b

private theorem truthPolynomial_degree {V : Type} [Fintype V] (f : (V → Bool) → Bool) :
    (truthPolynomial f).totalDegree ≤ Fintype.card V := by
  classical
  unfold truthPolynomial
  refine totalDegree_finsetSum_le fun b _ => ?_
  exact (totalDegree_mul _ _).trans (by simpa using SoS.indicator_degree b)

private theorem eval_truthPolynomial {V : Type} [Fintype V] (f : (V → Bool) → Bool)
    (x : V → Bool) : eval (fun i => SoS.sign (x i)) (truthPolynomial f) = SoS.sign (f x) := by
  classical
  rw [truthPolynomial, map_sum, Finset.sum_eq_single x]
  · simp [SoS.eval_indicator]
  · intro b _ hne
    simp [SoS.eval_indicator,hne]
  · simp

variable {U V : Type} [DecidableEq U]
variable {F : Set (Clause U)} {G : Set (Clause V)} {d a : Nat}

private def extend {S : Finset U} (b : ↥S → Bool) (u : U) : Bool :=
  if h : u ∈ S then b ⟨u,h⟩ else false

@[simp] private theorem extend_val {S : Finset U} (x : ↥S → Bool) (u : ↥S) :
    extend x u.val = x u := by simp [extend, u.property]

private noncomputable def coordinate (E : LocalEncoding F G d a) (j : V) :
    MvPolynomial ↥(E.support j) ℝ := truthPolynomial (fun b => E.assign (extend b) j)

private noncomputable def realSubstitution (E : LocalEncoding F G d a) (j : V) :
    MvPolynomial U ℝ := rename Subtype.val (E.coordinate j)

private theorem coordinate_degree (E : LocalEncoding F G d a) (j : V) :
    (E.coordinate j).totalDegree ≤ d :=
  (truthPolynomial_degree _).trans (by simpa using E.bounded j)

private theorem realSubstitution_degree (E : LocalEncoding F G d a) (j : V) :
    (E.realSubstitution j).totalDegree ≤ d :=
  (totalDegree_rename_le _ _).trans (E.coordinate_degree j)

private theorem eval_realSubstitution (E : LocalEncoding F G d a) (j : V) (x : U → Bool) :
    eval (fun i => SoS.sign (x i)) (E.realSubstitution j) = SoS.sign (E.assign x j) := by
  rw [realSubstitution, eval_rename]
  change eval (fun i : ↥(E.support j) => SoS.sign (x i.val)) (E.coordinate j) = _
  rw [coordinate, eval_truthPolynomial]
  congr 1
  apply E.depends j
  intro i hi
  have present : i ∈ E.support j := hi
  simp [extend, present]

private noncomputable def inScope (E : LocalEncoding F G d a) (S : Finset U) (j : V) :
    MvPolynomial ↥S ℝ := by
  classical
  exact if h : E.support j ⊆ S then
    rename (fun i : ↥(E.support j) => ⟨i.val, h i.property⟩) (E.coordinate j)
  else 0

private theorem inScope_degree (E : LocalEncoding F G d a) (S : Finset U) (j : V) :
    (E.inScope S j).totalDegree ≤ d := by
  unfold inScope
  split
  · exact (totalDegree_rename_le _ _).trans (E.coordinate_degree j)
  · simp

private theorem rename_inScope (E : LocalEncoding F G d a) {S : Finset U} {j : V}
    (h : E.support j ⊆ S) :
    rename Subtype.val (E.inScope S j) = E.realSubstitution j := by
  rw [inScope, dite_eq_left h, rename_rename]
  rfl

private theorem substitute_signAxiom (E : LocalEncoding F G d a) (j : V) :
    bind₁ E.realSubstitution (SoS.signAx j) ∈ SoS.eqSpan (SoS.signCNF F) (d*2) := by
  classical
  let p := E.coordinate j*E.coordinate j-1
  have deg : p.totalDegree ≤ d*2 := by
    apply (totalDegree_sub _ _).trans
    have h := E.coordinate_degree j
    refine max_le ((totalDegree_mul _ _).trans (by omega)) (by simp)
  have cert := SoS.local_entailment F (E.support j) p (by
    intro b h
    exfalso
    apply h
    dsimp only [p]
    simp only [map_mul, map_sub, map_one, coordinate, eval_truthPolynomial]
    cases E.assign (extend b) j <;> norm_num [SoS.sign])
  have bound : max p.totalDegree (E.support j).card ≤ d*2 := by
    have h := E.bounded j
    omega
  have cert' := SoS.eqSpan_mono Set.Subset.rfl bound cert
  simpa only [p, SoS.signAx, map_sub, map_mul, map_one, bind₁_X_right, realSubstitution] using cert'

private theorem eval_substituted_clause (E : LocalEncoding F G d a) (x : U → Bool)
    {C₀ : Clause V} (hC : ClauseSat (E.assign x) C₀) :
    eval (fun i => SoS.sign (x i)) (bind₁ E.realSubstitution (SoS.clausePoly C₀)) = 0 := by
  classical
  obtain ⟨⟨j,b⟩,hl,value⟩ := hC
  simp only [SoS.clausePoly, map_prod]
  apply Finset.prod_eq_zero hl
  change E.assign x j = b at value
  simp only [SoS.factor, map_mul, map_add, map_one, bind₁_C_right, bind₁_X_right, eval_C,
    eval_realSubstitution, value]
  cases b <;> norm_num [SoS.sign]

private theorem substitute_clause (E : LocalEncoding F G d a) {C₀ : Clause V} (hC : C₀ ∈ G) :
    bind₁ E.realSubstitution (SoS.clausePoly C₀) ∈ SoS.eqSpan (SoS.signCNF F) (d*C₀.card+a) := by
  classical
  obtain ⟨guard,guardSize,localSat⟩ := E.axiom_local C₀ hC
  let footprint := C₀.biUnion (fun l => E.support l.1)
  let S := guard ∪ footprint
  have hFoot : footprint.card ≤ d * C₀.card := by
    simpa [footprint, Nat.mul_comm] using
      (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (s := C₀) (g := fun _ => d) (fun l _ => E.bounded l.1)))
  have hScope : S.card ≤ a+d*C₀.card :=
    (Finset.card_union_le guard footprint).trans (Nat.add_le_add guardSize hFoot)
  have hSub (l : Literal V) (hl : l ∈ C₀) : E.support l.1 ⊆ S :=
    fun _ hi => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,hl,hi⟩)
  let p := bind₁ (E.inScope S) (SoS.clausePoly C₀)
  have image : rename Subtype.val p = bind₁ E.realSubstitution (SoS.clausePoly C₀) := by
    dsimp only [p]
    rw [rename_bind₁]
    simp only [SoS.clausePoly, map_prod]
    apply Finset.prod_congr rfl
    intro l hl
    simp [SoS.factor, bind₁_X_right, E.rename_inScope (hSub l hl)]
  have deg : p.totalDegree ≤ d*C₀.card :=
    (SoS.totalDegree_substitute_le _ (E.inScope_degree S) _).trans_eq
      (congrArg (d * ·) (SoS.clause_degree_eq C₀))
  rw [← image]
  apply SoS.eqSpan_mono Set.Subset.rfl (B := max p.totalDegree S.card)
    (max_le (by omega) (by omega))
  apply SoS.local_entailment
  intro b hx
  let α := extend b
  have falsified : ∃ C₁ ∈ F, C₁.image Prod.fst ⊆ guard ∧ ¬ ClauseSat α C₁ := by
    by_contra hn
    have holds : ClauseSat (E.assign α) C₀ :=
      localSat α fun C₁ hC₁ sub => by
        by_contra hfalse
        exact hn ⟨C₁,hC₁,sub,hfalse⟩
    have hzero := E.eval_substituted_clause α holds
    rw [← image, eval_rename] at hzero
    exact hx (by simpa [α, Function.comp_def] using hzero)
  obtain ⟨C₁,hC₁,sub,hfalse⟩ := falsified
  exact PCLocal.falsifies_on_scope hC₁ (sub.trans Finset.subset_union_left)
    (fun i => by simp [α]) hfalse

/-- A refutation of half-degree D is transported under the local encoding at half-degree
d⋅D + ⌈a/2⌉. The degree increase depends on coordinate support and axiom guards. -/
theorem replay_sos_refutation (E : LocalEncoding F G d a) {D : Nat}
    (h : SoSRefutable (SoS.signCNF G) D) :
    SoSRefutable (SoS.signCNF F) (d*D+(a+1)/2) := by
  apply SoS.replay E.realSubstitution E.realSubstitution_degree (slack := a) (by omega) ?_ h
  rintro p (⟨j,rfl⟩ | ⟨C₀,hC,rfl⟩)
  · rw [SoS.signAx_degree_eq]
    exact SoS.eqSpan_mono Set.Subset.rfl (Nat.le_add_right _ _) (E.substitute_signAxiom j)
  · simpa only [SoS.clause_degree_eq] using E.substitute_clause hC

end PEqualNP.ResolutionCover.LocalEncoding
