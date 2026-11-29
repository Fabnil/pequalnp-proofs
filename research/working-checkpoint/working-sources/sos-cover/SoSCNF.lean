import SoSLocalIdeal
import PerfectCoverPC
import PEqualNP.Defs.SearchSoS

/-!
# Bounded-degree substitutions for sum of squares

The sign encoding uses true = -1. Each clause penalty is the product of the
normalized falsity indicators of its literals.
-/

namespace PEqualNP.ResolutionCover.SoS

open MvPolynomial PEqualNP.ProofComplexity
open PEqualNP.Search (SoSRefutable)

variable {U V : Type}

noncomputable def clausePoly (C₀ : Clause V) : MvPolynomial V ℝ :=
  ∏ l ∈ C₀, factor (!l.2) l.1

noncomputable def signCNF (F : Set (Clause V)) : Set (MvPolynomial V ℝ) :=
  {p | ∃ v : V, p = signAx v} ∪ clausePoly '' F

theorem factor_degree_eq (b : Bool) (v : V) : (factor b v).totalDegree = 1 := by
  have hs : sign b ≠ 0 := by cases b <;> norm_num [sign]
  have hl : (C (sign b) * X v).totalDegree = 1 := by
    rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hs) (X_ne_zero v)]
    simp
  have hright : (1 + C (sign b) * X v).totalDegree = 1 :=
    (totalDegree_add_eq_right_of_totalDegree_lt (by simp [hl])).trans hl
  have hr : (1 + C (sign b) * X v : MvPolynomial V ℝ) ≠ 0 := by
    intro hz
    simp [hz] at hright
  unfold factor
  rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr (by norm_num)) hr, totalDegree_C, hright]

theorem signAx_degree_eq (v : V) : (signAx v).totalDegree = 2 := by
  have h : (X v * X v : MvPolynomial V ℝ).totalDegree = 2 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero v) (X_ne_zero v), totalDegree_X]
  unfold signAx
  rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp [h]), h]

theorem clause_degree_eq (C₀ : Clause V) : (clausePoly C₀).totalDegree = C₀.card := by
  classical
  have hne (l : Literal V) : factor (!l.2) l.1 ≠ 0 := by
    intro hz
    simpa [hz] using factor_degree_eq (!l.2) l.1
  unfold clausePoly
  induction C₀ using Finset.induction_on with
  | empty => simp
  | @insert l C₀ fresh ih =>
    rw [Finset.prod_insert fresh, Finset.card_insert_of_notMem fresh]
    rw [totalDegree_mul_of_isDomain (hne l) (Finset.prod_ne_zero_iff.mpr fun i _ => hne i),
      factor_degree_eq, ih, Nat.add_comm]

theorem rename_mem_eqSpan (f : U → V) {P : Set (MvPolynomial U ℝ)}
    {Q : Set (MvPolynomial V ℝ)} {B : Nat} {p : MvPolynomial U ℝ}
    (h : ∀ q ∈ P, rename f q ∈ Q) (hp : p ∈ eqSpan P B) :
    rename f p ∈ eqSpan Q B := by
  refine Submodule.span_induction (p := fun t _ => rename f t ∈ eqSpan Q B) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨ax,hax,q,rfl,hd⟩
    have cap := (totalDegree_rename_le f (q*ax)).trans hd
    simp only [map_mul] at cap ⊢
    exact mem_eqSpan_mul (h ax hax) _ cap
  · simp
  · intro x y _ _ hx hy
    simpa only [map_add] using (eqSpan Q B).add_mem hx hy
  · intro r x _ hx
    simpa only [map_smul] using (eqSpan Q B).smul_mem r hx

theorem totalDegree_substitute_le (φ : V → MvPolynomial U ℝ) {d : Nat}
    (hφ : ∀ j, (φ j).totalDegree ≤ d) (p : MvPolynomial V ℝ) :
    (bind₁ φ p).totalDegree ≤ d * p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ a.support, d * a i := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (hφ i))
    _ = d * ∑ i ∈ a.support, a i := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (le_totalDegree ha)

/-- Replay a refutation if the substituted axioms have the stated degree certificates. -/
theorem replay {P : Set (MvPolynomial U ℝ)} {Q : Set (MvPolynomial V ℝ)}
    {D E d slack : Nat} (φ : V → MvPolynomial U ℝ) (degree : ∀ j, (φ j).totalDegree ≤ d)
    (cap : 2*(d*D)+slack ≤ 2*E)
    (axioms : ∀ p ∈ Q, bind₁ φ p ∈ eqSpan P (d*p.totalDegree+slack))
    (h : SoSRefutable Q D) : SoSRefutable P E := by
  obtain ⟨g,hg,s,hs,identity⟩ := h
  have hg' : bind₁ φ g ∈ eqSpan P (2*E) := by
    change g ∈ eqSpan Q (2*D) at hg
    refine Submodule.span_induction (p := fun t _ => bind₁ φ t ∈ eqSpan P (2*E)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨p,hp,q,rfl,hd⟩
      by_cases hp0 : p = 0
      · simp [hp0]
      by_cases hq0 : q = 0
      · simp [hq0]
      rw [totalDegree_mul_of_isDomain hq0 hp0] at hd
      have hsum := Nat.mul_le_mul_left d hd
      rw [Nat.mul_add] at hsum
      have lower := totalDegree_substitute_le φ degree q
      rw [map_mul]
      have mul := mul_mem_eqSpan (axioms p hp) (bind₁ φ q)
      apply eqSpan_mono Set.Subset.rfl ?_ mul
      rw [Nat.mul_left_comm] at cap
      omega
    · simp
    · intro x y _ _ hx hy
      simpa only [map_add] using (eqSpan P (2*E)).add_mem hx hy
    · intro r x _ hx
      simpa only [map_smul] using (eqSpan P (2*E)).smul_mem r hx
  have hs' : bind₁ φ s ∈ AddSubmonoid.closure
      {t : MvPolynomial U ℝ | ∃ r : MvPolynomial U ℝ, r.totalDegree ≤ E ∧ t = r*r} := by
    refine AddSubmonoid.closure_induction
      (motive := fun t _ => bind₁ φ t ∈ AddSubmonoid.closure _) ?_ ?_ ?_ hs
    · rintro _ ⟨r,hr,rfl⟩
      rw [map_mul]
      have hr' := (totalDegree_substitute_le φ degree r).trans (Nat.mul_le_mul_left d hr)
      exact AddSubmonoid.subset_closure ⟨bind₁ φ r,hr'.trans (by omega),rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact AddSubmonoid.add_mem _ hx hy
  exact ⟨bind₁ φ g,hg',bind₁ φ s,hs',by simpa using congrArg (bind₁ φ) identity⟩

private theorem indicator_mem_eqSpan [Fintype V] (F : Set (Clause V)) (b : V → Bool)
    {C₀ : Clause V} (hC : C₀ ∈ F) (falseClause : ¬ ClauseSat b C₀) :
    indicator b ∈ eqSpan (signCNF F) (Fintype.card V) := by
  classical
  have opposite (l : Literal V) (hl : l ∈ C₀) : b l.1 = !l.2 := by
    have h : b l.1 ≠ l.2 := fun hb => falseClause ⟨l,hl,hb⟩
    revert h
    cases b l.1 <;> cases l.2 <;> simp
  have hinj : Set.InjOn (fun l : Literal V => l.1) (C₀ : Set (Literal V)) := by
    intro l hl l' hl' hv
    have he := opposite l hl
    change l.1 = l'.1 at hv
    rw [hv] at he
    exact Prod.ext hv (by simpa using he.symm.trans (opposite l' hl'))
  let S := C₀.image Prod.fst
  have product : clausePoly C₀ = ∏ v ∈ S, factor (b v) v := by
    unfold clausePoly
    dsimp only [S]
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [opposite l hl]
  have split : indicator b = (∏ v ∈ Sᶜ, factor (b v) v) * clausePoly C₀ := by
    rw [indicator, product, Finset.prod_compl_mul_prod]
  rw [split]
  refine mem_eqSpan_mul (Or.inr ⟨C₀,hC,rfl⟩) _ ?_
  exact split ▸ indicator_degree b

/-- A polynomial vanishing on every satisfying sign assignment is in the bounded-degree
equality span. This bound depends on the cube used for the local check. -/
theorem finite_entailment [Fintype V] (F : Set (Clause V)) (p : MvPolynomial V ℝ)
    (h : ∀ b : V → Bool, eval (fun j => sign (b j)) p ≠ 0 → ∃ C₀ ∈ F, ¬ ClauseSat b C₀) :
    p ∈ eqSpan (signCNF F) (max p.totalDegree (Fintype.card V)) := by
  classical
  let coeff (b : V → Bool) := eval (fun j => sign (b j)) p
  let I : MvPolynomial V ℝ := ∑ b : V → Bool, C (coeff b) * indicator b
  let deg := max p.totalDegree (Fintype.card V)
  have hI : I ∈ eqSpan (signCNF F) deg := by
    apply Submodule.sum_mem
    intro b _
    by_cases hb : coeff b = 0
    · simp [hb]
    obtain ⟨C₀,hC,falseClause⟩ := h b hb
    have hbMem := indicator_mem_eqSpan F b hC falseClause
    have mul := mul_mem_eqSpan hbMem (C (coeff b))
    rw [totalDegree_C, add_zero] at mul
    exact eqSpan_mono Set.Subset.rfl (le_max_right _ _) mul
  have I_degree : I.totalDegree ≤ Fintype.card V := by
    refine totalDegree_finsetSum_le (f := fun b => C (coeff b) * indicator b) fun b _ => ?_
    exact (totalDegree_mul _ _).trans (by simpa using indicator_degree b)
  have eval_I (b : V → Bool) : eval (fun j => sign (b j)) I = coeff b := by
    dsimp only [I]
    rw [map_sum, Finset.sum_eq_single b]
    · simp [eval_indicator]
    · intro c _ hc
      simp [eval_indicator, hc]
    · simp
  have repair := vanish_mem (P := signCNF F) (fun j => Or.inl ⟨j,rfl⟩) (p-I) (by
    intro b
    rw [map_sub, eval_I, sub_self])
  have repair_degree : (p-I).totalDegree ≤ deg :=
    (totalDegree_sub _ _).trans (max_le_max le_rfl I_degree)
  have repair' := eqSpan_mono Set.Subset.rfl repair_degree repair
  simpa using (eqSpan (signCNF F) deg).add_mem repair' hI

theorem rename_local_clause (S : Finset V) (C₀ : Clause ↥S) :
    rename Subtype.val (clausePoly C₀) = clausePoly (PCLocal.mapClause S C₀) := by
  unfold clausePoly PCLocal.mapClause
  rw [map_prod, Finset.prod_map]
  refine Finset.prod_congr rfl fun l _ => ?_
  change rename Subtype.val (factor (!l.2) l.1) = factor (!l.2) l.1.val
  simp [factor]

theorem local_entailment [DecidableEq V] (F : Set (Clause V)) (S : Finset V)
    (p : MvPolynomial ↥S ℝ)
    (h : ∀ b : ↥S → Bool, eval (fun j => sign (b j)) p ≠ 0 →
      ∃ C₀ : Clause ↥S, PCLocal.mapClause S C₀ ∈ F ∧ ¬ ClauseSat b C₀) :
    rename Subtype.val p ∈ eqSpan (signCNF F) (max p.totalDegree S.card) := by
  let Fs : Set (Clause ↥S) := {C₀ | PCLocal.mapClause S C₀ ∈ F}
  have cert := finite_entailment Fs p h
  rw [Fintype.card_coe] at cert
  apply rename_mem_eqSpan (Subtype.val : ↥S → V) ?_ cert
  rintro q (⟨j,rfl⟩ | ⟨C₀, membership,rfl⟩)
  · exact Or.inl ⟨j.val,by simp [signAx]⟩
  · exact Or.inr ⟨PCLocal.mapClause S C₀,membership,(rename_local_clause S C₀).symm⟩

end PEqualNP.ResolutionCover.SoS
