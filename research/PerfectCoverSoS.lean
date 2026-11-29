import PerfectCoverPC
import PEqualNP.Library.L115
import PEqualNP.Search.Helpers.Hierarchy.TseitinWidth

/-!
# Sum-of-squares degree lower bounds for balanced perfect 3DM

The local Boolean encoding transfers real sum-of-squares refutations from
the target CNF to the source CNF. The signed Boolean convention is true = -1.
This yields lower bounds for both the CNF and the natural equations requiring
exactly one selected row at every vertex.

Build the resolution and polynomial-calculus cover modules in this branch in
dependency order, then check this file under the project's Lean toolchain.
The resolution-width module imports the project's common EdgeGraph.
-/
namespace PEqualNP.ResolutionCover.SoS

open MvPolynomial
open scoped BigOperators

universe u

variable {V : Type u}

/-- The span of equation multiples with total degree at most `D`. -/
noncomputable def eqSpan (P : Set (MvPolynomial V ℝ)) (D : Nat) : Submodule ℝ (MvPolynomial V ℝ) :=
  Submodule.span ℝ {t | ∃ p ∈ P, ∃ q : MvPolynomial V ℝ, t = q*p ∧ t.totalDegree ≤ D}

theorem mem_eqSpan_mul {P : Set (MvPolynomial V ℝ)} {D : Nat} {a : MvPolynomial V ℝ}
    (ha : a ∈ P) (q : MvPolynomial V ℝ) (hd : (q*a).totalDegree ≤ D) : q*a ∈ eqSpan P D :=
  Submodule.subset_span ⟨a,ha,q,rfl,hd⟩

theorem axiom_mem_eqSpan {P : Set (MvPolynomial V ℝ)} {D : Nat} {a : MvPolynomial V ℝ}
    (ha : a ∈ P) (hd : a.totalDegree ≤ D) : a ∈ eqSpan P D := by
  have h := mem_eqSpan_mul (D := D) ha 1 (by simpa only [one_mul] using hd)
  simpa only [one_mul] using h

theorem eqSpan_mono {P Q : Set (MvPolynomial V ℝ)} {B D : Nat}
    (hPQ : P ⊆ Q) (hBD : B ≤ D) : eqSpan P B ≤ eqSpan Q D := by
  apply Submodule.span_mono
  rintro _ ⟨a,ha,q,rfl,deg⟩
  exact ⟨a,hPQ ha,q,rfl,deg.trans hBD⟩

theorem mul_mem_eqSpan {P : Set (MvPolynomial V ℝ)} {B : Nat} {p : MvPolynomial V ℝ}
    (hp : p ∈ eqSpan P B) (q : MvPolynomial V ℝ) : q*p ∈ eqSpan P (B+q.totalDegree) := by
  induction hp using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a,ha,r,rfl,deg⟩ := ht
    rw [← mul_assoc]
    apply mem_eqSpan_mul ha
    rw [mul_assoc]
    exact (totalDegree_mul _ _).trans (by
      rw [Nat.add_comm B q.totalDegree]
      exact Nat.add_le_add_left deg _)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

noncomputable def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def signAx (v : V) : MvPolynomial V ℝ := X v * X v - 1

@[simp] theorem eval_signAx (x : V → Bool) (v : V) :
    eval (fun u => sign (x u)) (signAx v) = 0 := by
  simp only [signAx,map_sub,map_mul,eval_X,map_one]
  cases hv : x v <;> norm_num [sign,hv]

/-- The normalized indicator for the value of one sign variable. -/
noncomputable def factor (b : Bool) (v : V) : MvPolynomial V ℝ :=
  C (1/2) * (1 + C (sign b) * X v)

theorem factor_degree (b : Bool) (v : V) : (factor b v).totalDegree ≤ 1 := by
  unfold factor
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  exact (totalDegree_mul _ _).trans (by simp)

theorem eval_factor (b : Bool) (v : V) (x : V → Bool) :
    eval (fun u => sign (x u)) (factor b v) = if b = x v then 1 else 0 := by
  simp only [factor,map_mul,map_add,eval_C,eval_X,map_one]
  cases b <;> cases hv : x v <;> norm_num [sign,hv]

/-- A sign-cube assignment indicator. -/
noncomputable def indicator [Fintype V] (b : V → Bool) : MvPolynomial V ℝ :=
  ∏ v, factor (b v) v

theorem indicator_degree [Fintype V] (b : V → Bool) : (indicator b).totalDegree ≤ Fintype.card V := by
  unfold indicator
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _v : V, (1 : Nat) := Finset.sum_le_sum fun v _ => factor_degree (b v) v
    _ = _ := by simp

theorem eval_indicator [Fintype V] (b x : V → Bool) :
    eval (fun v => sign (x v)) (indicator b) = if b = x then 1 else 0 := by
  classical
  unfold indicator
  rw [map_prod]
  by_cases same : b = x
  · subst x
    simp [eval_factor]
  · rw [ite_eq_right same]
    obtain ⟨v,different⟩ : ∃ v, b v ≠ x v := by
      by_contra none
      apply same
      funext v
      by_contra unequal
      exact none ⟨v,unequal⟩
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [eval_factor,ite_eq_right different])

/-- Every polynomial vanishing on the sign cube has a Boolean ideal representation whose
products have degree at most the polynomial's own total degree. -/
theorem vanish_mem [Finite V] {P : Set (MvPolynomial V ℝ)} (hP : ∀ v, signAx v ∈ P)
    (p : MvPolynomial V ℝ) (hv : ∀ x : V → Bool, eval (fun v => sign (x v)) p = 0) :
    p ∈ eqSpan P p.totalDegree := by
  classical
  let grid : V → Finset ℝ := fun _ => {1,-1}
  have nonempty (v : V) : (grid v).Nonempty := ⟨1,by simp [grid]⟩
  have zero (x : V → ℝ) (inside : ∀ v, x v ∈ grid v) : eval x p = 0 := by
    let bits (v : V) := decide (x v = -1)
    have same : (fun v => sign (bits v)) = x := by
      funext v
      have hit := inside v
      simp only [grid,Finset.mem_insert,Finset.mem_singleton] at hit
      rcases hit with one | negative
      · norm_num [bits,sign,one]
      · norm_num [bits,sign,negative]
    simpa only [same] using hv bits
  obtain ⟨q,degree,representation⟩ :=
    combinatorial_nullstellensatz_exists_linearCombination grid nonempty p zero
  have signGrid (v : V) : (∏ a ∈ grid v, (X v - C a)) = signAx v := by
    have distinct : (1 : ℝ) ∉ ({-1} : Finset ℝ) := by norm_num
    change (∏ a ∈ ({1,-1} : Finset ℝ), (X v - C a)) = _
    rw [Finset.prod_insert distinct,Finset.prod_singleton]
    simp only [map_neg,map_one,signAx]
    ring
  have member : Finsupp.linearCombination (MvPolynomial V ℝ)
      (fun v => ∏ a ∈ grid v, (X v - C a)) q ∈ eqSpan P p.totalDegree := by
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Submodule.sum_mem
    intro v _
    simp only [smul_eq_mul,signGrid]
    apply mem_eqSpan_mul (hP v)
    have bound := degree v
    rw [signGrid,mul_comm] at bound
    exact bound
  rwa [← representation] at member

end PEqualNP.ResolutionCover.SoS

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

namespace PEqualNP.ResolutionCover.SoS

open MvPolynomial PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers (EdgeGraph tseitin tseitinClause mem_tseitin tseitin_unsat tseitin_width)
open PEqualNP.Search.Helpers.HierarchyDraft (tseitinXor tseitinXorWidth xorDerivable_of_root)

variable {V : Type} {m n D : ℕ}

/-- Combine the width lower bound for Tseitin with the parity-system SoS lower bound. -/
theorem tseitin_xor_no_sos (G : EdgeGraph m n) (v₀ : Fin m) (hm : 2 ≤ m)
    (big : ∀ S : Finset (Fin n), S.card ≤ 4*D → ∃ v, G.BigComp S v)
    (charge : G.BigComp ∅ v₀) :
    ¬ Search.SoSRefutable (Search.xorSystem (tseitinXor G v₀)) D := by
  refine Library.L115 (Fin n) (tseitinXor G v₀) (2*D) D le_rfl ?_
  intro refutes
  exact tseitinXorWidth m n G v₀ (2*D) hm (fun S hS => big S (by omega)) charge
    (xorDerivable_of_root refutes)

private theorem tseitinClause_card (G : EdgeGraph m n) (v : Fin m) (T : Finset (Fin n)) :
    (tseitinClause G v T).card = (G.incident v).card := by
  unfold tseitinClause
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

private theorem tseitinClause_poly (G : EdgeGraph m n) (v : Fin m) (T : Finset (Fin n)) :
    clausePoly (tseitinClause G v T) = ∏ j ∈ G.incident v, factor (decide (j ∈ T)) j := by
  unfold clausePoly tseitinClause
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T <;> simp [hj]
  · exact fun _ _ _ _ h => congrArg Prod.fst h

private theorem product_sign_pattern [DecidableEq V] {S T : Finset V} (sub : T ⊆ S) :
    (∏ j ∈ S, sign (decide (j ∈ T))) = (-1 : ℝ)^T.card := by
  have selected : S.filter (fun j => j ∈ T) = T := by
    apply Finset.ext
    intro j
    exact ⟨fun hj => (Finset.mem_filter.mp hj).2, fun hj => Finset.mem_filter.mpr ⟨sub hj,hj⟩⟩
  simp only [sign, decide_eq_true_eq]
  rw [Finset.prod_ite]
  simp [selected]

private theorem bad_pattern_sign (r : ℕ) (b : Prop) [Decidable b] (bad : (r % 2 = 1) ≠ b) :
    (-1 : ℝ)^r = -sign (decide b) := by
  rcases Nat.even_or_odd r with even | odd
  · have notOdd : ¬ r % 2 = 1 := fun h => Nat.not_odd_iff_even.2 even (Nat.odd_iff.2 h)
    have hb : b := by
      by_contra hb
      exact bad (propext (iff_of_false notOdd hb))
    rw [even.neg_one_pow]
    simp [sign,hb]
  · have hb : ¬ b := fun h => bad (propext (iff_of_true (Nat.odd_iff.1 odd) h))
    rw [odd.neg_one_pow]
    simp [sign,hb]

private theorem parity_degree (e : LinEq V) : (Search.xorPoly e).totalDegree ≤ e.1.card := by
  unfold Search.xorPoly
  apply (totalDegree_sub_C_le _ _).trans
  exact (totalDegree_finsetProd _ _).trans (by simp)

private theorem signAx_xor_mem (F : Set (LinEq V)) (j : V) : signAx j ∈ Search.xorSystem F :=
  Or.inl ⟨j,rfl⟩

/-- The penalty of a falsified parity pattern is a bounded-degree consequence of the
parity equation and the sign equations. -/
theorem tseitin_clause_mem_xor (G : EdgeGraph m n) (v₀ : Fin m) {C : Clause (Fin n)}
    (hC : C ∈ tseitin G v₀) : clausePoly C ∈
      eqSpan (Search.xorSystem (tseitinXor G v₀)) (2*C.card) := by
  obtain ⟨v,T,sub,bad,rfl⟩ := mem_tseitin.mp hC
  let P := Search.xorSystem (tseitinXor G v₀)
  let b := decide (v = v₀)
  let e : LinEq (Fin n) := (G.incident v,b)
  let p := clausePoly (tseitinClause G v T)
  let q := MvPolynomial.C (-sign b / 2) * p
  let r := p - q * Search.xorPoly e
  let k := (tseitinClause G v T).card
  have pDeg : p.totalDegree = k := clause_degree_eq _
  have qDeg : q.totalDegree ≤ k :=
    (totalDegree_mul (MvPolynomial.C (-sign b / 2)) p).trans (by simp [pDeg])
  have xorDeg : (Search.xorPoly e).totalDegree ≤ k :=
    (parity_degree e).trans_eq ((tseitinClause_card G v T).symm)
  have termDeg : (q * Search.xorPoly e).totalDegree ≤ 2*k :=
    (totalDegree_mul _ _).trans (by omega)
  have residualDeg : r.totalDegree ≤ 2*k :=
    (totalDegree_sub _ _).trans (max_le (by omega) termDeg)
  have zero_on_cube (x : Fin n → Bool) : eval (fun j => sign (x j)) r = 0 := by
    by_cases agrees : ∀ j ∈ G.incident v, x j = decide (j ∈ T)
    · have parity : eval (fun j => sign (x j)) (Search.xorPoly e) = -2 * sign b := by
        simp only [Search.xorPoly, map_sub, map_prod, eval_X, eval_C]
        change (∏ j ∈ G.incident v, sign (x j)) - sign b = -2 * sign b
        have product : (∏ j ∈ G.incident v, sign (x j)) = ∏ j ∈ G.incident v, sign (decide (j ∈ T)) :=
          Finset.prod_congr rfl (fun j hj => congrArg sign (agrees j hj))
        rw [product, product_sign_pattern sub, bad_pattern_sign _ _ bad]
        change -sign b - sign b = -2 * sign b
        ring
      simp only [r, q, map_sub, map_mul, eval_C, parity]
      cases hb : b <;> norm_num [hb, sign] <;> ring
    · push Not at agrees
      obtain ⟨j,hj,wrong⟩ := agrees
      have pzero : eval (fun i => sign (x i)) p = 0 := by
        simp only [p, tseitinClause_poly, map_prod]
        refine Finset.prod_eq_zero hj ?_
        rw [eval_factor]
        simp [Ne.symm wrong]
      simp [r, q, pzero]
  have residualMem : r ∈ eqSpan P (2*k) :=
    eqSpan_mono subset_rfl residualDeg (vanish_mem (signAx_xor_mem _) r zero_on_cube)
  have termMem : q * Search.xorPoly e ∈ eqSpan P (2*k) :=
    mem_eqSpan_mul (Or.inr ⟨e, ⟨v,rfl⟩, rfl⟩) q termDeg
  have joined := Submodule.add_mem _ residualMem termMem
  change p - q * Search.xorPoly e + q * Search.xorPoly e ∈ eqSpan P (2*k) at joined
  rwa [sub_add_cancel] at joined

/-- The cubic Tseitin CNF in sign variables has the same SoS obstruction,
with two additional half-degrees allowed on the parity side. -/
theorem tseitin_signCNF_no_sos (G : EdgeGraph m n) (v₀ : Fin m) (hm : 2 ≤ m)
    (degree : ∀ v, (G.incident v).card ≤ 3)
    (big : ∀ S : Finset (Fin n), S.card ≤ 4*(D+2) → ∃ v, G.BigComp S v)
    (charge : G.BigComp ∅ v₀) :
    ¬ Search.SoSRefutable (signCNF (↑(tseitin G v₀) : Set (Clause (Fin n)))) D := by
  intro refutes
  apply tseitin_xor_no_sos (D := D+2) G v₀ hm big charge
  refine replay (D := D) (d := 1) (slack := 3) X (by simp) (by omega) ?_ refutes
  intro p hp
  simp only [bind₁_X_left, AlgHom.id_apply, one_mul]
  rcases hp with ⟨j,rfl⟩ | ⟨C,hC,rfl⟩
  · exact axiom_mem_eqSpan (signAx_xor_mem _ j) (Nat.le_add_right _ _)
  · refine eqSpan_mono subset_rfl ?_ (tseitin_clause_mem_xor G v₀ hC)
    have small := tseitin_width G v₀ degree C hC
    rw [clause_degree_eq]
    omega

/-- A linear-size finite family of unsatisfiable cubic Tseitin CNFs with a real SoS bound. -/
theorem cubic_tseitin_signCNF_family (N : ℕ) (positive : 0 < N) :
    ∃ (G : EdgeGraph (4*N) (6*N)) (v₀ : Fin (4*N)),
      (∀ v, (G.incident v).card ≤ 3) ∧
      (∀ C ∈ tseitin G v₀, C.card ≤ 3) ∧
      ¬ Satisfiable (↑(tseitin G v₀) : Set (Clause (Fin (6*N)))) ∧
      ∀ D : ℕ, 256*(D+2) < N →
        ¬ Search.SoSRefutable (signCNF (↑(tseitin G v₀) : Set (Clause (Fin (6*N))))) D := by
  obtain ⟨G, degree, expand⟩ := CubicFamily.exists_expands N positive
  obtain ⟨v₀, charge⟩ := Expansion.majority_of_expansion expand ∅ (by simp; omega)
  refine ⟨G,v₀,degree,tseitin_width G v₀ degree,tseitin_unsat G v₀,?_⟩
  intro D small
  apply tseitin_signCNF_no_sos G v₀ (by omega) degree ?_ charge
  intro S hS
  apply Expansion.majority_of_expansion expand S
  omega

end PEqualNP.ResolutionCover.SoS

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

namespace PEqualNP.ResolutionCover.PerfectCover

open MvPolynomial PEqualNP.ProofComplexity
open PEqualNP.Search (SoSRefutable)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree
  coverBoard_long cover_axiom_width cover_satisfiable_source localEncoding)
open PEqualNP.ResolutionCover.TseitinCover (formula lengths source_eq lengths_le occurrences_le)
open PEqualNP.SparseTriples (budget slots)
open PEqualNP.SparseDegree (count)

private theorem sos_of_one {V : Type} {P : Set (MvPolynomial V ℝ)} {D : Nat}
    (h : (1 : MvPolynomial V ℝ) ∈ SoS.eqSpan P (2*D)) : SoSRefutable P D :=
  ⟨-1,(SoS.eqSpan P (2*D)).neg_mem h,0,AddSubmonoid.zero_mem _,by simp⟩

private theorem sos_complete {V : Type} [Fintype V] {F : Set (Clause V)} {D : Nat}
    (unsat : ¬ Satisfiable F) (degree : Fintype.card V ≤ 2*D) :
    SoSRefutable (SoS.signCNF F) D := by
  classical
  apply sos_of_one
  have cert := SoS.finite_entailment F (1 : MvPolynomial V ℝ) (by
    intro b _
    by_contra hn
    apply unsat
    refine ⟨b,?_⟩
    intro C hC
    by_contra hf
    exact hn ⟨C,hC,hf⟩)
  apply SoS.eqSpan_mono Set.Subset.rfl _ cert
  simpa only [totalDegree_one, zero_max] using degree

set_option maxHeartbeats 1000000 in
/-- Uniform sum-of-squares lower bounds for balanced perfect 3DM at degree at most three
and with prescribed incidence-girth cutoff. The natural equations set the selected row
count at each vertex to one. `SoSRefutable` uses half of the total degree. -/
theorem balanced_perfect_cover_sos_family (h N : Nat) (two : 2 ≤ h) (large : 6144 ≤ N) :
    ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
      2*(N/1536) < B.card ∧ B.card ≤ 15876*2^h*N ∧ NoShort h B ∧
      0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
      (¬ ∃ x : ↥B → ℝ, ∀ p ∈ matchingSystem B, eval x p = 0) ∧
      ¬ SoSRefutable (SoS.signCNF (perfectCNF B)) (N/1536) ∧
      ¬ SoSRefutable (matchingSystem B) (N/1536) := by
  classical
  obtain ⟨G,charge,degree,_,unsat,sourceLower⟩ := SoS.cubic_tseitin_signCNF_family N (by omega)
  let F := formula G charge
  have positive : ∀ j, 0 < lengths G charge j := by
    intro j
    apply Finset.card_pos.mpr
    have hC := ClauseIndex.row_mem (PEqualNP.Search.Helpers.tseitin G charge) j
    by_contra no
    have empty := Finset.not_nonempty_iff_eq_empty.mp no
    have emptyAx : ∅ ∈ PEqualNP.Search.Helpers.tseitin G charge := empty ▸ hC
    apply sourceLower 0 (by omega)
    apply sos_of_one
    apply SoS.axiom_mem_eqSpan (Or.inr ⟨∅,emptyAx,by simp [SoS.clausePoly]⟩)
    simp
  obtain ⟨s,hs,upper,⟨switch⟩⟩ := switch_exists h two
  let B := coverBoard hs switch F
  let need := coverDemand s F
  let P := trimBoard B need
  have degreeB := coverBoard_degree hs switch F
  have axiomB := cover_axiom_width B need degreeB
  let enc := localEncoding hs switch F positive (lengths_le G charge degree)
  have rawNo (D : Nat) (small : 256*(3*D+4) < N) :
      ¬ SoSRefutable (SoS.signCNF (boardCNF B need)) D := by
    intro refutation
    have src := enc.replay_sos_refutation refutation
    change SoSRefutable (SoS.signCNF (sourceCNF (formula G charge))) (3*D+2) at src
    rw [source_eq] at src
    exact sourceLower (3*D+2) (by omega) src
  have full : ∀ p, incident P p ↔ need p :=
    trim_required_iff_of_sos B need axiomB (rawNo 2 (by omega))
  have unsatP : ¬ Satisfiable (perfectCNF P) := by
    intro sat
    have src := cover_satisfiable_source hs switch F (trim_satisfiable_source B need full sat)
    change Satisfiable (sourceCNF (formula G charge)) at src
    rw [source_eq] at src
    exact unsat src
  have degreeP := degree_trim B need degreeB
  have noCNF (D : Nat) (small : 256*(3*(D+1)+4) < N) :
      ¬ SoSRefutable (SoS.signCNF (perfectCNF P)) D := by
    intro proof
    exact rawNo (D+1) small (lift_trim_sos_refutation B need axiomB D proof)
  let D := N/1536
  have divBound : D*1536 ≤ N := Nat.div_mul_le_self _ _
  have permissible : 256*(3*(D+2)+4) < N := by omega
  have noCNF' : ¬ SoSRefutable (SoS.signCNF (perfectCNF P)) D := noCNF D (by omega)
  have noMatch : ¬ SoSRefutable (matchingSystem P) D := by
    intro proof
    exact noCNF (D+1) (by omega) (lift_matching_sos_refutation P D degreeP proof)
  have noZero : ¬ ∃ x : ↥P → ℝ, ∀ p ∈ matchingSystem P, eval x p = 0 :=
    fun zero => unsatP ((matchingSystem_common_zero_iff P).mp zero)
  have minSize : 2*D < P.card := by
    by_contra! tiny
    exact noCNF' (sos_complete unsatP (by simpa only [Fintype.card_coe] using tiny))
  let k := budget (6*N) (lengths G charge) + 3*s*count ∅ F
  have kpos : 0 < k := by
    unfold k budget slots
    omega
  have balanced (i : Fin 3) : (P.image (fun t => t i)).card = k := by
    have same : P.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have raw : count ∅ F ≤ 324*N := by
    have countBound : count ∅ F ≤ 6 * slots (6*N) (lengths G charge) :=
      PEqualNP.SparseTriples.board_card ∅ F
    have occ := occurrences_le G charge degree
    unfold slots at countBound
    omega
  have switchBound : 6*s+1 ≤ 49*2^h := by
    have positive : 0 < (2:Nat)^h := by positivity
    omega
  have boardBound : P.card ≤ 15876*2^h*N := by
    calc
      P.card ≤ B.card := Finset.card_le_card (trim_subset B need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs switch F
      _ ≤ (49*2^h)*(324*N) := Nat.mul_le_mul switchBound raw
      _ = _ := by ring
  exact ⟨P,k,minSize,boardBound,noShort_trim (coverBoard_long hs switch F) need,kpos,
    balanced,degreeP,cover_axiom_width P (incident P) degreeP,unsatP,noZero,noCNF',noMatch⟩

/-- A growing-girth family with a half-degree threshold polynomial in the number of rows.
For fixed positive q, the cutoff h is logarithmic in that count. -/
theorem balanced_perfect_cover_growing_girth_sos (q h : Nat) (two : 2 ≤ h) :
    ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
      8*(2^h)^q < B.card ∧ B.card ≤ 97542144*(2^h)^(q+1) ∧ NoShort h B ∧
      0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      (¬ ∃ x : ↥B → ℝ, ∀ p ∈ matchingSystem B, eval x p = 0) ∧
      ¬ SoSRefutable (matchingSystem B) (4*(2^h)^q) := by
  let p : Nat := (2^h)^q
  have positive : 0 < p := by dsimp [p]; positivity
  have large : 6144 ≤ 6144*p := by omega
  obtain ⟨B,k,lower,upper,girth,kpos,parts,degree,_,_,noZero,_,noMatch⟩ :=
    balanced_perfect_cover_sos_family h (6144*p) two large
  have hf : 6144*p/1536 = 4*p := by
    rw [show 6144*p = (4*p)*1536 by ring, Nat.mul_div_cancel _ (by decide)]
  rw [hf] at lower noMatch
  refine ⟨B,k,by omega,?_,girth,kpos,parts,degree,noZero,noMatch⟩
  calc
    B.card ≤ 15876*2^h*(6144*p) := upper
    _ = 97542144*(2^h)^(q+1) := by simp [p, pow_succ]; ring

end PEqualNP.ResolutionCover.PerfectCover
