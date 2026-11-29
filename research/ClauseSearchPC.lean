import Mathlib.FieldTheory.Finite.Polynomial
import PEqualNP.Defs

-- Supporting lemmas from PEqualNP/ProofComplexity/Helpers/PCToolkit.lean
-- and BoolVanish.lean, under a local namespace.
namespace ClauseSearchPC.Toolkit

open MvPolynomial PEqualNP.ProofComplexity

variable {σ : Type}

/-- Monotonicity of polynomial calculus in the axioms and in the degree bound. -/
theorem pcDerivable_mono {F F' : Set (MvPolynomial σ (ZMod 2))} {B B' : ℕ}
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F B p) (hB : B ≤ B') (hF : F ⊆ F') :
    PCDerivable F' B' p := by
  induction h with
  | ax hp hdeg => exact .ax (hF hp) (hdeg.trans hB)
  | zero => exact .zero
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | mulX j _ hdeg ih => exact .mulX j ih (hdeg.trans hB)

/-- Multiplication of a derived line by a monomial, inside a fixed degree bound. -/
theorem pcDerivable_monomial_mul {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (a : σ →₀ ℕ) : ∀ {g : MvPolynomial σ (ZMod 2)}, PCDerivable F B g →
      (a.sum fun _ e => e) + g.totalDegree ≤ B → PCDerivable F B (monomial a 1 * g) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    intro g hg _
    have : (monomial (0 : σ →₀ ℕ) (1 : ZMod 2)) = 1 := rfl
    rw [this, one_mul]
    exact hg
  | add a b iha ihb =>
    intro g hg hdeg
    have hsplit : monomial (a + b) (1 : ZMod 2) * g = monomial a 1 * (monomial b 1 * g) := by
      rw [← mul_assoc, monomial_mul_monomial, one_mul]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hdeg
    have hb : (monomial b (1 : ZMod 2) * g).totalDegree
        ≤ (b.sum fun _ e => e) + g.totalDegree :=
      (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_monomial_le b 1) _)
    rw [hsplit]
    exact iha (ihb hg (by omega)) (by omega)
  | single j n =>
    induction n with
    | zero =>
      intro g hg _
      have : (monomial (Finsupp.single j 0) (1 : ZMod 2)) = 1 := by simp
      rw [this, one_mul]
      exact hg
    | succ n ih =>
      intro g hg hdeg
      have hsplit : monomial (Finsupp.single j (n + 1)) (1 : ZMod 2) * g
          = X j * (monomial (Finsupp.single j n) 1 * g) := by
        rw [← mul_assoc, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add,
          add_comm 1 n]
      have hd1 : ((Finsupp.single j (n + 1)).sum fun _ e => e) = n + 1 :=
        Finsupp.sum_single_index rfl
      have hd2 : ((Finsupp.single j n).sum fun _ e => e) = n :=
        Finsupp.sum_single_index rfl
      rw [hd1] at hdeg
      have hlow : (monomial (Finsupp.single j n) (1 : ZMod 2) * g).totalDegree
          ≤ n + g.totalDegree :=
        (totalDegree_mul _ _).trans (Nat.add_le_add_right
          ((totalDegree_monomial_le _ 1).trans_eq hd2) _)
      rw [hsplit]
      refine .mulX j (ih hg (by omega)) ?_
      refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_X (R := ZMod 2) j
      omega

/-- Finite sums of derived lines are derived. -/
theorem pcDerivable_sum {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ} {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial σ (ZMod 2)) (h : ∀ i ∈ s, PCDerivable F B (f i)) :
    PCDerivable F B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PCDerivable.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Multiplication of a derived line by an arbitrary polynomial: the degree bound grows to
at most the sum of the two degrees. -/
theorem pcDerivable_mul_left {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    {g : MvPolynomial σ (ZMod 2)} (hg : PCDerivable F B g) (q : MvPolynomial σ (ZMod 2)) :
    PCDerivable F (max B (q.totalDegree + g.totalDegree)) (q * g) := by
  have hg' : PCDerivable F (max B (q.totalDegree + g.totalDegree)) g :=
    pcDerivable_mono hg (le_max_left _ _) subset_rfl
  have hq : q * g = ∑ a ∈ q.support, monomial a (q.coeff a) * g := by
    conv_lhs => rw [q.as_sum]
    rw [Finset.sum_mul]
  rw [hq]
  refine pcDerivable_sum _ _ fun a ha => ?_
  have hc : q.coeff a = 1 := by
    have h0 : q.coeff a ≠ 0 := mem_support_iff.mp ha
    generalize q.coeff a = c at h0
    revert h0; revert c; decide
  rw [hc]
  refine pcDerivable_monomial_mul a hg' ?_
  have : (a.sum fun _ e => e) ≤ q.totalDegree := le_totalDegree ha
  exact (Nat.add_le_add_right this _).trans (le_max_right _ _)

/-- Soundness of polynomial calculus: a common zero of the axioms is a zero of every derived
line. -/
theorem pcDerivable_eval_eq_zero {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    {p : MvPolynomial σ (ZMod 2)} (h : PCDerivable F B p) (a : σ → ZMod 2)
    (ha : ∀ f ∈ F, eval a f = 0) : eval a p = 0 := by
  induction h with
  | ax hp _ => exact ha _ hp
  | zero => simp
  | add _ _ ih1 ih2 => simp [ih1, ih2]
  | mulX j _ _ ih => simp [ih]

end ClauseSearchPC.Toolkit

namespace ClauseSearchPC.Toolkit.BoolVanish

open MvPolynomial PEqualNP.ProofComplexity ClauseSearchPC.Toolkit

variable {σ : Type}

/-- The Boolean axioms. -/
noncomputable def boolAxioms (σ : Type) : Set (MvPolynomial σ (ZMod 2)) :=
  Set.range fun v : σ => X v * X v + X v

/-- Clamp every exponent to at most `1`. -/
noncomputable def mlin (a : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.mapRange (fun n => min n 1) (by simp) a

theorem mlin_apply (a : σ →₀ ℕ) (v : σ) : mlin a v = min (a v) 1 := by
  simp [mlin]

theorem boolDerivable_monomial (d : ℕ) :
    ∀ (n : ℕ) (a : σ →₀ ℕ), (a.sum fun _ e => e) = n → n ≤ d →
      PCDerivable (boolAxioms σ) d (monomial a 1 + monomial (mlin a) 1) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn hd
  by_cases hall : ∀ v, a v ≤ 1
  · have : mlin a = a := by
      ext v; rw [mlin_apply]; have := hall v; omega
    rw [this, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
    exact .zero
  simp only [not_forall, not_le] at hall
  obtain ⟨v, hv⟩ := hall
  set b := a - Finsupp.single v 2 with hb
  have ha : a = b + Finsupp.single v 2 := by
    ext w
    simp only [hb, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  set a' := b + Finsupp.single v 1 with ha'
  have hsum : ∀ c : σ →₀ ℕ, ∀ k, ((c + Finsupp.single v k).sum fun _ e => e)
      = (c.sum fun _ e => e) + k := by
    intro c k
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hmlin : mlin a' = mlin a := by
    ext w
    simp only [mlin_apply, ha, ha', Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hna : (a.sum fun _ e => e) = (b.sum fun _ e => e) + 2 := by rw [ha, hsum]
  have hna' : (a'.sum fun _ e => e) = (b.sum fun _ e => e) + 1 := by rw [ha', hsum]
  have hstep : PCDerivable (boolAxioms σ) d (monomial a 1 + monomial a' 1) := by
    have hid : monomial a (1 : ZMod 2) + monomial a' 1
        = monomial b 1 * (X v * X v + X v) := by
      rw [mul_add, X, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
        ← Finsupp.single_add, ha, ha', one_mul, one_mul]
    rw [hid]
    have hax : PCDerivable (boolAxioms σ) d (X v * X v + X v) := by
      refine .ax ⟨v, rfl⟩ ?_
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]; omega
      · rw [totalDegree_X]; omega
    refine pcDerivable_monomial_mul b hax ?_
    have : (X v * X v + X v : MvPolynomial σ (ZMod 2)).totalDegree ≤ 2 := by
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
      · rw [totalDegree_X]; omega
    omega
  have hrest := ih _ (by omega) a' rfl (by omega)
  rw [hmlin] at hrest
  have := PCDerivable.add hstep hrest
  have e : monomial a (1 : ZMod 2) + monomial a' 1 + (monomial a' 1 + monomial (mlin a) 1)
      = monomial a 1 + monomial (mlin a) 1 := by
    rw [add_assoc, ← add_assoc (monomial a' 1), ← two_smul (ZMod 2) (monomial a' 1),
      show (2 : ZMod 2) = 0 from rfl, zero_smul, zero_add]
  rwa [e] at this

/-- A multilinear polynomial over `ZMod 2` vanishing at every point is zero. -/
theorem eq_zero_of_multilinear (q : MvPolynomial σ (ZMod 2))
    (hq : ∀ a ∈ q.support, ∀ v, a v ≤ 1) (h0 : ∀ x : σ → ZMod 2, eval x q = 0) : q = 0 := by
  classical
  obtain ⟨s, r, rfl⟩ := exists_finset_rename q
  have hinj : Function.Injective (Subtype.val : s → σ) := Subtype.val_injective
  have hr : r = 0 := by
    refine MvPolynomial.eq_zero_of_eval_eq_zero s (ZMod 2) r (fun y => ?_) ?_
    · have := h0 (fun v => if h : v ∈ s then y ⟨v, h⟩ else 0)
      rw [eval_rename] at this
      have hy : ((fun v => if h : v ∈ s then y ⟨v, h⟩ else 0) ∘ Subtype.val) = y := by
        funext w
        simp
      rwa [hy] at this
    · rw [mem_restrictDegree]
      intro c hc i
      have hc' : Finsupp.mapDomain Subtype.val c ∈ (rename Subtype.val r).support := by
        rw [mem_support_iff, coeff_rename_mapDomain _ hinj]
        exact mem_support_iff.mp hc
      have := hq _ hc' i
      rw [Finsupp.mapDomain_apply_of_injective hinj] at this
      simpa using this
  rw [hr, map_zero]

theorem vanish_derivable : ∀ (σ : Type) (F : Set (MvPolynomial σ (ZMod 2))) (d : ℕ) (p : MvPolynomial σ (ZMod 2)), (∀ v : σ, MvPolynomial.X v * MvPolynomial.X v + MvPolynomial.X v ∈ F) → p.totalDegree ≤ d → (∀ x : σ → ZMod 2, MvPolynomial.eval x p = 0) → PEqualNP.ProofComplexity.PCDerivable F d p := by
  classical
  intro σ F d p hF hd hvan
  set p' : MvPolynomial σ (ZMod 2) :=
    ∑ a ∈ p.support, monomial (mlin a) (p.coeff a) with hp'
  have hcoeff : ∀ a ∈ p.support, p.coeff a = 1 := by
    intro a ha
    have h0 : p.coeff a ≠ 0 := mem_support_iff.mp ha
    generalize p.coeff a = c at h0
    revert h0; revert c; decide
  have hder : PCDerivable (boolAxioms σ) d (p + p') := by
    have : p + p' = ∑ a ∈ p.support, (monomial a 1 + monomial (mlin a) 1) := by
      conv_lhs => rw [p.as_sum]
      rw [hp', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hcoeff a ha]
    rw [this]
    refine pcDerivable_sum _ _ fun a ha => boolDerivable_monomial d _ a rfl ?_
    exact (le_totalDegree ha).trans hd
  have hbool : ∀ x : σ → ZMod 2, ∀ f ∈ boolAxioms σ, eval x f = 0 := by
    rintro x f ⟨v, rfl⟩
    simp only [map_add, map_mul, eval_X]
    generalize x v = c
    revert c; decide
  have hp'0 : p' = 0 := by
    refine eq_zero_of_multilinear p' ?_ ?_
    · intro c hc v
      obtain ⟨a, -, hca⟩ := Finset.mem_biUnion.mp (support_sum hc)
      rw [support_monomial] at hca
      split_ifs at hca
      · simp at hca
      · rw [Finset.mem_singleton.mp hca, mlin_apply]; omega
    · intro x
      have h1 := pcDerivable_eval_eq_zero hder x (hbool x)
      rwa [map_add, hvan x, zero_add] at h1
  have hpp : p = p + p' := by rw [hp'0, add_zero]
  rw [hpp]
  refine pcDerivable_mono hder le_rfl ?_
  rintro f ⟨v, rfl⟩
  exact hF v

end ClauseSearchPC.Toolkit.BoolVanish

namespace ClauseSearchPC

open MvPolynomial PEqualNP.ProofComplexity ClauseSearchPC.Toolkit

variable {V : Type}

abbrev Poly (V : Type) := MvPolynomial V (ZMod 2)

private theorem degreeOnePlus (p : Poly V) : (1 + p).totalDegree ≤ p.totalDegree :=
  (totalDegree_add _ _).trans (by simp)

private theorem clauseDegree (C : Clause V) : (clausePoly C).totalDegree ≤ C.card := by
  classical
  unfold clausePoly
  have bound (l : Literal V) :
      (if l.2 = true then 1 + X l.1 else (X l.1 : Poly V)).totalDegree ≤ 1 := by
    split_ifs
    · exact (degreeOnePlus _).trans_eq (totalDegree_X _)
    · exact (totalDegree_X _).le
  calc
    _ ≤ ∑ l ∈ C, (if l.2 = true then 1 + X l.1 else (X l.1 : Poly V)).totalDegree :=
      totalDegree_finsetProd _ _
    _ ≤ ∑ _l ∈ C, 1 := Finset.sum_le_sum (fun l _ => bound l)
    _ = _ := by simp

private theorem addSelf (p : Poly V) : p + p = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]

noncomputable def allSatisfied (out : Finset (Clause V)) : Poly V :=
  ∏ cl ∈ out, (1 + clausePoly cl)

private theorem degreeAllSatisfied (out : Finset (Clause V)) (w : ℕ)
    (width : ∀ cl ∈ out, cl.card ≤ w) : (allSatisfied out).totalDegree ≤ w * out.card := by
  unfold allSatisfied
  calc
    _ ≤ ∑ cl ∈ out, (1 + clausePoly cl).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _cl ∈ out, w := Finset.sum_le_sum (fun cl mem =>
      (degreeOnePlus _).trans ((clauseDegree cl).trans (width cl mem)))
    _ = _ := by simp [Nat.mul_comm]

/-- Multiplying an indicator by the simultaneous clause-satisfaction
polynomial changes it by a bounded-degree consequence of those clauses. -/
private theorem replaceByIndicator (F : Set (Clause V)) (p : Poly V)
    (out : Finset (Clause V)) (w B : ℕ) (inside : ∀ cl ∈ out, cl ∈ F)
    (width : ∀ cl ∈ out, cl.card ≤ w) (budget : p.totalDegree + w * out.card ≤ B) :
    PCDerivable (cnfSystem F) B (p * allSatisfied out + p) := by
  classical
  induction out using Finset.induction_on with
  | empty =>
    simpa [allSatisfied, addSelf] using (PCDerivable.zero (F := cnfSystem F) (B := B))
  | @insert cl out new prior =>
    have widthTail c (hc : c ∈ out) := width c (Finset.mem_insert_of_mem hc)
    have widthHead := width cl (Finset.mem_insert_self cl out)
    rw [Finset.card_insert_of_notMem new, Nat.mul_succ] at budget
    have previous := prior (fun c hc => inside c (Finset.mem_insert_of_mem hc)) widthTail (by omega)
    have axiomCl : PCDerivable (cnfSystem F) B (clausePoly cl) :=
      .ax (Or.inr ⟨cl, inside cl (Finset.mem_insert_self cl out), rfl⟩)
        ((clauseDegree cl).trans (widthHead.trans (by omega)))
    have partDegree := (totalDegree_mul p (allSatisfied out)).trans
      (Nat.add_le_add_left (degreeAllSatisfied out w widthTail) _)
    have clauseBound := (clauseDegree cl).trans widthHead
    have added := pcDerivable_mul_left axiomCl (p * allSatisfied out)
    have extra := pcDerivable_mono added (max_le le_rfl (by omega)) subset_rfl
    rw [allSatisfied, Finset.prod_insert new, ← allSatisfied]
    have identity : p * ((1 + clausePoly cl) * allSatisfied out) + p =
        (p * allSatisfied out + p) + (p * allSatisfied out) * clausePoly cl := by ring
    rw [identity]
    exact .add previous extra

/-- Exact clause search on a partition with indicators of degree at most
`r`, using lists of up to `k` clauses of width `w`, refutes the CNF in
polynomial calculus of degree at most `r + w*k`. -/
theorem refuteFromIndicators {I : Type} (F : Set (Clause V)) (cells : Finset I)
    (indicator : I → Poly V) (out : I → Finset (Clause V)) (r w k : ℕ)
    (degree : ∀ i ∈ cells, (indicator i).totalDegree ≤ r)
    (width : ∀ i ∈ cells, ∀ cl ∈ out i, cl ∈ F ∧ cl.card ≤ w)
    (capacity : ∀ i ∈ cells, (out i).card ≤ k)
    (partition : ∀ x : V → ZMod 2, ∑ i ∈ cells, eval x (indicator i) = 1)
    (correct : ∀ i ∈ cells, ∀ x : V → ZMod 2, eval x (indicator i) = 1 →
      ∃ cl ∈ out i, eval x (clausePoly cl) = 1) : PCRefutable (cnfSystem F) (r + w*k) := by
  classical
  let B := r + w*k
  have boolean (v : V) : X v * X v + X v ∈ cnfSystem F := Or.inl ⟨v, rfl⟩
  have derive (i : I) (mem : i ∈ cells) : PCDerivable (cnfSystem F) B (indicator i) := by
    have localWidth cl (h : cl ∈ out i) := (width i mem cl h).2
    have count := Nat.mul_le_mul_left w (capacity i mem)
    have budget : (indicator i).totalDegree + w*(out i).card ≤ B := Nat.add_le_add (degree i mem) count
    let product := indicator i * allSatisfied (out i)
    have degreeProduct : product.totalDegree ≤ B :=
      (totalDegree_mul _ _).trans ((Nat.add_le_add_left (degreeAllSatisfied _ w localWidth) _).trans budget)
    have van (x : V → ZMod 2) : eval x product = 0 := by
      change eval x (indicator i * allSatisfied (out i)) = 0
      rw [map_mul]
      by_cases eq : eval x (indicator i) = 1
      · obtain ⟨cl, hit, hfalse⟩ := correct i mem x eq
        have outputZero : eval x (allSatisfied (out i)) = 0 := by
          rw [allSatisfied, map_prod]
          exact Finset.prod_eq_zero hit (by rw [map_add, map_one, hfalse]; decide)
        rw [outputZero, mul_zero]
      · have zero : eval x (indicator i) = 0 := by
          generalize eval x (indicator i) = a at eq ⊢
          revert a
          decide
        rw [zero, zero_mul]
    have zeroLine := BoolVanish.vanish_derivable V (cnfSystem F) B product boolean degreeProduct van
    have delta := replaceByIndicator F (indicator i) (out i) w B
      (fun cl h => (width i mem cl h).1) localWidth budget
    have result := PCDerivable.add delta zeroLine
    have cancel : product + indicator i + product = indicator i := calc
      _ = indicator i + (product + product) := by ac_rfl
      _ = _ := by rw [addSelf, add_zero]
    change PCDerivable (cnfSystem F) B (product + indicator i + product) at result
    rwa [cancel] at result
  let total := ∑ i ∈ cells, indicator i
  have deriveTotal : PCDerivable (cnfSystem F) B total := pcDerivable_sum cells indicator derive
  have totalDegreeBound : total.totalDegree ≤ r := totalDegree_finsetSum_le degree
  have vanished := BoolVanish.vanish_derivable V (cnfSystem F) B (total + 1) boolean
    ((totalDegree_add _ _).trans (max_le (totalDegreeBound.trans (Nat.le_add_right _ _)) (by simp)))
    (fun x => by change eval x ((∑ i ∈ cells, indicator i) + 1) = 0
                 rw [map_add, map_sum, map_one, partition x]; decide)
  have contradiction := PCDerivable.add deriveTotal vanished
  have cancel : total + (total + 1) = 1 := by rw [← add_assoc, addSelf, zero_add]
  rwa [cancel] at contradiction

private theorem bitCases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem productBit (a b : ZMod 2) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b
  decide

theorem clauseFalse (cl : Clause V) (x : V → ZMod 2) :
    eval x (clausePoly cl) = 1 ↔ ¬ ClauseSat (fun v => decide (x v = 1)) cl := by
  classical
  have factor (a : ZMod 2) (b : Bool) :
      (if b = true then 1 + a else a) = 1 ↔ decide (a = 1) ≠ b := by
    revert a b
    decide
  induction cl using Finset.induction_on with
  | empty => simp [clausePoly, ClauseSat]
  | @insert l cl fresh prev =>
    have head : eval x (if l.2 = true then 1 + X l.1 else (X l.1 : Poly V)) = 1 ↔
        decide (x l.1 = 1) ≠ l.2 := by
      rw [apply_ite (eval x)]
      simpa using factor (x l.1) l.2
    have insertSat : ClauseSat (fun v => decide (x v = 1)) (insert l cl) ↔
        decide (x l.1 = 1) = l.2 ∨ ClauseSat (fun v => decide (x v = 1)) cl := by
      simp only [ClauseSat, Finset.mem_insert]
      constructor
      · rintro ⟨a, (rfl | hit), value⟩
        · exact Or.inl value
        · exact Or.inr ⟨a, hit, value⟩
      · rintro (hit | ⟨a, mem, hit⟩)
        · exact ⟨l, Or.inl rfl, hit⟩
        · exact ⟨a, Or.inr mem, hit⟩
    have split : clausePoly (insert l cl) =
        (if l.2 = true then 1 + X l.1 else X l.1) * clausePoly cl := by
      simp only [clausePoly, Finset.prod_insert fresh]
    rw [split, map_mul, productBit]
    exact (and_congr head prev).trans (not_or.symm.trans (not_congr insertSat.symm))

noncomputable def affineCell (equations : List (Poly V)) : Poly V :=
  (equations.map fun p => 1 + p).prod

private theorem affineCellDegree (equations : List (Poly V))
    (degree : ∀ p ∈ equations, p.totalDegree ≤ 1) : (affineCell equations).totalDegree ≤ equations.length := by
  induction equations with
  | nil => simp [affineCell]
  | cons p equations prior =>
    have first := (degreeOnePlus p).trans (degree p (List.mem_cons_self ..))
    have rest := prior (fun q mem => degree q (List.mem_cons_of_mem _ mem))
    simpa only [affineCell, List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm] using
      ((totalDegree_mul (1+p) (affineCell equations)).trans (Nat.add_le_add first rest))

private theorem affineCellTruth (equations : List (Poly V)) (x : V → ZMod 2) :
    eval x (affineCell equations) = 1 ↔ ∀ p ∈ equations, eval x p = 0 := by
  have bit (a : ZMod 2) : 1+a = 1 ↔ a = 0 := by
    revert a
    decide
  induction equations with
  | nil => simp [affineCell]
  | cons p equations prior =>
    change eval x ((1+p)*affineCell equations) = 1 ↔ _
    rw [map_mul, productBit, map_add, map_one]
    simpa only [List.forall_mem_cons] using and_congr (bit (eval x p)) prior

/-- If every assignment belongs to a unique affine cell and the list for
that cell always contains a violated clause, the cell and list budgets
give a polynomial calculus degree bound. -/
theorem refuteFromAffinePartition {I : Type} (F : Set (Clause V)) (cells : Finset I)
    (equations : I → List (Poly V)) (out : I → Finset (Clause V)) (r w k : ℕ)
    (affine : ∀ i ∈ cells, ∀ p ∈ equations i, p.totalDegree ≤ 1)
    (codim : ∀ i ∈ cells, (equations i).length ≤ r)
    (width : ∀ i ∈ cells, ∀ cl ∈ out i, cl ∈ F ∧ cl.card ≤ w)
    (capacity : ∀ i ∈ cells, (out i).card ≤ k)
    (partition : ∀ x : V → ZMod 2, ∃! i : {j // j ∈ cells}, ∀ p ∈ equations i.val, eval x p = 0)
    (correct : ∀ i ∈ cells, ∀ x : V → ZMod 2, (∀ p ∈ equations i, eval x p = 0) →
      ∃ cl ∈ out i, ¬ ClauseSat (fun v => decide (x v = 1)) cl) :
    PCRefutable (cnfSystem F) (r + w*k) := by
  classical
  let indicator i := affineCell (equations i)
  refine refuteFromIndicators F cells indicator out r w k
    (fun i hi => (affineCellDegree _ (affine i hi)).trans (codim i hi)) width capacity ?_ ?_
  · intro x
    obtain ⟨⟨i, hi⟩, belongs, unique⟩ := partition x
    rw [Finset.sum_eq_single i]
    · exact (affineCellTruth _ x).mpr belongs
    · intro j hj diff
      rcases bitCases (eval x (indicator j)) with zero | one
      · exact zero
      · exact (diff (congrArg Subtype.val (unique ⟨j, hj⟩ ((affineCellTruth _ x).mp one)))).elim
    · exact (fun miss => (miss hi).elim)
  · intro i hi x one
    obtain ⟨cl, mem, notSat⟩ := correct i hi x ((affineCellTruth _ x).mp one)
    exact ⟨cl, mem, (clauseFalse cl x).mpr notSat⟩

section QuotientEquations

variable [Fintype V] [DecidableEq V]

noncomputable def linearPolynomial (l : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) : Poly V :=
  ∑ v, C (l (Pi.single v 1)) * X v

private theorem linearDegree (l : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    (linearPolynomial l).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro v _
  exact (totalDegree_mul _ _).trans (by simp)

private theorem evalLinear (l : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : V → ZMod 2) :
    eval x (linearPolynomial l) = l x := by
  classical
  have expands : (∑ v, x v • (Pi.single v 1 : V → ZMod 2)) = x := by
    ext u
    simp [Pi.single_apply, Pi.smul_apply]
  calc
    _ = l (∑ v, x v • (Pi.single v 1 : V → ZMod 2)) := by
      simp [linearPolynomial, mul_comm]
    _ = _ := congrArg l expands

/-- A coset has one linear equation per dimension of the quotient. -/
theorem equationsForTranslate (U : Submodule (ZMod 2) (V → ZMod 2)) (origin : V → ZMod 2) :
    ∃ equations : List (Poly V),
      equations.length = Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) ∧
      (∀ p ∈ equations, p.totalDegree ≤ 1) ∧
      ∀ x, (∀ p ∈ equations, eval x p = 0) ↔ x - origin ∈ U := by
  classical
  let basis := Module.finBasis (ZMod 2) ((V → ZMod 2) ⧸ U)
  let coord i := (basis.coord i).comp U.mkQ
  let equation i := linearPolynomial (coord i) - C (coord i origin)
  refine ⟨List.ofFn equation, by simp, ?_, ?_⟩
  · intro p mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact (totalDegree_sub_C_le _ _).trans (linearDegree _)
  · intro x
    have eqEval (i : Fin (Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U))) :
        eval x (equation i) = 0 ↔ coord i x = coord i origin := by
      simp [equation, evalLinear, sub_eq_zero]
    have quotient : U.mkQ x = U.mkQ origin ↔ x - origin ∈ U := by
      rw [← sub_eq_zero, ← map_sub]
      exact Submodule.Quotient.mk_eq_zero U
    rw [← quotient]
    constructor
    · intro all
      apply basis.repr.injective
      ext i
      exact (eqEval i).mp (all (equation i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · intro eq p mem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
      exact (eqEval i).mpr (congrArg (basis.coord i) eq)

theorem refuteFromCosets {I : Type} (F : Set (Clause V)) (cells : Finset I)
    (origin : I → V → ZMod 2) (U : I → Submodule (ZMod 2) (V → ZMod 2))
    (out : I → Finset (Clause V)) (r w k : ℕ)
    (codim : ∀ i ∈ cells, Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U i) ≤ r)
    (width : ∀ i ∈ cells, ∀ cl ∈ out i, cl ∈ F ∧ cl.card ≤ w)
    (capacity : ∀ i ∈ cells, (out i).card ≤ k)
    (partition : ∀ x, ∃! i : {j // j ∈ cells}, x - origin i.val ∈ U i.val)
    (correct : ∀ i ∈ cells, ∀ x, x - origin i ∈ U i →
      ∃ cl ∈ out i, ¬ ClauseSat (fun v => decide (x v = 1)) cl) :
    PCRefutable (cnfSystem F) (r + w*k) := by
  classical
  choose eqs length small truth using fun i : I => equationsForTranslate (U i) (origin i)
  exact refuteFromAffinePartition F cells eqs out r w k (fun i _ => small i)
    (fun i mem => (length i).trans_le (codim i mem)) width capacity
    (fun x => by simpa only [truth] using partition x)
    (fun i hi x all => correct i hi x ((truth i x).mp all))

omit [DecidableEq V] in
private theorem refineCodimension {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y]
    (U : Submodule (ZMod 2) (V → ZMod 2)) (M : (V → ZMod 2) →ₗ[ZMod 2] Y) :
    Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ (U ⊓ LinearMap.ker M)) =
      Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) +
        Module.finrank (ZMod 2) (LinearMap.range (M.comp U.subtype)) := by
  let M' := M.comp U.subtype
  let U' := U ⊓ LinearMap.ker M
  let into : U' →ₗ[ZMod 2] LinearMap.ker M' :=
    { toFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let iden := LinearEquiv.ofBijective into ⟨by
       intro z u eq
       exact Subtype.ext (congrArg (fun a : LinearMap.ker M' => a.val.val) eq), by
       intro z
       exact ⟨⟨z.val.val, ⟨z.val.property, z.property⟩⟩, rfl⟩⟩
  have first := U.finrank_quotient_add_finrank
  have refined := U'.finrank_quotient_add_finrank
  have rankNull := M'.finrank_range_add_finrank_ker
  have equal := LinearEquiv.finrank_eq iden
  change Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U') =
    Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) + Module.finrank (ZMod 2) (LinearMap.range M')
  omega

/-- Refine each coset by its message. The local rank of the message map is
the additional codimension, regardless of the message dimension. -/
theorem refuteFromPiecewiseMessages {I Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y]
    (F : Set (Clause V)) (cells : Finset I)
    (origin : I → V → ZMod 2) (U : I → Submodule (ZMod 2) (V → ZMod 2))
    (offset : I → Y) (M : I → (V → ZMod 2) →ₗ[ZMod 2] Y)
    (out : Y → Finset (Clause V)) (r s w k : ℕ)
    (codim : ∀ i ∈ cells, Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U i) ≤ r)
    (ranks : ∀ i ∈ cells, Module.finrank (ZMod 2) (LinearMap.range ((M i).comp (U i).subtype)) ≤ s)
    (partition : ∀ x, ∃! i : {j // j ∈ cells}, x - origin i.val ∈ U i.val)
    (width : ∀ i ∈ cells, ∀ x, x - origin i ∈ U i →
      ∀ cl ∈ out (offset i + M i (x - origin i)), cl ∈ F ∧ cl.card ≤ w)
    (capacity : ∀ i ∈ cells, ∀ x, x - origin i ∈ U i →
      (out (offset i + M i (x - origin i))).card ≤ k)
    (correct : ∀ i ∈ cells, ∀ x, x - origin i ∈ U i →
      ∃ cl ∈ out (offset i + M i (x - origin i)), ¬ ClauseSat (fun v => decide (x v = 1)) cl) :
    PCRefutable (cnfSystem F) (r + s + w*k) := by
  classical
  let word i (x : V → ZMod 2) := offset i + M i (x - origin i)
  let inputs i := (Finset.univ : Finset (V → ZMod 2)).filter fun x => x - origin i ∈ U i
  let refined := cells.biUnion fun i => (inputs i).image fun x => (i, word i x)
  have live (p : I × Y) : p ∈ refined ↔ p.1 ∈ cells ∧
      ∃ x, x - origin p.1 ∈ U p.1 ∧ word p.1 x = p.2 := by
    constructor
    · intro mem
      obtain ⟨i, hi, image⟩ := Finset.mem_biUnion.mp mem
      obtain ⟨x, xin, rfl⟩ := Finset.mem_image.mp image
      exact ⟨hi, x, (Finset.mem_filter.mp xin).2, rfl⟩
    · rintro ⟨hi, x, xin, eq⟩
      exact Finset.mem_biUnion.mpr ⟨p.1, hi, Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, xin⟩, Prod.ext rfl eq⟩⟩
  let J := {p : I × Y // p ∈ refined}
  have origins (p : J) : ∃ x, x - origin p.val.1 ∈ U p.val.1 ∧ word p.val.1 x = p.val.2 :=
    ((live p.val).mp p.property).2
  choose newOrigin originProperty using origins
  let newU (p : J) := U p.val.1 ⊓ LinearMap.ker (M p.val.1)
  have hits (p : J) (x : V → ZMod 2) : x - newOrigin p ∈ newU p ↔
      x - origin p.val.1 ∈ U p.val.1 ∧ word p.val.1 x = p.val.2 := by
    have translate : x - newOrigin p = (x - origin p.val.1) - (newOrigin p - origin p.val.1) := by abel
    have sameCoset : x - newOrigin p ∈ U p.val.1 ↔ x - origin p.val.1 ∈ U p.val.1 := by
      rw [translate]
      exact (U p.val.1).sub_mem_iff_left (originProperty p).1
    have sameWord : x - newOrigin p ∈ LinearMap.ker (M p.val.1) ↔ word p.val.1 x = p.val.2 := by
      rw [translate, LinearMap.mem_ker, map_sub, sub_eq_zero, ← (originProperty p).2]
      simp only [word, add_right_inj]
    exact and_congr sameCoset sameWord
  have firstMem (p : J) : p.val.1 ∈ cells := ((live p.val).mp p.property).1
  apply refuteFromCosets F (Finset.univ : Finset J) newOrigin newU (fun p => out p.val.2) (r+s) w k
  · intro p _
    change Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ (U p.val.1 ⊓ LinearMap.ker (M p.val.1))) ≤ r+s
    rw [refineCodimension]
    exact Nat.add_le_add (codim _ (firstMem p)) (ranks _ (firstMem p))
  · intro p _
    rw [← (originProperty p).2]
    exact width _ (firstMem p) _ (originProperty p).1
  · intro p _
    rw [← (originProperty p).2]
    exact capacity _ (firstMem p) _ (originProperty p).1
  · intro x
    obtain ⟨⟨i, hi⟩, inCell, unique⟩ := partition x
    let p : J := ⟨(i, word i x), (live _).mpr ⟨hi, x, inCell, rfl⟩⟩
    refine ⟨⟨p, Finset.mem_univ _⟩, (hits p x).mpr ⟨inCell, rfl⟩, ?_⟩
    intro q contains
    have ⟨contains0, wordEq⟩ := (hits q.val x).mp contains
    have idEq : q.val.val.1 = i := congrArg Subtype.val (unique ⟨q.val.val.1, firstMem q.val⟩ contains0)
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext idEq (wordEq.symm.trans (congrArg (fun j => word j x) idEq))
  · intro p _ x mem
    have ⟨old, eq⟩ := (hits p x).mp mem
    rw [← eq]
    exact correct _ (firstMem p) _ old

/-- A failed input extends to a whole affine set of failures. Besides the
cell and message constraints, each satisfied clause costs at most one
additional coordinate constraint. -/
theorem cosetAroundFailure {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y]
    (origin x₀ : V → ZMod 2) (U : Submodule (ZMod 2) (V → ZMod 2))
    (M : (V → ZMod 2) →ₗ[ZMod 2] Y) (out : Finset (Clause V))
    (mem : x₀ - origin ∈ U) (satisfied : ∀ cl ∈ out, ClauseSat (fun v => decide (x₀ v = 1)) cl) :
    ∃ W : Submodule (ZMod 2) (V → ZMod 2),
      Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ W) ≤
        Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ U) +
          Module.finrank (ZMod 2) (LinearMap.range (M.comp U.subtype)) + out.card ∧
      ∀ x, x - x₀ ∈ W → x - origin ∈ U ∧ M (x - origin) = M (x₀ - origin) ∧
        ∀ cl ∈ out, ClauseSat (fun v => decide (x v = 1)) cl := by
  classical
  have chooseLiteral (c : {cl // cl ∈ out}) :
      ∃ l ∈ c.val, decide (x₀ l.1 = 1) = l.2 := satisfied c.val c.property
  choose lit hit value using chooseLiteral
  let pins := Finset.univ.image fun c => (lit c).1
  have count : pins.card ≤ out.card := (Finset.card_image_le).trans_eq (by simp)
  let fix : (V → ZMod 2) →ₗ[ZMod 2] (pins → ZMod 2) :=
    LinearMap.pi fun v : pins => LinearMap.proj v.val
  let fiber := U ⊓ LinearMap.ker M
  let W := fiber ⊓ LinearMap.ker fix
  refine ⟨W, ?_, ?_⟩
  · have extra := Submodule.finrank_le (LinearMap.range (fix.comp fiber.subtype))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at extra
    change Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ (fiber ⊓ LinearMap.ker fix)) ≤ _
    rw [refineCodimension]
    change Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ (U ⊓ LinearMap.ker M)) + _ ≤ _
    rw [refineCodimension]
    exact Nat.add_le_add_left (extra.trans count) _
  · intro x hx
    obtain ⟨⟨inU, equal⟩, pinned⟩ := hx
    have split : x - origin = (x - x₀) + (x₀ - origin) := by abel
    have old : x - origin ∈ U := split ▸ U.add_mem inU mem
    have same : M (x - origin) = M (x₀ - origin) := by
      rw [split, map_add, LinearMap.mem_ker.mp equal, zero_add]
    refine ⟨old, same, fun cl hc => ?_⟩
    let c : {cl // cl ∈ out} := ⟨cl, hc⟩
    have inPins : (lit c).1 ∈ pins := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have fixed := congrFun (LinearMap.mem_ker.mp pinned) (⟨_, inPins⟩ : pins)
    have atBit : x (lit c).1 = x₀ (lit c).1 := sub_eq_zero.mp fixed
    exact ⟨lit c, hit c, by simpa only [atBit] using value c⟩

end QuotientEquations

end ClauseSearchPC

#print axioms ClauseSearchPC.refuteFromPiecewiseMessages
#print axioms ClauseSearchPC.cosetAroundFailure
