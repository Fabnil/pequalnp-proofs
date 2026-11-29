import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
