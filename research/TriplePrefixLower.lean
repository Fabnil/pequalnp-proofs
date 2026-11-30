import TripleEndpoint

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.MetaComplexity (L019)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)

private theorem cb_truth_table {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Cb (Fin n) (5*2^n-4) f := by
  induction n with
  | zero =>
    apply Cb.congr (Cb.const (f (fun _ => false)))
    intro X
    exact congrArg f (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have yes := Cmp.sel Fin.succ (ih (fun x => f (Fin.cons true x)))
    have no := Cmp.sel Fin.succ (ih (fun x => f (Fin.cons false x)))
    have built := Cb.mux (Cb.var (0 : Fin (n+1))) yes no
    apply Cb.congr (built.mono (by
      rw [pow_succ]
      have positive : 0 < (2 : ℕ)^n := by positivity
      omega))
    intro X
    change (if X 0 then f (Fin.cons true (Fin.tail X)) else f (Fin.cons false (Fin.tail X))) = f X
    rw [← Fin.cons_self_tail X]
    simp only [Fin.cons_zero,Fin.tail_cons]
    cases X 0 <;> rfl

/-- A polynomial family of triples yields ordinary SAT search by
extracting one exact selector at each prefix position. -/
theorem in_PPoly_of_prefix_triples {L : Language Bool} {b g : Polynomial ℕ}
    (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool)
    (check : ∀ n, ChecksWitness (g.eval n) (V n))
    (spec : ∀ n (x : Fin n → Bool), List.ofFn x ∈ L ↔ ∃ w, V n x w = true)
    (bound : PolynomialPrefixTriples V) : L ∈ PPoly := by
  classical
  obtain ⟨q,fits⟩ := bound
  let X : Polynomial ℕ := Polynomial.X
  let arity := 12*(X+b)+5
  let per := (X+b)+2*(q+arity)+5
  let result := 17+b*per+g
  refine ⟨result,(L019 result.eval L).mpr (fun n => ?_)⟩
  by_cases enough : 3 ≤ n
  · let m := n+b.eval n
    obtain ⟨p,t,shape,near,atLength⟩ := fits n enough
    have large : 3 ≤ m := by omega
    have each (i : Fin (b.eval n)) := fixedPivot_of_checkpointTriple large shape (atLength i)
    choose d safe small using each
    obtain ⟨f,selector,works⟩ := selector_of_prefixBranch_separators d safe small
    have decision := Cb.comp selector.keep (check n)
    obtain ⟨C,fan,size,eval⟩ := hasCircuitSize_of_cb decision
    refine ⟨_,fun x => ((spec n x).trans ⟨works x,fun accepted => ⟨f x,accepted⟩⟩).symm,C,fan,size.trans ?_,eval⟩
    have arityBound : 6*m+p ≤ arity.eval n := by simpa [arity,X,m] using near
    have nots : t ≤ 6*m+p := by have := Nat.lt_two_pow_self (n := t); omega
    have pEval : per.eval n = m+2*(q.eval n+arity.eval n)+5 := by simp [per,X,m]
    have extract : fixedPivotSeparatorBudget m t (q.eval n) ≤ per.eval n := by
      unfold fixedPivotSeparatorBudget
      rw [pEval]
      have := nots.trans arityBound
      omega
    have total := Nat.mul_le_mul_left (b.eval n) extract
    change 1+b.eval n*fixedPivotSeparatorBudget m t (q.eval n)+g.eval n+1 ≤ result.eval n
    have rEval : result.eval n = 17+b.eval n*per.eval n+g.eval n := by simp [result]
    omega
  · let f (x : Fin n → Bool) := decide (List.ofFn x ∈ L)
    obtain ⟨C,fan,size,eval⟩ := hasCircuitSize_of_cb (cb_truth_table f)
    have cap : (2 : ℕ)^n ≤ 4 := Nat.pow_le_pow_right (by decide) (by omega : n ≤ 2)
    refine ⟨f,fun x => by simp [f],C,fan,size.trans ?_,eval⟩
    have rEval : result.eval n = 17+b.eval n*per.eval n+g.eval n := by simp [result]
    omega

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
