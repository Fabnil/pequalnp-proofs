import RankGuardReverse
import CriticalCutCompiler
import CriticalCutCircuit
import CriticalParityPath
import PaddedCircuitBridge

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n r s : ℕ}

/-- Extract a circuit for the parity-graph cut at a critical arity. -/
theorem criticalCut_of_negationComputes {f : (Fin n → Bool) → Bool}
    (shape : n+1 = 2*2^r) (bottom : f (fun _ => false) = true) (top : f (fun _ => true) = false)
    (compiled : NegationComputes s r f) :
    ∃ c, CriticalCut f c ∧ Cb (Fin n) (criticalCutCircuitBudget n (2*(s+r)+3)) c := by
  obtain ⟨R,mono,rises,cap,thresholds,guards⟩ := monotone_rank_guards_of_negationComputes compiled
  exact ⟨criticalCutOfRank f R,criticalCutOfRank_valid f R bottom top shape mono rises cap,
    cb_criticalCutOfRank R f (fun i => (thresholds i).toCb) (fun i => (guards i).toCb)⟩

private theorem exists_cb {n : ℕ} (f : (Fin n → Bool) → Bool) : ∃ g, Cb (Fin n) g f := by
  induction n with
  | zero =>
    refine ⟨1,Cb.congr (Cb.const (f (fun _ => false))) ?_⟩
    intro X
    exact congrArg f (funext fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨g1,one⟩ := ih (fun y => f (Fin.cons true y))
    obtain ⟨g0,off⟩ := ih (fun y => f (Fin.cons false y))
    have high := Cmp.sel Fin.succ one
    have low := Cmp.sel Fin.succ off
    refine ⟨_,Cb.congr (Cb.mux (Cb.var (0 : Fin (n+1))) high low) ?_⟩
    intro X
    change (if X 0 then f (Fin.cons true (Fin.tail X)) else f (Fin.cons false (Fin.tail X))) = f X
    rw [← Fin.cons_self_tail X]
    simp only [Fin.cons_zero,Fin.tail_cons]
    cases X 0 <;> rfl

/-- At the critical arity and endpoint values, feasibility of the NOT
budget is exactly the absence of an alternating bottom-to-top chain. -/
theorem exists_negationComputes_iff_no_parity_path {f : (Fin n → Bool) → Bool}
    (shape : n+1 = 2*2^r) (bottom : f (fun _ => false) = true) (top : f (fun _ => true) = false) :
    (∃ s, NegationComputes s r f) ↔ ¬ ParityReach f (fun _ => false) (fun _ => true) := by
  constructor
  · rintro ⟨s,compiled⟩
    obtain ⟨c,cut,_⟩ := criticalCut_of_negationComputes shape bottom top compiled
    exact (exists_criticalCut_iff_no_parity_path f).mp ⟨c,cut⟩
  · intro noPath
    obtain ⟨c,cut⟩ := (exists_criticalCut_iff_no_parity_path f).mpr noPath
    obtain ⟨_,source⟩ := exists_cb f
    obtain ⟨_,classifier⟩ := exists_cb c
    exact ⟨_,negation_compiles_of_criticalCut shape le_rfl bottom cut source classifier⟩

end PEqualNP.ResolutionCover.SliceComparator
