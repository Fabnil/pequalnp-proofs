import TraceFormula
import TraceRebase

namespace PEqualNP.SparseDegree.TraceAccept

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.SparseTriples (Formula Satisfies occurrences)

def lengths (n : Nat) (C : Circuit) (h : Fin (TraceFormula.clauseCount C + 1)) : Nat :=
  Fin.lastCases 1 (TraceFormula.lengths n C) h

@[simp] theorem lengths_castSucc (n : Nat) (C : Circuit) (h : Fin (TraceFormula.clauseCount C)) :
    lengths n C h.castSucc = TraceFormula.lengths n C h := by
  simp [lengths]

@[simp] theorem lengths_last (n : Nat) (C : Circuit) :
    lengths n C (Fin.last (TraceFormula.clauseCount C)) = 1 := by
  simp [lengths]

/-- The Tseitin clauses followed by the unit clause on the designated output. -/
def acceptFormula (n : Nat) (C : Circuit) (out : C.output < n+C.size) :
    Formula (n+C.size) (TraceFormula.clauseCount C+1) (lengths n C) :=
  Fin.lastCases (motive := fun h => Fin (lengths n C h) → Fin (n+C.size) × Bool)
    (fun _ => (⟨C.output,out⟩,true))
    (fun h j => TraceFormula.formula n C h (Fin.cast (lengths_castSucc n C h) j))

@[simp] theorem acceptFormula_castSucc (n : Nat) (C : Circuit) (out : C.output < n+C.size)
    (h : Fin (TraceFormula.clauseCount C)) (j : Fin (lengths n C h.castSucc)) :
    acceptFormula n C out h.castSucc j =
      TraceFormula.formula n C h (Fin.cast (lengths_castSucc n C h) j) := by
  simp [acceptFormula]

@[simp] theorem acceptFormula_last (n : Nat) (C : Circuit) (out : C.output < n+C.size)
    (j : Fin (lengths n C (Fin.last (TraceFormula.clauseCount C)))) :
    acceptFormula n C out (Fin.last (TraceFormula.clauseCount C)) j = (⟨C.output,out⟩,true) := by
  simp [acceptFormula]

theorem occurrences_le (n : Nat) (C : Circuit) : occurrences (lengths n C) ≤ 7*C.size+1 := by
  unfold occurrences
  rw [Fin.sum_univ_castSucc]
  simp only [lengths_castSucc, lengths_last]
  exact Nat.add_le_add_right (TraceFormula.occurrences_le n C) 1

theorem lengths_positive (n : Nat) (C : Circuit) (h : Fin (TraceFormula.clauseCount C+1)) :
    0 < lengths n C h := by
  refine Fin.lastCases (by simp) (fun j => ?_) h
  exact (lengths_castSucc n C j).symm ▸ TraceFormula.lengths_positive n C j

theorem satisfies_old_and_out {n : Nat} {C : Circuit} (out : C.output < n+C.size)
    (X Y : Fin (n+C.size) → Bool) :
    Satisfies (TraceFormula.pins n C) (acceptFormula n C out) X Y ↔
      Satisfies (TraceFormula.pins n C) (TraceFormula.formula n C) X Y ∧ Y ⟨C.output,out⟩ = true := by
  constructor
  · intro sat
    refine ⟨⟨sat.1,fun h => ?_⟩,?_⟩
    · obtain ⟨j,hj⟩ := sat.2 h.castSucc
      exact ⟨Fin.cast (lengths_castSucc n C h) j,by simpa only [acceptFormula_castSucc] using hj⟩
    · obtain ⟨j,hj⟩ := sat.2 (Fin.last (TraceFormula.clauseCount C))
      simpa only [acceptFormula_last] using hj
  · rintro ⟨sat,accept⟩
    refine ⟨sat.1,fun h => Fin.lastCases ?_ (fun j => ?_) h⟩
    · exact ⟨Fin.cast (lengths_last n C).symm 0,by simpa only [acceptFormula_last] using accept⟩
    · obtain ⟨a,ha⟩ := sat.2 j
      exact ⟨Fin.cast (lengths_castSucc n C j).symm a,
        by simpa only [acceptFormula_castSucc, Fin.cast_cast, Fin.cast_eq_self] using ha⟩

theorem satisfies_iff {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (out : C.output < n+C.size) (X Y : Fin (n+C.size) → Bool) :
    Satisfies (TraceFormula.pins n C) (acceptFormula n C out) X Y ↔
      traceSelector n C X ⟨C.output,out⟩ = true ∧ Y = traceSelector n C X := by
  rw [satisfies_old_and_out]
  constructor
  · rintro ⟨sat,accept⟩
    have eq : Y = traceSelector n C X := TraceFormula.satisfying_trace fan back X Y sat
    exact ⟨eq ▸ accept,eq⟩
  · rintro ⟨accept,rfl⟩
    exact ⟨TraceFormula.satisfies_trace fan back X,accept⟩

theorem output_eq_eval {n : Nat} {C : Circuit} (out : C.output < n+C.size)
    (X : Fin (n+C.size) → Bool) :
    traceSelector n C X ⟨C.output,out⟩ =
      C.eval (List.ofFn fun i : Fin n => X (Fin.castAdd C.size i)) := rfl

theorem unique_of_accept {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (out : C.output < n+C.size) (X : Fin (n+C.size) → Bool)
    (accept : traceSelector n C X ⟨C.output,out⟩ = true) :
    ∃! Y, Satisfies (TraceFormula.pins n C) (acceptFormula n C out) X Y :=
  ⟨traceSelector n C X,(satisfies_iff fan back out X _).mpr ⟨accept,rfl⟩,
    fun Y h => ((satisfies_iff fan back out X Y).mp h).2⟩

theorem unsat_of_reject {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (out : C.output < n+C.size) (X : Fin (n+C.size) → Bool)
    (reject : traceSelector n C X ⟨C.output,out⟩ = false) :
    ¬ ∃ Y, Satisfies (TraceFormula.pins n C) (acceptFormula n C out) X Y := by
  rintro ⟨Y,h⟩
  have yes := ((satisfies_iff fan back out X Y).mp h).1
  simp [reject] at yes

end PEqualNP.SparseDegree.TraceAccept
