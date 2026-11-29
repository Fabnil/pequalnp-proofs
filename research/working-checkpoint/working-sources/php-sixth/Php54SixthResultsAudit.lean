import PEqualNP.Outside.L_meta_9237
import Php54SixthPrefix

namespace PnpResearch.Php54SixthResults

open PEqualNP.ProofComplexity PEqualNP.Search
open PnpResearch.Php54EarlyUnits (Big SmallerLowerBound)
open PnpResearch.Php54Placement
  (MatchingTriple CornerTriple OffAxis frame corner_extra_first matching_extra_first matching_no_two_extras)
open PnpResearch.Php54SixthPrefix (hasNegative)

private theorem upstreamAdmissible {V : Type} (A : Literal V → Prop) (cs : List (Clause V))
    (h : PnpResearch.Php54EarlyUnits.admissible A cs) :
    PEqualNP.Outside.L_meta_9237.admissible A cs := by
  induction cs with
  | nil => trivial
  | cons C cs ih =>
    rw [PnpResearch.Php54EarlyUnits.admissible] at h
    rw [PEqualNP.Outside.L_meta_9237.admissible]
    exact ⟨ih h.1, h.2⟩

private theorem smallerGrid : SmallerLowerBound := by
  intro cs semantic empty
  refine PEqualNP.Outside.L_meta_9237.smallLength ?_ empty
  intro A ok base
  exact upstreamAdmissible A cs (semantic A ok base)

/-- At most three of the five steps before a sixth-step positive unit contain any negative literal. -/
theorem negative_steps {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older)) :
    (older.filter hasNegative).length ≤ 3 :=
  PnpResearch.Php54SixthPrefix.negative_step_count smallerGrid size run

theorem frames_separate {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older))
    {C D : Clause Big} (memC : C ∈ older) (memD : D ∈ older) (ne : C ≠ D)
    {a b : Big} (negA : (a, false) ∈ C) (negB : (b, false) ∈ D) :
    Disjoint (frame u a) (frame u b) :=
  PnpResearch.Php54SixthPrefix.negative_frames_disjoint smallerGrid size run memC memD ne negA negB

/-- Representatives of three distinct earlier negative-bearing clauses form a matching or a corner. -/
theorem three_negative_clauses {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older))
    {C D E : Clause Big} (memC : C ∈ older) (memD : D ∈ older) (memE : E ∈ older)
    (neCD : C ≠ D) (neCE : C ≠ E) (neDE : D ≠ E)
    {a b c : Big} (negA : (a, false) ∈ C) (negB : (b, false) ∈ D) (negC : (c, false) ∈ E) :
    MatchingTriple u a b c ∨ CornerTriple u a b c :=
  PnpResearch.Php54SixthPrefix.classify_three_negative_clauses smallerGrid size run
    memC memD memE neCD neCE neDE negA negB negC

theorem corner_unique_first {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older))
    {C D E : Clause Big} (memC : C ∈ older) (memD : D ∈ older) (memE : E ∈ older)
    (neCD : C ≠ D) (neCE : C ≠ E)
    {a b c v : Big} (negB : (b, false) ∈ D) (negC : (c, false) ∈ E)
    (negV : (v, false) ∈ C) (shape : CornerTriple u a b c) :
    v = a :=
  corner_extra_first shape
    (frames_separate size run memC memD neCD negV negB)
    (frames_separate size run memC memE neCE negV negC)

theorem matching_extra_location {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older))
    {C D E : Clause Big} (memC : C ∈ older) (memD : D ∈ older) (memE : E ∈ older)
    (neCD : C ≠ D) (neCE : C ≠ E)
    {a b c v : Big} (negB : (b, false) ∈ D) (negC : (c, false) ∈ E)
    (negV : (v, false) ∈ C) (hv : v ≠ a) (shape : MatchingTriple u a b c) :
    OffAxis u v ∧ v.2 = a.2 ∧ v.1 ≠ a.1 ∧ v.1 ≠ b.1 ∧ v.1 ≠ c.1 :=
  matching_extra_first shape
    (frames_separate size run memC memD neCD negV negB)
    (frames_separate size run memC memE neCE negV negC) hv

theorem matching_only_one_clause_with_extra {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older))
    {C D E : Clause Big} (memC : C ∈ older) (memD : D ∈ older) (memE : E ∈ older)
    (neCD : C ≠ D) (neCE : C ≠ E) (neDE : D ≠ E)
    {a b c v w : Big} (negA : (a, false) ∈ C) (negB : (b, false) ∈ D) (negC : (c, false) ∈ E)
    (negV : (v, false) ∈ C) (negW : (w, false) ∈ D) (hv : v ≠ a) (hw : w ≠ b)
    (shape : MatchingTriple u a b c) : False :=
  matching_no_two_extras shape hv hw
    (frames_separate size run memC memD neCD negV negB)
    (frames_separate size run memC memE neCE negV negC)
    (frames_separate size run memD memC neCD.symm negW negA)
    (frames_separate size run memD memE neDE negW negC)
    (frames_separate size run memC memD neCD negV negW)

/-- A negative unit within a five-step history excludes distinct negative cells in its row and column. -/
theorem negative_unit_separation {older : List (Clause Big)}
    (size : older.length ≤ 5) (run : IsRUPRun (PHP 5 4) older)
    {v w : Big} (unit : {(v, false)} ∈ older) {D : Clause Big}
    (memD : D ∈ older) (negative : (w, false) ∈ D) (different : w ≠ v) :
    w.1 ≠ v.1 ∧ w.2 ≠ v.2 :=
  PnpResearch.Php54SixthPrefix.negative_unit_separation smallerGrid size run unit memD negative different

theorem corner_excludes_unit {u a b c : Big} {older : List (Clause Big)}
    (size : older.length ≤ 5) (run : IsRUPRun (PHP 5 4) older)
    {C D E : Clause Big} (memC : C ∈ older) (memD : D ∈ older) (memE : E ∈ older)
    (negA : (a, false) ∈ C) (negB : (b, false) ∈ D) (negC : (c, false) ∈ E)
    (shape : CornerTriple u a b c) :
    ∀ v ∈ ({a, b, c} : Finset Big), ({(v, false)} : Clause Big) ∉ older :=
  PnpResearch.Php54SixthPrefix.corner_excludes_unit smallerGrid size run
    memC memD memE negA negB negC shape

end PnpResearch.Php54SixthResults

#print axioms PnpResearch.Php54SixthResults.negative_steps

#print axioms PnpResearch.Php54SixthResults.frames_separate

#print axioms PnpResearch.Php54SixthResults.three_negative_clauses

#print axioms PnpResearch.Php54SixthResults.corner_unique_first

#print axioms PnpResearch.Php54SixthResults.matching_extra_location

#print axioms PnpResearch.Php54SixthResults.matching_only_one_clause_with_extra

#print axioms PnpResearch.Php54SixthResults.negative_unit_separation

#print axioms PnpResearch.Php54SixthResults.corner_excludes_unit
