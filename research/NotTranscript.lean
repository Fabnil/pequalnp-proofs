import PEqualNP.Defs.NotBracket

namespace PEqualNP.ResolutionCover.SliceComparator.NotTranscript

open PEqualNP.CircuitLowerBounds

attribute [local instance] lineDegreeGateOpDecEq

/-- The value appended by a gate in the ordinary circuit evaluator. -/
def gateValue (g : Gate) (x : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => x.getD i false)

/-- The bit read by a NOT gate, with the evaluator's default for an empty input list. -/
def notProbe (g : Gate) (x : List Bool) : Bool :=
  (g.inputs.map fun i => x.getD i false).headD false

theorem notProbe_eq_getD (g : Gate) (x : List Bool) (fallback : ℕ)
    (zero : x.getD fallback false = false) :
    notProbe g x = x.getD (g.inputs.headD fallback) false := by
  cases g with
  | mk op inputs =>
    cases inputs with
    | nil => simpa [notProbe] using zero.symm
    | cons i inputs => simp [notProbe]

theorem gateValue_of_not (g : Gate) (x : List Bool) (h : g.op = .not) :
    gateValue g x = !notProbe g x := by
  simp [gateValue, notProbe, h, GateOp.eval]

theorem wires_cons (g : Gate) (gs : List Gate) (o : ℕ) (x : List Bool) :
    (Circuit.mk (g :: gs) o).wires x = (Circuit.mk gs o).wires (x ++ [gateValue g x]) :=
  rfl

def gateCount (gs : List Gate) : ℕ := NotBracket.notCount ⟨gs, 0⟩

theorem gateCount_eq_notCount (C : Circuit) : gateCount C.gates = NotBracket.notCount C := rfl

@[simp] theorem gateCount_nil : gateCount [] = 0 := rfl

theorem gateCount_cons_not (g : Gate) (gs : List Gate) (h : g.op = .not) :
    gateCount (g :: gs) = gateCount gs + 1 := by
  simp [gateCount, NotBracket.notCount, h]

theorem gateCount_cons_other (g : Gate) (gs : List Gate) (h : g.op ≠ .not) :
    gateCount (g :: gs) = gateCount gs := by
  simp [gateCount, NotBracket.notCount, h]

/-- The bits read by the NOT gates during ordinary evaluation, in gate order. -/
def actualTranscript : List Gate → List Bool → List Bool
  | [], _ => []
  | g :: gs, x =>
      let tail := actualTranscript gs (x ++ [gateValue g x])
      if g.op = .not then notProbe g x :: tail else tail

/-- Evaluate with NOT outputs fixed by the pattern, returning the probes and all final wires. -/
def frozenTranscript : List Gate → List Bool → List Bool → List Bool × List Bool
  | [], x, _ => ([], x)
  | g :: gs, x, pattern =>
      if g.op = .not then
        let tail := frozenTranscript gs (x ++ [!pattern.headD false]) pattern.tail
        (notProbe g x :: tail.1, tail.2)
      else
        frozenTranscript gs (x ++ [gateValue g x]) pattern

/-- Compare probes to a pattern lexicographically and use `tie` at equality. -/
def compareTranscript : List Bool → List Bool → Bool → Bool
  | p :: ps, b :: bs, tie =>
      if b then p && compareTranscript ps bs tie else p || compareTranscript ps bs tie
  | _, _, tie => tie

@[simp] theorem actualTranscript_length (gs : List Gate) (x : List Bool) :
    (actualTranscript gs x).length = gateCount gs := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : g.op = .not
    · simp [actualTranscript, h, ih, gateCount_cons_not g gs h]
    · simp [actualTranscript, h, ih, gateCount_cons_other g gs h]

@[simp] theorem frozenTranscript_length (gs : List Gate) (x pattern : List Bool) :
    (frozenTranscript gs x pattern).1.length = gateCount gs := by
  induction gs generalizing x pattern with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : g.op = .not
    · simp [frozenTranscript, h, ih, gateCount_cons_not g gs h]
    · simp [frozenTranscript, h, ih, gateCount_cons_other g gs h]

@[simp] theorem frozenWires_length (gs : List Gate) (x pattern : List Bool) :
    (frozenTranscript gs x pattern).2.length = x.length + gs.length := by
  induction gs generalizing x pattern with
  | nil => simp [frozenTranscript]
  | cons g gs ih =>
    by_cases h : g.op = .not <;> simp [frozenTranscript, h, ih] <;> omega

theorem frozenWires_extension (gs : List Gate) (x pattern : List Bool) :
    ∃ tail, (frozenTranscript gs x pattern).2 = x ++ tail := by
  induction gs generalizing x pattern with
  | nil => exact ⟨[], by simp [frozenTranscript]⟩
  | cons g gs ih =>
    by_cases h : g.op = .not
    · obtain ⟨tail, ht⟩ := ih (x ++ [!pattern.headD false]) pattern.tail
      exact ⟨(!pattern.headD false) :: tail,
        by simpa [frozenTranscript, h, List.append_assoc] using ht⟩
    · obtain ⟨tail, ht⟩ := ih (x ++ [gateValue g x]) pattern
      exact ⟨gateValue g x :: tail, by simpa [frozenTranscript, h, List.append_assoc] using ht⟩

theorem frozen_wires_of_transcript_eq (gs : List Gate) (x pattern : List Bool)
    (equal : actualTranscript gs x = pattern) (o : ℕ) :
    (frozenTranscript gs x pattern).2 = (Circuit.mk gs o).wires x := by
  subst pattern
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : g.op = .not
    · simpa [actualTranscript, frozenTranscript, h, wires_cons, gateValue_of_not g x h] using
        ih (x ++ [!notProbe g x])
    · simpa [actualTranscript, frozenTranscript, h, wires_cons] using
        ih (x ++ [gateValue g x])

/-- The two comparisons can only use their tail bits if the actual transcript is the pattern. -/
theorem compare_frozen_with_tails (gs : List Gate) (x pattern : List Bool)
    (length : pattern.length = gateCount gs) {frozenTail actualTail : Bool}
    (tie : actualTranscript gs x = pattern → frozenTail = actualTail) :
    compareTranscript (frozenTranscript gs x pattern).1 pattern frozenTail =
      compareTranscript (actualTranscript gs x) pattern actualTail := by
  induction gs generalizing x pattern with
  | nil =>
    have empty : pattern = [] := List.length_eq_zero_iff.mp (by simpa using length)
    subst pattern
    exact tie rfl
  | cons g gs ih =>
    by_cases h : g.op = .not
    · cases pattern with
      | nil => simp [gateCount_cons_not g gs h] at length
      | cons b rest =>
        have remaining : rest.length = gateCount gs := by
          simpa [gateCount_cons_not g gs h] using length
        by_cases same : notProbe g x = b
        · subst b
          have tieRest : actualTranscript gs (x ++ [!notProbe g x]) = rest →
              frozenTail = actualTail := by
            intro eq
            apply tie
            simp [actualTranscript, h, gateValue_of_not g x h, eq]
          have compareRest := ih (x ++ [!notProbe g x]) rest remaining tieRest
          simp [frozenTranscript, h, actualTranscript, gateValue_of_not g x h,
            compareTranscript, compareRest]
        · cases hp : notProbe g x <;> cases b <;>
            simp_all [frozenTranscript, actualTranscript, compareTranscript]
    · have remaining : pattern.length = gateCount gs := by
        simpa [gateCount_cons_other g gs h] using length
      have tieRest : actualTranscript gs (x ++ [gateValue g x]) = pattern →
          frozenTail = actualTail := by
        intro eq
        exact tie (by simpa [actualTranscript, h] using eq)
      simpa [actualTranscript, frozenTranscript, h] using
        ih (x ++ [gateValue g x]) pattern remaining tieRest

theorem compare_frozen (gs : List Gate) (x pattern : List Bool)
    (length : pattern.length = gateCount gs) (tail : Bool) :
    compareTranscript (frozenTranscript gs x pattern).1 pattern tail =
      compareTranscript (actualTranscript gs x) pattern tail :=
  compare_frozen_with_tails gs x pattern length (fun _ => rfl)

theorem compare_frozen_eval (C : Circuit) (x pattern : List Bool)
    (length : pattern.length = gateCount C.gates) :
    compareTranscript (frozenTranscript C.gates x pattern).1 pattern
        ((frozenTranscript C.gates x pattern).2.getD C.output false) =
      compareTranscript (actualTranscript C.gates x) pattern (C.eval x) := by
  apply compare_frozen_with_tails C.gates x pattern length
  intro equal
  simpa [Circuit.eval] using
    congrArg (fun wires => wires.getD C.output false)
      (frozen_wires_of_transcript_eq C.gates x pattern equal C.output)

end PEqualNP.ResolutionCover.SliceComparator.NotTranscript
