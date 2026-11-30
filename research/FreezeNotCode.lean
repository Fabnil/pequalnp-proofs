import RankGuardCircuit
import NotTranscript

namespace PEqualNP.ResolutionCover.SliceComparator.NotTranscript

open PEqualNP.CircuitLowerBounds (Circuit Gate GateOp lineDegreeGateOpDecEq)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196 (Build)

attribute [local instance] lineDegreeGateOpDecEq

variable {w : ℕ}

private def frozenConstant (b : Bool) : Gate :=
  ⟨if b then .or else .and,[]⟩

/-- Freeze each NOT gate to the negation of its designated input bit.
Keeping a constant gate in its old position preserves all wire addresses. -/
def freezeNotCode : List Gate → List Bool → List Gate
  | [], _ => []
  | g::gs, pattern =>
    if g.op = .not then frozenConstant (pattern.headD false) :: freezeNotCode gs pattern.tail
    else g :: freezeNotCode gs pattern

@[simp] theorem freezeNotCode_length (gs : List Gate) (pattern : List Bool) :
    (freezeNotCode gs pattern).length = gs.length := by
  induction gs generalizing pattern with
  | nil => rfl
  | cons g gs ih =>
    by_cases neg : g.op = .not <;> simp [freezeNotCode,neg,ih]

private theorem freezeNotCode_inputs {gs : List Gate} (pattern : List Bool) (j : ℕ)
    (i : ℕ) (read : i ∈ (gateAt ⟨freezeNotCode gs pattern,0⟩ j).inputs) :
    i ∈ (gateAt ⟨gs,0⟩ j).inputs := by
  induction gs generalizing j pattern with
  | nil => simpa only [freezeNotCode] using read
  | cons g gs ih =>
    by_cases neg : g.op = .not
    · cases j with
      | zero => simp [freezeNotCode,neg,gateAt,frozenConstant] at read
      | succ j => exact ih pattern.tail j (by simpa [freezeNotCode,neg,gateAt] using read)
    · cases j with
      | zero => simpa [freezeNotCode,neg,gateAt] using read
      | succ j => exact ih pattern j (by simpa [freezeNotCode,neg,gateAt] using read)

theorem freezeNotCode_readsBack {C : Circuit} (back : ReadsBack w C) (pattern : List Bool) :
    ReadsBack w ⟨freezeNotCode C.gates pattern,0⟩ := by
  intro j live i read
  exact back j (by simpa using live) i (freezeNotCode_inputs pattern j i read)

theorem freezeNotCode_monotone {C : Circuit} (fan : FanInTwo C) (pattern : List Bool) :
    Monotone2 ⟨freezeNotCode C.gates pattern,0⟩ := by
  obtain ⟨gs,out⟩ := C
  change FanInTwo ⟨gs,out⟩ at fan
  change Monotone2 ⟨freezeNotCode gs pattern,0⟩
  induction gs generalizing pattern with
  | nil => simp [freezeNotCode,Monotone2]
  | cons g gs ih =>
    have tail : FanInTwo ⟨gs,out⟩ := fun h present => fan h (List.mem_cons_of_mem _ present)
    by_cases neg : g.op = .not
    · intro h present
      simp only [freezeNotCode,ite_eq_left neg,List.mem_cons] at present
      rcases present with rfl | present
      · cases pattern.headD false <;> simp [frozenConstant]
      · exact ih pattern.tail tail h present
    · intro h present
      simp only [freezeNotCode,ite_eq_right neg,List.mem_cons] at present
      rcases present with rfl | present
      · obtain ⟨shape,arity⟩ := fan h List.mem_cons_self
        exact ⟨by simpa [neg] using shape,arity⟩
      · exact ih pattern tail h present

def frozenStock (C : Circuit) (fan : FanInTwo C) (back : ReadsBack w C)
    (pattern : List Bool) : Build w where
  gates := freezeNotCode C.gates pattern
  back := freezeNotCode_readsBack back pattern
  fan := fun g live =>
    let h := freezeNotCode_monotone fan pattern g live
    ⟨by
      rcases (show g.op = .and ∨ g.op = .or from by simpa using h.1) with eq | eq <;> simp [eq],
      h.2⟩

@[simp] theorem frozenStock_cost (C : Circuit) (fan : FanInTwo C) (back : ReadsBack w C)
    (pattern : List Bool) : (frozenStock C fan back pattern).cost = C.size :=
  freezeNotCode_length C.gates pattern

@[simp] theorem frozenStock_nots (C : Circuit) (fan : FanInTwo C) (back : ReadsBack w C)
    (pattern : List Bool) : (frozenStock C fan back pattern).nots = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro g present
  have legal := (freezeNotCode_monotone fan pattern g present).1
  rcases (show g.op = .and ∨ g.op = .or from by simpa using legal) with eq | eq <;> simp [eq]

/-- Read the first input of each NOT in evaluation order. A nullary NOT
uses the designated false wire as its input. -/
def notInputPorts : List Gate → ℕ → List ℕ
  | [], _ => []
  | g::gs, fallback =>
    if g.op = .not then g.inputs.headD fallback :: notInputPorts gs fallback
    else notInputPorts gs fallback

theorem notInputPorts_length (gs : List Gate) (fallback : ℕ) :
    (notInputPorts gs fallback).length = gateCount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases neg : g.op = .not
    · simp [notInputPorts,neg,ih,gateCount_cons_not g gs neg]
    · simp [notInputPorts,neg,ih,gateCount_cons_other g gs neg]

private theorem readsBack_tail {g : Gate} {gs : List Gate} (back : ReadsBack w ⟨g::gs,0⟩) :
    ReadsBack (w+1) ⟨gs,0⟩ := by
  intro j live i read
  have below := back (j+1) (by simpa using live) i (by simpa [gateAt] using read)
  omega

private theorem first_probe_live {g : Gate} {gs : List Gate} {fallback : ℕ}
    (back : ReadsBack w ⟨g::gs,0⟩) (fallbackLive : fallback < w) :
    g.inputs.headD fallback < w := by
  cases ins : g.inputs with
  | nil => simpa [ins] using fallbackLive
  | cons a rest => simpa [ins] using back 0 (by simp) a (by simp [gateAt,ins])

theorem notInputPorts_valid {gs : List Gate} {fallback : ℕ}
    (back : ReadsBack w ⟨gs,0⟩) (fallbackLive : fallback < w) :
    ∀ i ∈ notInputPorts gs fallback, i < w + gs.length := by
  induction gs generalizing w with
  | nil => simp [notInputPorts]
  | cons g gs ih =>
    intro i used
    have tailValid (used : i ∈ notInputPorts gs fallback) : i < w+(g::gs).length := by
      have bound := ih (readsBack_tail back) (by omega) i used
      simp only [List.length_cons]
      omega
    by_cases neg : g.op = .not
    · simp only [notInputPorts,ite_eq_left neg,List.mem_cons] at used
      rcases used with rfl | used
      · exact (first_probe_live back fallbackLive).trans_le (Nat.le_add_right _ _)
      · exact tailValid used
    · exact tailValid (by simpa [notInputPorts,neg] using used)

theorem freezeNotCode_wires (gs : List Gate) (x pattern : List Bool) :
    (Circuit.mk (freezeNotCode gs pattern) 0).wires x = (frozenTranscript gs x pattern).2 := by
  induction gs generalizing x pattern with
  | nil => rfl
  | cons g gs ih =>
    by_cases neg : g.op = .not
    · have value : gateValue (frozenConstant (pattern.headD false)) x = !pattern.headD false := by
        cases pattern.headD false <;> simp [frozenConstant,gateValue,GateOp.eval]
      simpa only [freezeNotCode,frozenTranscript,ite_eq_left neg,wires_cons,value] using
        ih (x++[!pattern.headD false]) pattern.tail
    · simpa only [freezeNotCode,frozenTranscript,ite_eq_right neg,wires_cons] using
        ih (x++[gateValue g x]) pattern

/-- Each probe retains the value it had at the time of its original NOT. -/
theorem frozenTranscript_probes {gs : List Gate} {x : List Bool} {fallback : ℕ}
    (back : ReadsBack x.length ⟨gs,0⟩) (fallbackLive : fallback < x.length)
    (fallbackLow : x.getD fallback false = false) (pattern : List Bool) :
    (notInputPorts gs fallback).map (fun i => (frozenTranscript gs x pattern).2.getD i false) =
      (frozenTranscript gs x pattern).1 := by
  induction gs generalizing x pattern with
  | nil => rfl
  | cons g gs ih =>
    have extend {b : Bool} : ReadsBack (x++[b]).length ⟨gs,0⟩ := by
      simpa only [List.length_append,List.length_singleton] using readsBack_tail back
    have live {b : Bool} : fallback < (x++[b]).length := by
      simp only [List.length_append,List.length_singleton]
      omega
    have low {b : Bool} : (x++[b]).getD fallback false = false :=
      (Build.getD_append_left fallbackLive false).trans fallbackLow
    by_cases neg : g.op = .not
    · simp only [notInputPorts,frozenTranscript,ite_eq_left neg,List.map_cons]
      let y := x++[!pattern.headD false]
      have tail := ih (x := y) extend live low pattern.tail
      have port := first_probe_live back fallbackLive
      obtain ⟨other,ext⟩ := frozenWires_extension gs y pattern.tail
      have head : (frozenTranscript gs y pattern.tail).2.getD (g.inputs.headD fallback) false =
          notProbe g x := by
        rw [ext,show y++other = x++([!pattern.headD false]++other) by simp [y,List.append_assoc],
          Build.getD_append_left port]
        exact (notProbe_eq_getD g x fallback fallbackLow).symm
      exact congrArg₂ List.cons head tail
    · simpa only [notInputPorts,frozenTranscript,ite_eq_right neg] using
        ih (x := x++[gateValue g x]) extend live low pattern

end PEqualNP.ResolutionCover.SliceComparator.NotTranscript
