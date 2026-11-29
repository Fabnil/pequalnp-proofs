import PEqualNP.Defs
import Mathlib.Data.List.OfFn

namespace PEqualNP.Outside.L_meta_3040.L3040Aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

-- The gate and list sanitization below adapts the corresponding private lemmas from L-meta-25534.
private def cleanGate (cur : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.or => ⟨GateOp.or, g.inputs.filter (fun i => decide (i < cur))⟩
  | GateOp.and => if g.inputs.all (fun i => decide (i < cur)) then g else ⟨GateOp.or, []⟩
  | _ => g

private def cleanGates (cur : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs => cleanGate cur g :: cleanGates (cur + 1) gs

private theorem cleanGates_length (cur : ℕ) (gs : List Gate) :
    (cleanGates cur gs).length = gs.length := by
  induction gs generalizing cur with
  | nil => rfl
  | cons g gs ih => simp [cleanGates, ih]

private theorem cleanGate_mono2 (cur : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (cleanGate cur g).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      (cleanGate cur g).inputs.length ≤ 2 := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop
  · rw [cleanGate, hop]
    split_ifs
    · exact ⟨by simp [hop], hlen⟩
    · exact ⟨by simp, by simp⟩
  · rw [cleanGate, hop]
    refine ⟨by simp, ?_⟩
    exact le_trans (List.length_filter_le _ _) hlen

private theorem cleanGates_mono2 (cur : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ cleanGates cur gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing cur with
  | nil => intro g hg; simp [cleanGates] at hg
  | cons g gs ih =>
    intro g' hg'
    simp only [cleanGates, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact cleanGate_mono2 cur g (hgs g (by simp))
    · exact ih (cur + 1) (fun g'' h => hgs g'' (by simp [h])) g' hg'

private theorem cleanGate_wf (cur : ℕ) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    ∀ i ∈ (cleanGate cur g).inputs, i < cur := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop
  · rw [cleanGate, hop]
    split_ifs with hall
    · intro i hi
      simp only [List.all_eq_true, decide_eq_true_iff] at hall
      exact hall i hi
    · intro i hi; simp at hi
  · rw [cleanGate, hop]
    intro i hi
    simp only [List.mem_filter, decide_eq_true_iff] at hi
    exact hi.2

private theorem cleanGates_wf (cur : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    ∀ j (hj : j < (cleanGates cur gs).length), ∀ i ∈ ((cleanGates cur gs)[j]).inputs, i < cur + j := by
  induction gs generalizing cur with
  | nil => intro j hj; simp [cleanGates] at hj
  | cons g gs ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [cleanGates, List.getElem_cons_zero, Nat.add_zero]
      exact cleanGate_wf cur g (hgs g (by simp))
    | succ j =>
      simp only [cleanGates, List.getElem_cons_succ]
      intro i hi
      have h1 := ih (cur + 1) (fun g' h => hgs g' (by simp [h])) j (by simpa [cleanGates] using hj) i hi
      omega

private theorem cleanGate_eval (w : List Bool) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    (cleanGate w.length g).op.eval ((cleanGate w.length g).inputs.map (fun i => w.getD i false)) =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop
  · by_cases hall : (g.inputs.all fun i => decide (i < w.length)) = true
    · simp only [cleanGate, hop, ite_eq_left hall]
    · simp only [cleanGate, hop, ite_eq_right hall, GateOp.eval, List.map_nil, List.any_nil,
        List.all_map, Function.comp_apply, id]
      symm
      rw [Bool.eq_false_iff]
      intro htrue
      rw [List.all_eq_true] at htrue
      simp only [List.all_eq_true, decide_eq_true_iff, not_forall] at hall
      obtain ⟨i, hi, hge⟩ := hall
      have h1 : w.getD i false = true := by simpa using htrue i hi
      have h2 := List.getD_eq_default w false (Nat.not_lt.1 hge)
      rw [h2] at h1
      exact Bool.noConfusion h1
  · simp only [cleanGate, hop, GateOp.eval, List.any_map, Function.comp_apply, id]
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, List.mem_filter, decide_eq_true_iff, Function.comp_apply, id_eq]
    constructor
    · rintro ⟨i, ⟨hi, _⟩, hwi⟩
      exact ⟨i, hi, hwi⟩
    · rintro ⟨i, hi, hwi⟩
      refine ⟨i, ⟨hi, ?_⟩, hwi⟩
      by_contra hge
      have h2 := List.getD_eq_default w false (Nat.not_lt.1 hge)
      rw [h2] at hwi
      exact Bool.noConfusion hwi

private theorem cleanGates_wires (gs : List Gate)
    (allowed : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (w : List Bool) :
    (Circuit.mk (cleanGates w.length gs) 0).wires w = (Circuit.mk gs 0).wires w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have op := allowed g (List.mem_cons_self ..)
    let next := w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]
    change (Circuit.mk (cleanGates (w.length + 1) gs) 0).wires
      (w ++ [(cleanGate w.length g).op.eval
        ((cleanGate w.length g).inputs.map (fun i => w.getD i false))]) =
        (Circuit.mk gs 0).wires next
    rw [cleanGate_eval w g op]
    have width : w.length + 1 = next.length := by simp [next]
    rw [width]
    exact ih (fun g hg => allowed g (List.mem_cons_of_mem _ hg)) next

private theorem cleanMonotone (m : ℕ) (C : Circuit) (mono : Monotone2 C) :
    ∃ D : Circuit, Monotone2 D ∧ ReadsBack m D ∧
      circuitFun m D = circuitFun m C ∧ D.size = C.size := by
  let D : Circuit := ⟨cleanGates m C.gates, C.output⟩
  have allowed := fun g (here : g ∈ C.gates) => (mono g here).1
  refine ⟨D, cleanGates_mono2 m C.gates mono, ?_, ?_, ?_⟩
  · intro j hj i hi
    have gate : gateAt D j = (cleanGates m C.gates)[j]'hj := by
      simp [gateAt, D, List.getD_eq_getElem?_getD, hj]
    rw [gate] at hi
    exact cleanGates_wf m C.gates allowed j hj i hi
  · funext x
    have wires := cleanGates_wires C.gates allowed (List.ofFn x)
    simp only [List.length_ofFn] at wires
    exact congrArg (fun values => values.getD C.output false) wires
  · exact cleanGates_length m C.gates

/-- A globally minimum monotone circuit can be chosen with only backward reads. -/
theorem minimalReadsBack (m : ℕ) (C : Circuit) (mono : Monotone2 C) :
    ∃ D, IsMinimalMonoCircuit m D ∧ ReadsBack m D ∧
      circuitFun m D = circuitFun m C ∧ D.size ≤ C.size := by
  classical
  let candidate (k : ℕ) :=
    ∃ Q : Circuit, Monotone2 Q ∧ circuitFun m Q = circuitFun m C ∧ Q.size = k
  have existsSize : ∃ k, candidate k := ⟨C.size, C, mono, rfl, rfl⟩
  obtain ⟨Q, monoQ, funQ, sizeQ⟩ := Nat.find_spec existsSize
  obtain ⟨D, monoD, backD, funD, sizeD⟩ := cleanMonotone m Q monoQ
  have same : circuitFun m D = circuitFun m C := funD.trans funQ
  have minimal : IsMinimalMonoCircuit m D := by
    refine ⟨monoD, ?_⟩
    intro R monoR funR
    have eligible : candidate R.size := ⟨R, monoR, funR.trans same, rfl⟩
    exact sizeD.le.trans (sizeQ.le.trans (Nat.find_min' existsSize eligible))
  have initial : candidate C.size := ⟨C, mono, rfl, rfl⟩
  exact ⟨D, minimal, backD, same, sizeD.le.trans (sizeQ.le.trans (Nat.find_min' existsSize initial))⟩

#print axioms minimalReadsBack
end PEqualNP.Outside.L_meta_3040.L3040Aux
