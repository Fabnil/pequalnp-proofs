import MinPlusMonotoneThreshold
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.CircuitLowerBounds (GateOp)
open PEqualNP.MetaComplexity (Monotone2 FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (run val Good fa_run_length fa_run_append fa_val_append fa_good_snoc fa_val_snoc)

private abbrev BooleanGate := PEqualNP.CircuitLowerBounds.Gate
private abbrev BooleanCircuit := PEqualNP.CircuitLowerBounds.Circuit

private def shiftedWire (base extra i : ℕ) : ℕ :=
  if i < base then i else i+extra

private def shiftedGate (base extra : ℕ) (g : BooleanGate) : BooleanGate :=
  ⟨g.op, g.inputs.map (shiftedWire base extra)⟩

private theorem shiftedWire_lt (base extra j i : ℕ) (valid : i < base+j) :
    shiftedWire base extra i < base+extra+j := by
  unfold shiftedWire
  split <;> omega

private theorem read_insert (x middle tail : List Bool) (i : ℕ) :
    ((x ++ middle) ++ tail).getD (shiftedWire x.length middle.length i) false =
      (x ++ tail).getD i false := by
  by_cases raw : i < x.length
  · have before : i < (x ++ middle).length := by simp only [List.length_append]; omega
    rw [shiftedWire, ite_eq_left raw, List.getD_append _ _ _ _ before]
    simp only [List.getD_append _ _ _ _ raw]
  · have after : (x ++ middle).length ≤ i+middle.length := by simp only [List.length_append]; omega
    rw [shiftedWire, ite_eq_right raw, List.getD_append_right _ _ _ _ after,
      List.getD_append_right _ _ _ _ (Nat.le_of_not_gt raw)]
    simp only [List.length_append, show i+middle.length-(x.length+middle.length) = i-x.length by omega]

private theorem run_has_prefix (gs : List BooleanGate) (x : List Bool) :
    ∃ tail, run gs x = x ++ tail := by
  induction gs generalizing x with
  | nil => exact ⟨[],by simp [run]⟩
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun i => x.getD i false)
    obtain ⟨tail, result⟩ := ih (x ++ [b])
    refine ⟨b :: tail, ?_⟩
    change run gs (x ++ [b]) = _
    simpa only [List.append_assoc, List.singleton_append] using result

private theorem run_with_insert (gs : List BooleanGate) (x middle tail : List Bool) :
    ∃ out, run gs (x ++ tail) = x ++ out ∧
      run (gs.map (shiftedGate x.length middle.length)) ((x ++ middle) ++ tail) =
        (x ++ middle) ++ out := by
  induction gs generalizing tail with
  | nil => exact ⟨tail,rfl,rfl⟩
  | cons g gs ih =>
    let w := x ++ tail
    let w' := (x ++ middle) ++ tail
    let g' := shiftedGate x.length middle.length g
    let b := g.op.eval (g.inputs.map fun i => w.getD i false)
    have same : g'.op.eval (g'.inputs.map fun i => w'.getD i false) = b := by
      simp only [g', shiftedGate, List.map_map, b]
      apply congrArg g.op.eval
      apply List.map_congr_left
      exact fun i _ => read_insert x middle tail i
    obtain ⟨out, left, right⟩ := ih (tail ++ [b])
    refine ⟨out,?_,?_⟩
    · change run gs ((x ++ tail) ++ [b]) = _
      rw [List.append_assoc]
      exact left
    · change run (gs.map (shiftedGate x.length middle.length))
        (w' ++ [g'.op.eval (g'.inputs.map fun i => w'.getD i false)]) = _
      rw [same]
      simpa only [w', List.append_assoc] using right

private def mergedGates (d : ℕ) (A B : BooleanCircuit) : List BooleanGate :=
  A.gates ++ B.gates.map (shiftedGate d A.size)

private theorem mergedGates_length (d : ℕ) (A B : BooleanCircuit) :
    (mergedGates d A B).length = A.size+B.size := by
  simp [mergedGates, PEqualNP.CircuitLowerBounds.Circuit.size]

private theorem merged_reads (d : ℕ) (A B : BooleanCircuit) (backA : ReadsBack d A) (backB : ReadsBack d B) :
    ReadsBack d ⟨mergedGates d A B,0⟩ := by
  intro j before i read
  change j < (mergedGates d A B).length at before
  change i ∈ ((mergedGates d A B).getD j ⟨.or,[]⟩).inputs at read
  by_cases prior : j < A.gates.length
  · unfold mergedGates at read
    rw [List.getD_append _ _ _ _ prior] at read
    exact backA j prior i read
  · let k := j-A.gates.length
    have beyond : A.gates.length ≤ j := Nat.le_of_not_gt prior
    have inside : k < B.gates.length := by
      simp only [mergedGates, List.length_append, List.length_map] at before
      omega
    have mapped : k < (B.gates.map (shiftedGate d A.size)).length := by simpa using inside
    unfold mergedGates at read
    rw [List.getD_append_right _ _ _ _ beyond, List.getD_eq_getElem _ _ mapped, List.getElem_map] at read
    obtain ⟨p, used, rfl⟩ := List.mem_map.mp read
    have bounds := backB k inside p (by simpa only [gateAt,List.getD_eq_getElem _ _ inside] using used)
    have moved := shiftedWire_lt d A.size k p bounds
    change shiftedWire d A.gates.length p < d+A.gates.length+k at moved
    change shiftedWire d A.gates.length p < d+j
    omega

private theorem merged_mono (d : ℕ) (A B : BooleanCircuit) (monoA : Monotone2 A) (monoB : Monotone2 B) :
    Monotone2 ⟨mergedGates d A B,0⟩ := by
  intro g mem
  change g ∈ A.gates ++ B.gates.map (shiftedGate d A.size) at mem
  rcases List.mem_append.mp mem with left | right
  · exact monoA g left
  · obtain ⟨old,used,rfl⟩ := List.mem_map.mp right
    simpa only [shiftedGate,List.length_map] using monoB old used

private theorem mono_fan (C : BooleanCircuit) (mono : Monotone2 C) : FanInTwo C := by
  intro g mem
  obtain ⟨kind,arity⟩ := mono g mem
  have op : g.op = .and ∨ g.op = .or := by simpa using kind
  exact ⟨by rcases op with h | h <;> simp [h],arity⟩

private theorem merged_value_right (A B : BooleanCircuit) (x : List Bool) :
    val (mergedGates x.length A B) x (shiftedWire x.length A.size B.output) = B.eval x := by
  obtain ⟨middle, initial⟩ := run_has_prefix A.gates x
  have length : middle.length = A.size := by
    have sizes := congrArg List.length initial
    rw [fa_run_length, List.length_append] at sizes
    change middle.length = A.gates.length
    omega
  obtain ⟨out, original, shifted⟩ := run_with_insert B.gates x middle []
  simp only [List.append_nil] at original shifted
  change (run (mergedGates x.length A B) x).getD (shiftedWire x.length A.size B.output) false =
    (run B.gates x).getD B.output false
  rw [mergedGates, fa_run_append, initial, ← length, shifted, original]
  exact read_insert x middle out B.output

private def lastOr (d : ℕ) (A B : BooleanCircuit) : BooleanGate :=
  ⟨.or,[A.output,shiftedWire d A.size B.output]⟩

private def circuitOr (d : ℕ) (A B : BooleanCircuit) : BooleanCircuit :=
  ⟨mergedGates d A B ++ [lastOr d A B], d+(mergedGates d A B).length⟩

private theorem circuitOr_fits {n a b : ℕ} {A B : BooleanCircuit} (fitA : Admissible n a A)
    (fitB : Admissible n b B) (monoA : Monotone2 A) (monoB : Monotone2 B) :
    Admissible n (a+b+1) (circuitOr (n+2) A B) ∧ Monotone2 (circuitOr (n+2) A B) := by
  let gs := mergedGates (n+2) A B
  let g := lastOr (n+2) A B
  have mono := merged_mono (n+2) A B monoA monoB
  have good : Good (n+2) gs := ⟨mono_fan ⟨gs,0⟩ mono, merged_reads (n+2) A B fitA.2.1 fitB.2.1⟩
  have back : ∀ i∈g.inputs, i < n+2+gs.length := by
    intro i used
    simp only [g,lastOr,List.mem_cons,List.not_mem_nil,or_false] at used
    rw [show gs.length = A.size+B.size from mergedGates_length _ _ _]
    rcases used with rfl | rfl
    · exact fitA.2.2.1.trans_le (by omega)
    · simpa only [Nat.add_assoc] using shiftedWire_lt (n+2) A.size B.size B.output fitB.2.2.1
  have final := fa_good_snoc (n+2) gs g good (by simp [g,lastOr]) (by simp [g,lastOr]) back
  have size : (circuitOr (n+2) A B).size = A.size+B.size+1 := by
    simp only [circuitOr, PEqualNP.CircuitLowerBounds.Circuit.size, List.length_append, List.length_singleton]
    rw [mergedGates_length]
    rfl
  refine ⟨⟨final.1,final.2,?_,?_⟩,?_⟩
  · change n+2+gs.length < n+2+(gs ++ [g]).length
    simp
  · rw [size]
    have left := fitA.2.2.2
    have right := fitB.2.2.2
    omega
  · intro gate mem
    change gate ∈ gs ++ [g] at mem
    rcases List.mem_append.mp mem with original | last
    · exact mono gate original
    · obtain rfl := List.mem_singleton.mp last
      simp [g,lastOr]

private theorem circuitOr_eval {n a : ℕ} {A : BooleanCircuit} (B : BooleanCircuit)
    (fitA : Admissible n a A) (X : Fin n → Bool) :
    (circuitOr (n+2) A B).eval (input X) = (A.eval (input X) || B.eval (input X)) := by
  let x := input X
  let gs := mergedGates (n+2) A B
  let g := lastOr (n+2) A B
  have len : x.length = n+2 := by simp [x,input]
  have left : val gs x A.output = A.eval x :=
    fa_val_append (n+2) A.gates _ x A.output len fitA.2.2.1
  have right : val gs x (shiftedWire (n+2) A.size B.output) = B.eval x := by
    simpa only [len, gs] using merged_value_right A B x
  change val (gs ++ [g]) x (n+2+gs.length) = (A.eval x || B.eval x)
  rw [fa_val_snoc (n+2) gs g x len]
  simp only [g,lastOr,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,
    Bool.or_false,left,right]

private theorem monotone_decides_or {n a b : ℕ} {p q : (Fin n → Bool) → Prop}
    (left : MonotoneDecides a p) (right : MonotoneDecides b q) :
    MonotoneDecides (a+b+1) (fun X => p X ∨ q X) := by
  obtain ⟨A,fitA,monoA,valueA⟩ := left
  obtain ⟨B,fitB,monoB,valueB⟩ := right
  obtain ⟨fit,mono⟩ := circuitOr_fits fitA fitB monoA monoB
  refine ⟨circuitOr (n+2) A B,fit,mono,fun X => ?_⟩
  rw [circuitOr_eval B fitA X, Bool.or_eq_true, valueA X, valueB X]

private theorem monotone_decides_false (n : ℕ) : MonotoneDecides 0 (fun _ : Fin n → Bool => False) := by
  let K : BooleanCircuit := ⟨[],n⟩
  have fit : Admissible n 0 K := by
    refine ⟨?_,?_,?_,le_rfl⟩
    · intro g mem; simp [K] at mem
    · intro j before; simp [K] at before
    · change n < n+2+0
      omega
  have mono : Monotone2 K := by intro g member; simp [K] at member
  refine ⟨K,fit,mono,fun X => ?_⟩
  change (List.ofFn X ++ [false,true]).getD n false = true ↔ False
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

private theorem monotone_decides_list_exists {ι : Type*} {n a : ℕ}
    (rows : List ι) (f : ι → (Fin n → Bool) → Prop)
    (each : ∀ i ∈ rows, MonotoneDecides a (f i)) :
    MonotoneDecides (rows.length*(a+1)) (fun X => ∃ i∈rows, f i X) := by
  induction rows with
  | nil => simpa using monotone_decides_false n
  | cons i rest ih =>
    have one := each i (List.mem_cons_self)
    have many := ih (fun j present => each j (List.mem_cons_of_mem _ present))
    obtain ⟨D,fit,mono,correct⟩ := monotone_decides_or one many
    have budget := fit.2.2.2
    have size : D.size ≤ (i::rest).length*(a+1) := by
      simp only [List.length_cons, Nat.succ_mul]
      omega
    refine ⟨D,⟨fit.1,fit.2.1,fit.2.2.1,size⟩,mono,fun X => (correct X).trans ?_⟩
    constructor
    · rintro (head | ⟨j,mem,found⟩)
      · exact ⟨i,List.mem_cons_self,head⟩
      · exact ⟨j,List.mem_cons_of_mem _ mem,found⟩
    · rintro ⟨j,mem,found⟩
      rcases List.mem_cons.mp mem with rfl | later
      · exact Or.inl found
      · exact Or.inr ⟨j,later,found⟩

/-- Disjoin a finite family of monotone tests with one extra gate per test.
All tests read the same original input, including its constant wires. -/
theorem monotone_decides_exists {ι : Type*} [Fintype ι] {n a : ℕ}
    (f : ι → (Fin n → Bool) → Prop) (each : ∀ i, MonotoneDecides a (f i)) :
    MonotoneDecides (Fintype.card ι*(a+1)) (fun X => ∃ i, f i X) := by
  classical
  simpa using monotone_decides_list_exists (Finset.univ : Finset ι).toList f (fun i _ => each i)

end PEqualNP.ResolutionCover.MinPlus
