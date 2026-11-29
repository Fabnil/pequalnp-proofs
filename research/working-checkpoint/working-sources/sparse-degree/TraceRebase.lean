import SparseBase

namespace PEqualNP.SparseDegree

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

def traceSelector (n : Nat) (C : Circuit) (X : Fin (n+C.size) → Bool) :
    Fin (n+C.size) → Bool :=
  fun j => (C.wires (List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i)))).getD j.val false

private def moveWire (n extra i : Nat) : Nat := if i < n then i else i + extra

private def moveGate (n extra : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (moveWire n extra)⟩

private def moveCircuit (n extra : Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (moveGate n extra), 0⟩

private theorem move_size (n extra : Nat) (C : Circuit) :
    (moveCircuit n extra C).size = C.size := by
  simp [Circuit.size, moveCircuit]

private theorem shifted_getD (xs extra tail : List Bool) (i : Nat) :
    (xs ++ (extra ++ tail)).getD (moveWire xs.length extra.length i) false =
      (xs ++ tail).getD i false := by
  by_cases raw : i < xs.length
  · rw [moveWire, ite_eq_left raw, List.getD_append _ _ _ _ raw, List.getD_append _ _ _ _ raw]
  · rw [moveWire, ite_eq_right raw]
    have h₀ : xs.length ≤ i := by omega
    have h₁ : xs.length ≤ i + extra.length := by omega
    have h₂ : extra.length ≤ i + extra.length - xs.length := by omega
    rw [List.getD_append_right _ _ _ _ h₁, List.getD_append_right _ _ _ _ h₂,
      List.getD_append_right _ _ _ _ h₀]
    congr 1
    omega

private def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem align_folds (gs : List Gate) (xs extra tail : List Bool) :
    ∃ result : List Bool, gs.foldl appendGate (xs ++ tail) = xs ++ result ∧
      (gs.map (moveGate xs.length extra.length)).foldl appendGate (xs ++ (extra ++ tail)) =
        xs ++ (extra ++ result) := by
  induction gs generalizing tail with
  | nil => exact ⟨tail,rfl,rfl⟩
  | cons g gs ih =>
    let val := g.op.eval (g.inputs.map fun i => (xs ++ tail).getD i false)
    have agree : (moveGate xs.length extra.length g).op.eval
        ((moveGate xs.length extra.length g).inputs.map
          fun i => (xs ++ (extra ++ tail)).getD i false) = val := by
      simp only [moveGate, List.map_map, val]
      congr 2
      exact funext (shifted_getD xs extra tail)
    obtain ⟨result, old, moved⟩ := ih (tail ++ [val])
    refine ⟨result, ?_, ?_⟩
    · simpa only [List.foldl_cons, appendGate, List.append_assoc, val] using old
    · simpa only [List.map_cons, List.foldl_cons, appendGate, agree, List.append_assoc] using moved

private theorem moved_wires (C : Circuit) (xs extra : List Bool) (i : Nat) :
    ((moveCircuit xs.length extra.length C).wires (xs ++ extra)).getD
      (moveWire xs.length extra.length i) false = (C.wires xs).getD i false := by
  obtain ⟨result, old, moved⟩ := align_folds C.gates xs extra []
  have old' : C.wires xs = xs ++ result := by
    change C.gates.foldl appendGate xs = _
    simpa only [List.append_nil] using old
  have moved' : (moveCircuit xs.length extra.length C).wires (xs ++ extra) =
      xs ++ (extra ++ result) := by
    change (C.gates.map (moveGate xs.length extra.length)).foldl appendGate (xs ++ extra) = _
    simpa only [List.append_nil] using moved
  rw [old', moved']
  exact shifted_getD xs extra result i

private theorem moved_fan (n extra : Nat) {C : Circuit} (fan : FanInTwo C) :
    FanInTwo (moveCircuit n extra C) := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact ⟨(fan a ha).1, by simpa [moveGate] using (fan a ha).2⟩

private theorem moved_back {n : Nat} (extra : Nat) {C : Circuit} (back : ReadsBack n C) :
    ReadsBack (n+extra) (moveCircuit n extra C) := by
  intro j hj i hi
  have old : j < C.gates.length := by simpa [moveCircuit] using hj
  have gate : gateAt (moveCircuit n extra C) j = moveGate n extra (gateAt C j) := by
    have hnew : j < (C.gates.map (moveGate n extra)).length := by simpa using old
    simp only [gateAt, moveCircuit, List.getD_eq_getElem _ _ hnew,
      List.getD_eq_getElem _ _ old, List.getElem_map]
  rw [gate] at hi
  obtain ⟨other, used, rfl⟩ := List.mem_map.mp hi
  have bound := back j old other used
  unfold moveWire
  split_ifs <;> omega

theorem trace_selector_circuit {n : Nat} {C : Circuit}
    (fan : FanInTwo C) (back : ReadsBack n C) : BitCircuit (traceSelector n C) C.size := by
  let C' := moveCircuit n (C.size+2) C
  have size : C'.size = C.size := move_size _ _ _
  have admissible : Admissible (n+C.size) C.size C' := by
    refine ⟨moved_fan _ _ fan, ?_, ?_, size.le⟩
    · simpa only [Nat.add_assoc] using moved_back (C.size+2) back
    · change 0 < n+C.size+2+C'.size
      omega
  let tap (j : Fin (n+C.size)) : Fin (n+C.size+2+C'.size) :=
    ⟨moveWire n (C.size+2) j.val, by
      have bound := j.isLt
      unfold moveWire
      split_ifs <;> omega⟩
  refine ⟨C',admissible,tap,fun X j => ?_⟩
  let xs := List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i))
  let extra := List.ofFn (fun i : Fin C.size => X (Fin.natAdd n i)) ++ [false,true]
  have hxs : xs.length = n := by simp [xs]
  have hextra : extra.length = C.size+2 := by simp [extra]
  have hinput : input X = xs ++ extra := by
    rw [input, List.ofFn_add, List.append_assoc]
    rfl
  have align := moved_wires C xs extra j.val
  rw [hxs, hextra] at align
  change (C'.wires (input X)).getD (moveWire n (C.size+2) j.val) false =
    (C.wires xs).getD j.val false
  rw [hinput]
  exact align

end PEqualNP.SparseDegree
