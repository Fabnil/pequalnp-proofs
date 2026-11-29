import SparseBase

namespace PEqualNP.SparseGirth

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

def padZeros (n extra : Nat) (X : Fin n → Bool) : Fin (n+extra) → Bool :=
  Fin.addCases X (fun _ => false)

@[simp] theorem padZeros_raw {n extra : Nat} (X : Fin n → Bool) (i : Fin n) :
    padZeros n extra X (Fin.castAdd extra i) = X i := Fin.addCases_left i

private def collapseWire (n extra i : Nat) : Nat :=
  if i < n then i else if i < n+extra then n else i-extra

private def collapseGate (n extra : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (collapseWire n extra)⟩

private def collapseCircuit (n extra : Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (collapseGate n extra), 0⟩

private theorem collapse_size (n extra : Nat) (C : Circuit) :
    (collapseCircuit n extra C).size = C.size := by
  simp [Circuit.size, collapseCircuit]

private theorem collapsed_getD (xs tail : List Bool) (extra i : Nat) :
    (xs ++ (false :: tail)).getD (collapseWire xs.length extra i) false =
      (xs ++ (List.replicate extra false ++ (false :: tail))).getD i false := by
  by_cases raw : i < xs.length
  · rw [collapseWire, ite_eq_left raw, List.getD_append _ _ _ _ raw, List.getD_append _ _ _ _ raw]
  · rw [collapseWire, ite_eq_right raw]
    have pastRaw : xs.length ≤ i := by omega
    by_cases padding : i < xs.length+extra
    · have inside : i-xs.length < (List.replicate extra false).length := by
        rw [List.length_replicate]
        omega
      rw [ite_eq_left padding, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
        List.getD_append_right _ _ _ _ pastRaw, List.getD_append _ _ _ _ inside]
      have offset : i-xs.length < extra := by omega
      exact (List.getD_replicate (x := false) (y := false) offset).symm
    · have small : xs.length ≤ i-extra := by omega
      have old : (List.replicate extra false).length ≤ i-xs.length := by
        rw [List.length_replicate]
        omega
      rw [ite_eq_right padding, List.getD_append_right _ _ _ _ small,
        List.getD_append_right _ _ _ _ pastRaw, List.getD_append_right _ _ _ _ old,
        List.length_replicate]
      congr 1
      omega

private def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem aligned_folds (gs : List Gate) (xs tail : List Bool) (extra : Nat) :
    ∃ result : List Bool,
      gs.foldl appendGate (xs ++ (List.replicate extra false ++ (false :: tail))) =
        xs ++ (List.replicate extra false ++ (false :: result)) ∧
      (gs.map (collapseGate xs.length extra)).foldl appendGate (xs ++ (false :: tail)) =
        xs ++ (false :: result) := by
  induction gs generalizing tail with
  | nil => exact ⟨tail,rfl,rfl⟩
  | cons g gs ih =>
    let val := g.op.eval (g.inputs.map fun i =>
      (xs ++ (List.replicate extra false ++ (false :: tail))).getD i false)
    have agree : (collapseGate xs.length extra g).op.eval
        ((collapseGate xs.length extra g).inputs.map
          fun i => (xs ++ (false :: tail)).getD i false) = val := by
      simp only [collapseGate, List.map_map, val]
      congr 2
      exact funext (collapsed_getD xs tail extra)
    obtain ⟨result, old, small⟩ := ih (tail ++ [val])
    refine ⟨result, ?_, ?_⟩
    · simpa only [List.foldl_cons, appendGate, List.append_assoc, List.cons_append, val] using old
    · simpa only [List.map_cons, List.foldl_cons, appendGate, agree, List.append_assoc,
        List.cons_append] using small

private theorem collapsed_wires (C : Circuit) (xs : List Bool) (extra i : Nat) :
    ((collapseCircuit xs.length extra C).wires (xs ++ [false,true])).getD
      (collapseWire xs.length extra i) false =
        (C.wires (xs ++ (List.replicate extra false ++ [false,true]))).getD i false := by
  obtain ⟨result, old, small⟩ := aligned_folds C.gates xs [true] extra
  have old' : C.wires (xs ++ (List.replicate extra false ++ [false,true])) =
      xs ++ (List.replicate extra false ++ (false :: result)) := old
  have small' : (collapseCircuit xs.length extra C).wires (xs ++ [false,true]) =
      xs ++ (false :: result) := small
  rw [small', old']
  exact collapsed_getD xs result extra i

private theorem collapsed_fan (n extra : Nat) {C : Circuit} (fan : FanInTwo C) :
    FanInTwo (collapseCircuit n extra C) := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact ⟨(fan a ha).1, by simpa [collapseGate] using (fan a ha).2⟩

private theorem collapsed_back {n extra : Nat} {C : Circuit} (back : ReadsBack (n+extra+2) C) :
    ReadsBack (n+2) (collapseCircuit n extra C) := by
  intro j hj i hi
  have old : j < C.gates.length := by simpa [collapseCircuit] using hj
  have gate : gateAt (collapseCircuit n extra C) j = collapseGate n extra (gateAt C j) := by
    have hnew : j < (C.gates.map (collapseGate n extra)).length := by simpa using old
    simp only [gateAt, collapseCircuit, List.getD_eq_getElem _ _ hnew,
      List.getD_eq_getElem _ _ old, List.getElem_map]
  rw [gate] at hi
  obtain ⟨other, used, rfl⟩ := List.mem_map.mp hi
  have bound := back j old other used
  unfold collapseWire
  split_ifs <;> omega

theorem specialize_pad_zeros {n extra k : Nat} {C : Circuit}
    (fit : Admissible (n+extra) k C) :
    ∃ D : Circuit, Admissible n k D ∧
      ∃ tapMap : Fin (n+extra+2+C.size) → Fin (n+2+D.size),
        ∀ (X : Fin n → Bool) j,
          (D.wires (input X)).getD (tapMap j).val false =
            (C.wires (input (padZeros n extra X))).getD j.val false := by
  let D := collapseCircuit n extra C
  have size : D.size = C.size := collapse_size _ _ _
  have admissible : Admissible n k D := by
    refine ⟨collapsed_fan _ _ fit.1, collapsed_back fit.2.1, ?_, ?_⟩
    · change 0 < n+2+D.size
      omega
    · exact size.trans_le fit.2.2.2
  let tapMap (j : Fin (n+extra+2+C.size)) : Fin (n+2+D.size) :=
    ⟨collapseWire n extra j.val, by
      have bound := j.isLt
      unfold collapseWire
      split_ifs <;> omega⟩
  refine ⟨D,admissible,tapMap,fun X j => ?_⟩
  have padded : List.ofFn (padZeros n extra X) = List.ofFn X ++ List.replicate extra false := by
    rw [List.ofFn_add]
    change (List.ofFn (fun i : Fin n => padZeros n extra X (Fin.castAdd extra i))) ++
      (List.ofFn (fun i : Fin extra => padZeros n extra X (Fin.natAdd n i))) = _
    simp [padZeros, List.ofFn_const]
  have source : input (padZeros n extra X) =
      List.ofFn X ++ (List.replicate extra false ++ [false,true]) := by
    rw [input, padded, List.append_assoc]
  have agree := collapsed_wires C (List.ofFn X) extra j.val
  rw [List.length_ofFn] at agree
  change (D.wires (input X)).getD (collapseWire n extra j.val) false = _
  rw [source]
  exact agree

end PEqualNP.SparseGirth
