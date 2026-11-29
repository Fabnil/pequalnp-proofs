
namespace PEqualNP.Outside.L_meta_60907

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Restriction

private def on {n m : Nat} (u : Fin n) (v : Fin m) : Fin (n + m) → Bool :=
  Fin.append (fun i => decide (i = u)) (fun j => decide (j = v))

private theorem on_list {n m : Nat} (u : Fin n) (v : Fin m) :
    List.ofFn (on u v) = oneEach u v :=
  List.ofFn_fin_append _ _

private def rowZero (v : Fin 6) : Fin 10 → Bool := on (0 : Fin 4) v

private theorem column2_comparison : ∀ i : Fin 10,
    i ≠ 6 → rowZero 2 i = true → rowZero 0 i = true := by decide +kernel

private theorem column3_comparison : ∀ i : Fin 10,
    i ≠ 7 → rowZero 3 i = true → rowZero 0 i = true := by decide +kernel

private theorem pin6_other : ∀ v : Fin 6, v ≠ 2 → ∀ i : Fin 10,
    Function.update (rowZero v) 6 false i = rowZero v i := by decide +kernel

private theorem pin7_zero : ∀ i : Fin 10,
    Function.update (rowZero 0) 7 false i = rowZero 0 i := by decide +kernel

private def keptColumn : Fin 4 → Fin 6 := ![0, 1, 4, 5]

-- The donor's rows are the kept columns and its columns are the original rows.
private def toDonor : Fin 10 → Fin 8 := ![4, 5, 6, 7, 0, 1, 0, 0, 2, 3]

private theorem pin_swap : ∀ (u v : Fin 4) (i : Fin 10),
    Function.update (Function.update (fun j => on u v (toDonor j)) 7 false) 6 false i =
      on v (keptColumn u) i := by decide +kernel

private theorem donor_entries : ∀ u v : Fin 4,
    (276398 : Nat).testBit (6 * v.val + (keptColumn u).val) =
      (4732 : Nat).testBit (4 * u.val + v.val) := by decide +kernel

theorem fromDonor
    (donor : ¬ RepSizeAtMost (fun u v : Fin 4 => (4732 : Nat).testBit (4 * u.val + v.val)) 9) :
    ¬ RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) =>
      (276398 : Nat).testBit (6 * u.val + v.val)) 11 := by
  rintro ⟨C, mono, cap, rep⟩
  have evalOn (u : Fin 4) (v : Fin 6) :
      C.eval (List.ofFn (on u v)) = (276398 : Nat).testBit (6 * u.val + v.val) := by
    rw [on_list]
    exact rep u v
  have negative : C.eval (List.ofFn (rowZero 0)) = false :=
    (evalOn 0 0).trans (by decide)
  have retained : C.eval (List.ofFn (rowZero 1)) = true :=
    (evalOn 0 1).trans (by decide)
  have positive2 : C.eval (List.ofFn (rowZero 2)) = true :=
    (evalOn 0 2).trans (by decide)
  have positive3 : C.eval (List.ofFn (rowZero 3)) = true :=
    (evalOn 0 3).trans (by decide)
  obtain ⟨D, monoD, sizeD, evalD⟩ := drop_input C mono (6 : Fin 10)
    (rowZero 2) (rowZero 0) (rowZero 1) column2_comparison
    (funext (pin6_other 0 (by decide))) (by decide) positive2 negative retained
  have atOther (v : Fin 6) (hv : v ≠ 2) :
      D.eval (List.ofFn (rowZero v)) = C.eval (List.ofFn (rowZero v)) := by
    rw [evalD, funext (pin6_other v hv)]
  obtain ⟨E, monoE, sizeE, evalE⟩ := drop_input D monoD (7 : Fin 10)
    (rowZero 3) (rowZero 0) (rowZero 1) column3_comparison
    (funext pin7_zero) (by decide)
    ((atOther 3 (by decide)).trans positive3)
    ((atOther 0 (by decide)).trans negative)
    ((atOther 1 (by decide)).trans retained)
  apply donor
  refine ⟨renameCircuit (resize toDonor) E, rename_mono _ _ monoE, ?_, ?_⟩
  · rw [size_rename]
    omega
  · intro u v
    rw [← on_list, resize_eval, evalE, evalD, funext (pin_swap u v)]
    exact (evalOn v (keptColumn u)).trans (donor_entries u v)

end PEqualNP.Outside.L_meta_60907
