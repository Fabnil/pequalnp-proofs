import MonotoneThresholdComposition

namespace PEqualNP.ResolutionCover.MinPlus

private abbrev BooleanCircuit := PEqualNP.CircuitLowerBounds.Circuit
private abbrev BooleanGate := PEqualNP.CircuitLowerBounds.Gate
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.Outside.L_lib_823 (val fa_val_snoc fa_val_append)
open scoped BigOperators

private def andPrefix (N k : ℕ) : List BooleanGate :=
  (List.range k).map fun i => ⟨.and,[i,N+i]⟩

private def andChain (N : ℕ) : BooleanCircuit := ⟨andPrefix N N,N+N⟩

private theorem andChain_mono (N : ℕ) : Monotone2 (andChain N) := by
  intro gate mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  simp

private theorem andPrefix_value (x : Fin N → Bool) (k : ℕ) (hk : k ≤ N) :
    val (andPrefix N k) (List.ofFn x ++ [true]) (N+k) = true ↔
      ∀ i : Fin N, i.val < k → x i = true := by
  let w := List.ofFn x ++ [true]
  have len : w.length = N+1 := by simp [w]
  induction k with
  | zero =>
    simp [andPrefix,val,PEqualNP.Outside.L_lib_823.run]
  | succ k ih =>
    have prev := ih (Nat.le_of_succ_le hk)
    have code : andPrefix N (k+1) = andPrefix N k ++ [⟨.and,[k,N+k]⟩] := by
      simp [andPrefix,List.range_succ]
    have size : (andPrefix N k).length = k := by simp [andPrefix]
    have raw : val (andPrefix N k) w k = x ⟨k,hk⟩ := by
      rw [show andPrefix N k = [] ++ andPrefix N k by simp]
      rw [fa_val_append (N+1) [] _ w k len (by simp; omega)]
      change w.getD k false = _
      change (List.ofFn x ++ [true]).getD k false = _
      rw [List.getD_append _ _ _ _ (by simpa using hk)]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    change val (andPrefix N (k+1)) w (N+(k+1)) = true ↔ _
    rw [code,show N+(k+1) = N+1+(andPrefix N k).length by omega,
      fa_val_snoc (N+1) (andPrefix N k) _ w len]
    simp only [PEqualNP.CircuitLowerBounds.GateOp.eval,List.map_cons,List.map_nil,
      List.all_cons,List.all_nil,id_eq,Bool.and_true]
    rw [raw,Bool.and_eq_true]
    constructor
    · rintro ⟨now,value⟩ i hi
      have before := prev.mp value
      by_cases last : i.val = k
      · have eq : i = ⟨k,hk⟩ := Fin.ext last
        exact eq.symm ▸ now
      · exact before i (by omega)
    · intro all
      exact ⟨all ⟨k,hk⟩ (by simp), prev.mpr (fun i hi => all i (by omega))⟩

/-- Conjoin finitely many monotone decisions with one extra gate per test. -/
theorem monotone_decides_forall {ι : Type*} [Fintype ι] {n a : ℕ}
    (f : ι → (Fin n → Bool) → Prop) [∀ i X, Decidable (f i X)]
    (fits : ∀ i, MonotoneDecides a (f i)) :
    MonotoneDecides (Fintype.card ι*(a+1)) (fun X => ∀ i, f i X) := by
  classical
  let N := Fintype.card ι
  let e := Fintype.equivFin ι
  let tests (i : Fin N) (X : Fin n → Bool) := decide (f (e.symm i) X)
  have fit (i : Fin N) : MonotoneDecides a (fun X => tests i X = true) := by
    obtain ⟨C,admit,mono,correct⟩ := fits (e.symm i)
    exact ⟨C,admit,mono,fun X => (correct X).trans (by simp [tests])⟩
  let source : Fin (N+1) → Bool ⊕ (Fin n ⊕ Fin N) :=
    Fin.lastCases (.inl true) (fun j => .inr (.inr j))
  obtain ⟨C,admit,mono,correct⟩ :=
    monotone_decides_substitute tests fit source (andChain N) (andChain_mono N)
  refine ⟨C, ⟨admit.1,admit.2.1,admit.2.2.1,?_⟩,mono,fun X => (correct X).trans ?_⟩
  · simpa [andChain,andPrefix,PEqualNP.CircuitLowerBounds.Circuit.size,Nat.mul_add] using admit.2.2.2
  · have ports :
        (List.ofFn fun j => (source j).elim id (Sum.elim X (fun i => tests i X))) =
          List.ofFn (fun i => tests i X) ++ [true] := by
      rw [List.ofFn_succ_last]
      simp [source]
    change PEqualNP.CircuitLowerBounds.Circuit.eval (andChain N)
      (List.ofFn fun j => (source j).elim id (Sum.elim X (fun i => tests i X))) = true ↔ _
    rw [ports]
    change val (andPrefix N N) _ (N+N) = true ↔ _
    rw [andPrefix_value _ _ le_rfl]
    constructor
    · intro all i
      have accepted := all (e i) (e i).isLt
      simpa [tests] using accepted
    · intro all i _
      simp [tests,all]

end PEqualNP.ResolutionCover.MinPlus
