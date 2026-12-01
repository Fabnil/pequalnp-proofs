import ThreeCheckpointRepair
import ParityCutEquivalence

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {m p t s a g : ℕ} {P Q : PairVerifier m}

/-- Pad the four rail banks to critical arity with only linear
overhead. -/
theorem exists_threeCheckpoint_critical_padding (m : ℕ) (positive : 0 < m) :
    ∃ p t : ℕ, 6*m+(m*2+p)+1 = 6*(2^t-1) ∧ 6*m+(m*2+p) ≤ 16*m+5 := by
  let u := (8*m+6)/6
  let r := u.log2
  have uPositive : 0 < u := by dsimp [u]; omega
  have above : u < 2^(r+1) := by
    simpa only [r,pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n:=u))
  have below : 2^r ≤ u := Nat.log2_self_le (by omega)
  have powerBound : 2^(r+1) ≤ 2*u := by rw [pow_succ]; omega
  let p := 6*(2^(r+1)-1)-(8*m+1)
  refine ⟨p,r+1,?_,?_⟩ <;> dsimp only [p,u] at * <;> omega

/-- The high probe sets the middle witness bank to the true rail of the
low probe. All remaining wires are the same as in the low probe. -/
private def highPivotWire (positive : 0 < m) (i : Fin (6*m+(m*2+p))) : Fin (6*m+(m*2+p)) :=
  match (layoutIndex m (m*2+p)).symm i with
  | .inr (.inr (.inl _)) => witnessPort false ⟨0,positive⟩ 0
  | _ => i

private theorem highPivotWire_correct (positive : 0 < m) (z : Fin m → Bool) :
    pivotWord (m*2+p) z ∘ highPivotWire positive = repairHighPivot p z := by
  rw [repairHighPivot_eq_packWord]
  funext i
  rcases port : (layoutIndex m (m*2+p)).symm i with data | (first | (second | extra))
  · simp [highPivotWire,Function.comp_def,pivotWord,packWord,port]
  · simp [highPivotWire,Function.comp_def,pivotWord,packWord,port]
  · simp [highPivotWire,Function.comp_def,pivotWord,packWord,port,witnessPort]
  · simp [highPivotWire,Function.comp_def,pivotWord,packWord,port]

/-- Two wired evaluations of an ordinary cut give an ordinary separator. -/
theorem cb_separator_of_threeCheckpoint_cut (positive : 0 < m)
    {c : ThreeRepairWord m p → Bool} (fits : Cb (Fin (6*m+(m*2+p))) a c) :
    Cb (Fin m) (2*(m+2+a)+2)
      (fun z => c (pivotWord (m*2+p) z) && !c (repairHighPivot p z)) := by
  have low := cb_pivotWord_comp fits
  have wired := Cmp.sel (highPivotWire (p:=p) positive) fits
  have high : Cb (Fin m) (m+2+a) (fun z => c (repairHighPivot p z)) := by
    apply (Cb.comp (cmp_pivotWord (m*2+p)) wired).congr
    intro z
    exact congrArg c (highPivotWire_correct (p:=p) positive z)
  exact (low.and high.not).mono (by omega)

/-- The same ordinary weight threshold separates the endpoints for every
disjoint pair of verifiers. -/
theorem cb_threeCheckpoint_endpointSeparator (positive : 0 < m) (disjoint : DisjointWitnesses P Q) :
    RepairEndpointSeparator (threeCheckpointTarget (p:=p) P Q) (repairWeightCut (4*m)) ∧
      Cb (Fin (6*m+(m*2+p))) (hammingWeightThresholdBudget (6*m+(m*2+p))+1) (repairWeightCut (4*m)) := by
  refine ⟨threeCheckpoint_endpointSeparator positive disjoint,?_⟩
  apply (cb_hammingWeight_threshold (6*m+(m*2+p)) (4*m)).not.congr
  intro X
  apply Bool.eq_iff_iff.mpr
  simp [repairWeightCut,not_le]

/-- At the critical arity, any calibrated triple for this target gives
a separator circuit, even though the endpoint separator is fixed. -/
theorem separator_of_threeCheckpoint_triple (positive : 0 < m)
    (shape : 6*m+(m*2+p)+1 = 6*(2^t-1))
    (compiled : PromisedThirdTriple (fun _ => True) (threeCheckpointTarget (p:=p) P Q) s t) :
    ∃ d, Separates P Q d ∧ Cb (Fin m)
      (2*(m+2+(calibratedTripleCutBudget (6*m+(m*2+p)) s+
        hammingWeightThresholdBudget (6*m+(m*2+p))+1))+2) d := by
  obtain ⟨c,valid,fits⟩ := criticalCut_of_promisedThirdTriple_total shape
    (threeCheckpoint_bottom p P Q positive) compiled
  exact ⟨_,separator_of_threeCheckpoint_cut positive valid,cb_separator_of_threeCheckpoint_cut positive fits⟩

/-- An ordinary separator compiles back to calibrated triples using
the original target and the weight-band cut. -/
theorem threeCheckpoint_triple_of_separator (positive : 0 < m)
    (shape : 6*m+(m*2+p)+1 = 6*(2^t-1))
    (source : Cb (Fin (6*m+(m*2+p))) g (threeCheckpointTarget (p:=p) P Q))
    {d : (Fin m → Bool) → Bool} (separates : Separates P Q d) (fits : Cb (Fin m) a d) :
    PromisedThirdTriple (fun _ => True) (threeCheckpointTarget (p:=p) P Q)
      (criticalCutThirdBudget (6*m+(m*2+p)) (2^t-1) g
        (a+2*hammingWeightThresholdBudget (6*m+(m*2+p))+4)) t := by
  have nonzero : 0 < 2^t-1 := by omega
  have enough : 2^t-1+1 ≤ 2^t := by omega
  exact promisedThirdTriple_of_criticalCut nonzero enough shape (threeCheckpoint_bottom p P Q positive)
    (threeCheckpoint_cut_of_separator positive separates) source (cb_separatorCut (m*2+p) fits)

/-- The entire return transfer starts from ordinary circuits for the
two verifiers and their separator. -/
theorem threeCheckpoint_triple_of_verifier_separator {h : ℕ} (positive : 0 < m)
    (shape : 6*m+(m*2+p)+1 = 6*(2^t-1))
    (left : VerifierCircuit g P) (middle : VerifierCircuit h Q)
    {d : (Fin m → Bool) → Bool} (separates : Separates P Q d) (fits : Cb (Fin m) a d) :
    PromisedThirdTriple (fun _ => True) (threeCheckpointTarget (p:=p) P Q)
      (criticalCutThirdBudget (6*m+(m*2+p)) (2^t-1) (threeCheckpointTargetBudget m p g h)
        (a+2*hammingWeightThresholdBudget (6*m+(m*2+p))+4)) t :=
  threeCheckpoint_triple_of_separator positive shape (cb_threeCheckpointTarget left middle) separates fits

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
