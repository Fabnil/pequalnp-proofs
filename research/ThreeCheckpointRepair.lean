import CoherenceRepairBarrier
import CriticalPairTransfer

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open scoped BigOperators

variable {m p : ℕ} {P Q : PairVerifier m}

/-- The first three rail blocks use the two-checkpoint layout. The final
witness occupies the first `m*2` entries of its padding. -/
abbrev ThreeRepairWord (m p : ℕ) := Fin (6*m+(m*2+p)) → Bool

private def extraPort (i : Fin m) (b : Fin 2) : Fin (6*m+(m*2+p)) :=
  layoutIndex m (m*2+p) (.inr (.inr (.inr ((finProdFinEquiv (i,b)).castAdd p))))

private def packExtra (data left middle right : RailPorts m → Bool) : ThreeRepairWord m p :=
  (Sum.elim data (Sum.elim left (Sum.elim middle
    (Fin.addCases (right ∘ finProdFinEquiv.symm) (fun _ : Fin p => false))))) ∘
    (layoutIndex m (m*2+p)).symm

def repairHighPivot (p : ℕ) (z : Fin m → Bool) : ThreeRepairWord m p :=
  packExtra (railWord z) (fun _ => true) (fun _ => true) (fun _ => false)

private def lastRepairWord (p : ℕ) (z u : Fin m → Bool) : ThreeRepairWord m p :=
  packExtra (railWord z) (fun _ => true) (fun _ => true) (railWord u)

private theorem weight_sum {n : ℕ} (X : Fin n → Bool) :
    hammingWeight X = ∑ j, (X j).toNat := by
  have bit (j) : (X j).toNat = if X j = true then 1 else 0 := by cases X j <;> rfl
  simp_rw [bit]
  rw [← Finset.sum_filter]
  simp [hammingWeight]

private theorem packExtra_weight (data left middle right : RailPorts m → Bool) :
    hammingWeight (packExtra (p:=p) data left middle right) =
      (∑ j, (data j).toNat)+(∑ j, (left j).toNat)+
      (∑ j, (middle j).toNat)+∑ j, (right j).toNat := by
  let packed : PairPorts m (m*2+p) → Bool :=
    Sum.elim data (Sum.elim left (Sum.elim middle
      (Fin.addCases (right ∘ finProdFinEquiv.symm) (fun _ : Fin p => false))))
  rw [weight_sum]
  change (∑ j, (packed ((layoutIndex m (m*2+p)).symm j)).toNat) = _
  rw [Equiv.sum_comp (layoutIndex m (m*2+p)).symm (fun j => (packed j).toNat)]
  simp only [packed,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_add,
    Fin.addCases_left,Fin.addCases_right,Bool.toNat_false,Finset.sum_const_zero,add_zero,
    Function.comp_apply]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun j => (right j).toNat)]
  simp only [Nat.add_assoc]

private theorem railWeight (z : Fin m → Bool) : (∑ j, (railWord z j).toNat) = m := by
  rw [Fintype.sum_prod_type]
  have each (i : Fin m) : (∑ b : Fin 2, (railWord z (i,b)).toNat) = 1 := by
    rw [Fin.sum_univ_two]
    cases bit : z i <;> simp [bit]
  simp [each]

@[simp] theorem repairHighPivot_weight (p : ℕ) (z : Fin m → Bool) :
    hammingWeight (repairHighPivot p z) = 5*m := by
  simp [repairHighPivot,packExtra_weight,railWeight,Fintype.card_prod]
  omega

@[simp] private theorem lastRepairWord_weight (p : ℕ) (z u : Fin m → Bool) :
    hammingWeight (lastRepairWord p z u) = 6*m := by
  simp [lastRepairWord,packExtra_weight,railWeight,Fintype.card_prod]
  omega

private theorem emptyExtra (j : Fin (m*2+p)) :
    Fin.addCases (fun _ : Fin (m*2) => false) (fun _ : Fin p => false) j = false := by
  refine Fin.addCases (motive := fun j => Fin.addCases (fun _ : Fin (m*2) => false)
    (fun _ : Fin p => false) j = false) ?_ ?_ j <;> (intro i; simp)

theorem repairHighPivot_eq_packWord (p : ℕ) (z : Fin m → Bool) :
    repairHighPivot p z = packWord (p:=m*2+p) (railWord z) (fun _ => true) (fun _ => true) := by
  funext j
  rcases pos : (layoutIndex m (m*2+p)).symm j with a | (b | (c | d)) <;>
    simp [repairHighPivot,packExtra,packWord,pos,emptyExtra]

private theorem middle_le_high (p : ℕ) (z v : Fin m → Bool) :
    upperWord (m*2+p) z v ≤ repairHighPivot p z := by
  intro j
  rcases pos : (layoutIndex m (m*2+p)).symm j with a | (b | (c | d)) <;>
    simp [upperWord,repairHighPivot,packExtra,packWord,pos]

private theorem high_le_last (p : ℕ) (z u : Fin m → Bool) :
    repairHighPivot p z ≤ lastRepairWord p z u := by
  intro j
  rcases pos : (layoutIndex m (m*2+p)).symm j with a | (b | (c | d)) <;>
    simp [repairHighPivot,lastRepairWord,packExtra,pos,emptyExtra]

private theorem high_oneHot (p : ℕ) (z : Fin m → Bool) :
    oneHotAt dataPort (repairHighPivot p z) := by
  intro i
  simp [repairHighPivot,packExtra,dataPort]

private theorem last_oneHot (p : ℕ) (z u : Fin m → Bool) :
    oneHotAt dataPort (lastRepairWord p z u) := by
  intro i
  simp [lastRepairWord,packExtra,dataPort]

private def thirdCheck (P : PairVerifier m) (X : ThreeRepairWord m p) : Prop :=
  oneHotAt dataPort X ∧ oneHotAt extraPort X ∧ P (decodeData X) (fun i => X (extraPort i 1)) = true

private theorem thirdCheck_last (accepted : P z u = true) :
    thirdCheck P (lastRepairWord p z u) := by
  refine ⟨last_oneHot _ _ _,?_,?_⟩
  · intro i
    simp [lastRepairWord,packExtra,extraPort]
  · have data : decodeData (lastRepairWord p z u) = z := by
      funext i
      simp [decodeData,lastRepairWord,packExtra,dataPort]
    have raw : (fun i => lastRepairWord p z u (extraPort i 1)) = u := by
      funext i
      simp [lastRepairWord,packExtra,extraPort]
    simpa only [data,raw] using accepted

def threeCheckpointLegal (P Q : PairVerifier m) (X : ThreeRepairWord m p) : Prop :=
  OnParity (pairParity (m*2+p) P Q) X ∧
    (4*m < hammingWeight X ∧ hammingWeight X ≤ 6*m → oneHotAt dataPort X) ∧
    (hammingWeight X = 6*m → thirdCheck P X)

/-- The positive verifier is tested at the first and last checkpoints.
The negative verifier is tested at the middle checkpoint. -/
noncomputable def threeCheckpointTarget (P Q : PairVerifier m) (X : ThreeRepairWord m p) : Bool := by
  classical
  exact if threeCheckpointLegal P Q X then decide (hammingWeight X%2 = 0)
    else !(decide (hammingWeight X%2 = 0))

theorem onParity_threeCheckpointTarget_iff (P Q : PairVerifier m) (X : ThreeRepairWord m p) :
    OnParity (threeCheckpointTarget P Q) X ↔ threeCheckpointLegal P Q X := by
  classical
  unfold OnParity threeCheckpointTarget
  split
  · simp_all
  · cases (decide (hammingWeight X%2 = 0)) <;> simp_all

private theorem threeCheckpoint_bottom_onParity (p : ℕ) (P Q : PairVerifier m) (positive : 0 < m) :
    OnParity (threeCheckpointTarget (p:=p) P Q) (fun _ => false) := by
  apply (onParity_threeCheckpointTarget_iff P Q _).mpr
  refine ⟨pairParity_bottom _ P Q positive,?_,?_⟩
  · simp [hammingWeight]
  · simp [hammingWeight,show 0 ≠ 6*m by omega]

theorem threeCheckpoint_bottom (p : ℕ) (P Q : PairVerifier m) (positive : 0 < m) :
    threeCheckpointTarget (p:=p) P Q (fun _ => false) = true := by
  simpa [OnParity,hammingWeight] using threeCheckpoint_bottom_onParity p P Q positive

private theorem threeLower_check {X : ThreeRepairWord m p}
    (legal : OnParity (threeCheckpointTarget P Q) X) (weight : hammingWeight X = 2*m) :
    checkVerifier P false X = true :=
  (onParity_pairParity_iff _ P Q X).mp ((onParity_threeCheckpointTarget_iff P Q X).mp legal).1 |>.1 weight

private theorem threeMiddle_check {X : ThreeRepairWord m p}
    (legal : OnParity (threeCheckpointTarget P Q) X) (weight : hammingWeight X = 4*m) :
    checkVerifier Q true X = true :=
  (onParity_pairParity_iff _ P Q X).mp ((onParity_threeCheckpointTarget_iff P Q X).mp legal).1 |>.2.2 weight

private theorem tighten_parityPath {n : ℕ} {f g : (Fin n → Bool) → Bool} {A B : Fin n → Bool}
    (path : ParityReach f A B) (keeps : ∀ X, X ≤ B → OnParity f X → OnParity g X) :
    ParityReach g A B := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | @tail U V prior edge ih =>
    exact (ih (fun X order => keeps X (order.trans edge.1))).tail
      ⟨edge.1,edge.2.1,keeps U edge.1 edge.2.2.1,keeps V le_rfl edge.2.2.2⟩

theorem threeCheckpoint_left_path (positive : 0 < m) {z u : Fin m → Bool}
    (accepted : P z u = true) :
    ParityReach (threeCheckpointTarget (p:=p) P Q) (fun _ => false) (pivotWord (m*2+p) z) := by
  apply tighten_parityPath ((pairParity_prefix_iff (m*2+p) P Q z positive).mpr ⟨u,accepted⟩)
  intro X order agrees
  have weight := hammingWeight_mono order
  rw [pivotWord_weight] at weight
  exact (onParity_threeCheckpointTarget_iff P Q X).mpr
    ⟨agrees,fun premise => False.elim (by omega),fun premise => False.elim (by omega)⟩

theorem threeCheckpoint_middle_path (positive : 0 < m) {z v : Fin m → Bool}
    (accepted : Q z v = true) :
    ParityReach (threeCheckpointTarget (p:=p) P Q) (pivotWord (m*2+p) z) (repairHighPivot p z) := by
  let A := pivotWord (m*2+p) z
  let B := upperWord (m*2+p) z v
  let C := repairHighPivot p z
  have lo : A ≤ B := pivot_le_upper (m*2+p) z v
  have hi : B ≤ C := middle_le_high p z v
  have weightA : hammingWeight A = 3*m := pivotWord_weight _ _
  have weightB : hammingWeight B = 4*m := upperWord_weight _ _ _
  have weightC : hammingWeight C = 5*m := repairHighPivot_weight _ _
  have legal (X : ThreeRepairWord m p) (fromA : A ≤ X) (toC : X ≤ C)
      (pins : hammingWeight X = 4*m → X = B) : OnParity (threeCheckpointTarget P Q) X := by
    have low := (hammingWeight_mono fromA).trans_eq' weightA
    have high := (hammingWeight_mono toC).trans_eq weightC
    have data := oneHotData_of_between fromA toC (pivot_data_oneHot _ _) (high_oneHot _ _)
    apply (onParity_threeCheckpointTarget_iff P Q X).mpr
    refine ⟨(onParity_pairParity_iff _ P Q X).mpr ⟨?_,fun _ => data,?_⟩,fun _ => data,?_⟩
    · intro atLow
      omega
    · intro atMid
      simpa [pins atMid,B] using accepted
    · intro atHigh
      omega
  have first : ParityReach (threeCheckpointTarget P Q) A B := by
    apply parityReach_of_interval lo
    intro X fromA toB
    exact legal X fromA (toB.trans hi)
      (fun w => eq_of_le_of_hammingWeight_eq toB (w.trans weightB.symm))
  have second : ParityReach (threeCheckpointTarget P Q) B C := by
    apply parityReach_of_interval hi
    intro X fromB toC
    exact legal X (lo.trans fromB) toC
      (fun w => (eq_of_le_of_hammingWeight_eq fromB (weightB.trans w.symm)).symm)
  exact first.trans second

theorem threeCheckpoint_right_path (positive : 0 < m) {z u : Fin m → Bool}
    (accepted : P z u = true) :
    ParityReach (threeCheckpointTarget (p:=p) P Q) (repairHighPivot p z) (fun _ => true) := by
  let A := repairHighPivot p z
  let B := lastRepairWord p z u
  have lo : A ≤ B := high_le_last p z u
  have weightA : hammingWeight A = 5*m := repairHighPivot_weight _ _
  have weightB : hammingWeight B = 6*m := lastRepairWord_weight _ _ _
  have valid (X : ThreeRepairWord m p) (above : A ≤ X)
      (data : hammingWeight X ≤ 6*m → oneHotAt dataPort X)
      (pins : hammingWeight X = 6*m → X = B) : OnParity (threeCheckpointTarget P Q) X := by
    have weight := (hammingWeight_mono above).trans_eq' weightA
    apply (onParity_threeCheckpointTarget_iff P Q X).mpr
    refine ⟨(onParity_pairParity_iff _ P Q X).mpr ⟨?_,?_,?_⟩,fun within => data within.2,?_⟩
    · intro atLow
      omega
    · intro between
      omega
    · intro atMiddle
      omega
    · intro atHigh
      rw [pins atHigh]
      exact thirdCheck_last accepted
  have first : ParityReach (threeCheckpointTarget P Q) A B := by
    apply parityReach_of_interval lo
    intro X above below
    exact valid X above (fun _ => oneHotData_of_between above below (high_oneHot _ _) (last_oneHot _ _ _))
      (fun w => eq_of_le_of_hammingWeight_eq below (w.trans weightB.symm))
  have second : ParityReach (threeCheckpointTarget P Q) B (fun _ => true) := by
    apply parityReach_of_interval (fun i => Bool.le_true (B i))
    intro X above _
    have same (weight : hammingWeight X ≤ 6*m) : X = B :=
      (eq_of_le_of_hammingWeight_eq above
        ((hammingWeight_mono above).antisymm (weight.trans_eq weightB.symm))).symm
    exact valid X (lo.trans above) (fun weight => same weight ▸ last_oneHot p z u)
      (fun weight => same weight.le)
  exact first.trans second

theorem threeCheckpoint_endpointSeparator (positive : 0 < m) (disjoint : DisjointWitnesses P Q) :
    RepairEndpointSeparator (threeCheckpointTarget (p:=p) P Q) (repairWeightCut (4*m)) := by
  let F : ThreeRepairWord m p → Bool := threeCheckpointTarget P Q
  have bottomWeight : hammingWeight (fun _ : Fin (6*m+(m*2+p)) => false) = 0 := by simp [hammingWeight]
  have topWeight : hammingWeight (fun _ : Fin (6*m+(m*2+p)) => true) = 6*m+(m*2+p) := by
    simp [hammingWeight]
  have bottomLegal : OnParity F (fun _ => false) := threeCheckpoint_bottom_onParity p P Q positive
  constructor
  · intro X path
    apply decide_eq_true
    by_contra! beyond
    obtain ⟨M,weightM,legalM,prior,_⟩ := path.exists_at_weight (k:=4*m) (by simp [bottomWeight])
      beyond bottomLegal
    obtain ⟨L,weightL,legalL,_,link⟩ := prior.exists_at_weight (k:=2*m)
      (by simp [bottomWeight]) (by omega) bottomLegal
    have lo := (checkVerifier_true_iff P false L).mp (threeLower_check legalL weightL)
    have mid := (checkVerifier_true_iff Q true M).mp (threeMiddle_check legalM weightM)
    have same := decodeData_eq_of_le link.le lo.1 mid.1
    rw [← same,disjoint _ _ _ lo.2.2] at mid
    exact Bool.false_ne_true mid.2.2
  · intro X path
    apply decide_eq_false
    intro before
    have legalX : OnParity F X := by
      rcases Relation.ReflTransGen.cases_head path with eq | ⟨_,edge,_⟩
      · rw [eq,topWeight] at before
        omega
      · exact edge.2.2.1
    obtain ⟨M,weightM,legalM,_,rest⟩ := path.exists_at_weight (k:=4*m) before.le
      (by rw [topWeight]; omega) legalX
    obtain ⟨H,weightH,legalH,link,_⟩ := rest.exists_at_weight (k:=6*m) (by omega)
      (by rw [topWeight]; omega) legalM
    have mid := (checkVerifier_true_iff Q true M).mp (threeMiddle_check legalM weightM)
    have hi := ((onParity_threeCheckpointTarget_iff P Q H).mp legalH).2.2 weightH
    have same := decodeData_eq_of_le link.le mid.1 hi.1
    rw [same,disjoint _ _ _ hi.2.2] at mid
    exact Bool.false_ne_true mid.2.2

theorem threeCheckpoint_no_path (positive : 0 < m) (disjoint : DisjointWitnesses P Q) :
    ¬ ParityReach (threeCheckpointTarget (p:=p) P Q) (fun _ => false) (fun _ => true) := by
  intro path
  have yes := (threeCheckpoint_endpointSeparator positive disjoint).1 (fun _ => true) path
  simp [repairWeightCut,hammingWeight,show ¬ 6*m+(m*2+p) < 4*m by omega] at yes

theorem threeCheckpoint_cut_of_separator (positive : 0 < m) {d : (Fin m → Bool) → Bool}
    (sep : Separates P Q d) :
    CriticalCut (threeCheckpointTarget (p:=p) P Q) (separatorCut (m*2+p) d) :=
  separatorCut_criticalCut _ positive (fun _ => threeLower_check) (fun _ => threeMiddle_check)
    (fun X legal => pairParity_oneHot _ P Q ((onParity_threeCheckpointTarget_iff P Q X).mp legal).1)
    sep

theorem separator_of_threeCheckpoint_cut (positive : 0 < m) {c : ThreeRepairWord m p → Bool}
    (cut : CriticalCut (threeCheckpointTarget P Q) c) :
    Separates P Q (fun z => c (pivotWord (m*2+p) z) && !c (repairHighPivot p z)) := by
  constructor
  · intro z u accept
    have lo := cut.true_of_parity_prefix (threeCheckpoint_left_path positive accept)
    have hi := cut.false_of_parity_suffix (threeCheckpoint_right_path positive accept)
    simp [lo,hi]
  · intro z v accept
    have follows := cut.le_of_parityReach (threeCheckpoint_middle_path positive accept)
    cases lo : c (pivotWord (m*2+p) z) <;> cases hi : c (repairHighPivot p z) <;>
      simp_all [Bool.le_iff_imp]

private def thirdCheckWiring (p : ℕ) (i : Fin (6*m+(m*2+p))) : Fin (6*m+(m*2+p)) :=
  match (layoutIndex m (m*2+p)).symm i with
  | .inr (.inr (.inl (j,b))) => extraPort j b
  | _ => i

@[simp] private theorem thirdCheckWiring_data (i : Fin m) (b : Fin 2) :
    thirdCheckWiring p (dataPort (p:=m*2+p) i b) = dataPort (p:=m*2+p) i b := by
  simp [thirdCheckWiring,dataPort]

@[simp] private theorem thirdCheckWiring_witness (i : Fin m) (b : Fin 2) :
    thirdCheckWiring p (witnessPort (p:=m*2+p) true i b) = extraPort (p:=p) i b := by
  simp [thirdCheckWiring,witnessPort]

private def thirdCheckBit (P : PairVerifier m) (X : ThreeRepairWord m p) : Bool :=
  checkVerifier P true (X ∘ thirdCheckWiring p)

private theorem thirdCheckBit_true_iff (P : PairVerifier m) (X : ThreeRepairWord m p) :
    thirdCheckBit P X = true ↔ thirdCheck P X := by
  unfold thirdCheckBit thirdCheck
  rw [checkVerifier_true_iff]
  have sameData : decodeData (X ∘ thirdCheckWiring p) = decodeData X := by
    funext i
    simp only [decodeData,Function.comp_apply,thirdCheckWiring_data]
  have sameWitness : decodeWitness true (X ∘ thirdCheckWiring p) = fun i => X (extraPort i 1) := by
    funext i
    simp only [decodeWitness,Function.comp_apply,thirdCheckWiring_witness]
  simp only [sameData,sameWitness,oneHotAt,Function.comp_apply,
    thirdCheckWiring_data,thirdCheckWiring_witness]

private theorem cb_thirdCheckBit {g : ℕ} (verified : VerifierCircuit g P) :
    Cb (Fin (6*m+(m*2+p))) (g+10*m+2) (thirdCheckBit (p:=p) P) :=
  Cmp.sel (thirdCheckWiring p) (cb_checkVerifier (p:=m*2+p) verified true)

private def extraCheckpointParity (P : PairVerifier m) : ThreeRepairWord m p → Bool :=
  twoCheckpointParity (4*m) (6*m) (fun _ => true)
    (fun Y => decide (oneHotAt dataPort Y)) (thirdCheckBit P)

private theorem extraCheckpointParity_iff (P : PairVerifier m) (X : ThreeRepairWord m p) :
    OnParity (extraCheckpointParity P) X ↔
      (4*m < hammingWeight X ∧ hammingWeight X ≤ 6*m → oneHotAt dataPort X) ∧
      (hammingWeight X = 6*m → thirdCheck P X) := by
  rw [extraCheckpointParity,onParity_twoCheckpoint_iff]
  simp only [eq_self,implies_true,true_and,decide_eq_true_eq,thirdCheckBit_true_iff]
  constructor
  · rintro ⟨inside,last⟩
    refine ⟨?_,last⟩
    intro band
    by_cases endpoint : hammingWeight X = 6*m
    · exact (last endpoint).1
    · exact inside ⟨band.1,by have := band.2; omega⟩
  · rintro ⟨inside,last⟩
    exact ⟨fun band => inside ⟨band.1,band.2.le⟩,last⟩

private theorem cb_repairWeightEven (n : ℕ) :
    Cb (Fin n) (4*n+2) (fun X => decide (hammingWeight X%2 = 0)) := by
  have parity := Cb.bigXor (ι:=Fin n) (I:=Fin n) (s:=0)
    (φ:=fun i X => X i) (fun i => Cb.var i)
  rw [Fintype.card_fin] at parity
  apply (parity.not.mono (by omega)).congr
  intro X
  change (!(decide (hammingWeight X%2 = 1))) = decide (hammingWeight X%2 = 0)
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight X) with even | odd
  · simp [even]
  · simp [odd]

private def preserveParityOfBoth (w : ((Unit ⊕ Unit) ⊕ Unit) → Bool) : Bool :=
  let left := w (.inl (.inl ()))
  let right := w (.inl (.inr ()))
  let even := w (.inr ())
  (left && right) || (!even && (left || right))

private theorem cb_preserveParityOfBoth : Cb ((Unit ⊕ Unit) ⊕ Unit) 5 preserveParityOfBoth := by
  let left := Cb.var (ι:=(Unit ⊕ Unit) ⊕ Unit) (.inl (.inl ()))
  let right := Cb.var (ι:=(Unit ⊕ Unit) ⊕ Unit) (.inl (.inr ()))
  let even := Cb.var (ι:=(Unit ⊕ Unit) ⊕ Unit) (.inr ())
  exact (left.and right).or (even.not.and (left.or right))

def threeCheckpointTargetBudget (m p g h : ℕ) : ℕ :=
  let n := 6*m+(m*2+p)
  pairParityGateBudget m (m*2+p) g h +
    twoCheckpointGateBudget n 1 (5*m+1) (g+10*m+2) + (4*n+2)+5

/-- Reuse the pair-parity circuit and check the additional witness on the
reserved rails. A word keeps even-weight parity exactly when both agree. -/
theorem cb_threeCheckpointTarget {g h : ℕ} (left : VerifierCircuit g P)
    (middle : VerifierCircuit h Q) :
    Cb (Fin (6*m+(m*2+p))) (threeCheckpointTargetBudget m p g h)
      (threeCheckpointTarget (p:=p) P Q) := by
  let n := 6*m+(m*2+p)
  have first := cb_pairParity (m*2+p) left middle
  have second : Cb (Fin n) (twoCheckpointGateBudget n 1 (5*m+1) (g+10*m+2))
      (extraCheckpointParity P) :=
    cb_twoCheckpointParity (Cb.const true) (cb_dataOneHot m (m*2+p))
      (cb_thirdCheckBit (p:=p) left) (4*m) (6*m)
  apply (Cb.comp (Cmp.pair (Cmp.pair first second) (cb_repairWeightEven n)) cb_preserveParityOfBoth).congr
  intro X
  have legal : OnParity (threeCheckpointTarget P Q) X ↔
      OnParity (pairParity (m*2+p) P Q) X ∧ OnParity (extraCheckpointParity P) X := by
    rw [onParity_threeCheckpointTarget_iff,threeCheckpointLegal,extraCheckpointParity_iff]
  change ((pairParity (m*2+p) P Q X && extraCheckpointParity P X) ||
    (!(decide (hammingWeight X%2 = 0)) &&
      (pairParity (m*2+p) P Q X || extraCheckpointParity P X))) = threeCheckpointTarget P Q X
  unfold OnParity at legal
  cases bit : decide (hammingWeight X%2 = 0) <;>
    cases old : pairParity (m*2+p) P Q X <;> cases added : extraCheckpointParity P X <;>
    cases target : threeCheckpointTarget P Q X <;> simp [bit,old,added,target] at legal ⊢

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
