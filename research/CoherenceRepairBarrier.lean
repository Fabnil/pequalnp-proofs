import ParityReachInterval
import Mathlib.Data.Finset.Powerset

namespace PEqualNP.ResolutionCover.SliceComparator

private abbrev Word (n : ℕ) := Fin n → Bool

variable {n a b c : ℕ}

/-- At each of three specified weights, only the reserved word, if any,
agrees with ordinary Hamming parity. -/
def repairParityTarget (a b c : ℕ) (A B C : Option (Word n)) (X : Word n) : Bool :=
  if (hammingWeight X = a → A = some X) ∧
      (hammingWeight X = b → B = some X) ∧
      (hammingWeight X = c → C = some X) then
    decide (hammingWeight X%2 = 0)
  else !(decide (hammingWeight X%2 = 0))

theorem onParity_repairParityTarget_iff (A B C : Option (Word n)) (X : Word n) :
    OnParity (repairParityTarget a b c A B C) X ↔
      (hammingWeight X = a → A = some X) ∧
      (hammingWeight X = b → B = some X) ∧
      (hammingWeight X = c → C = some X) := by
  unfold OnParity repairParityTarget
  split
  · simp_all
  · cases (decide (hammingWeight X%2 = 0)) <;> simp_all

def repairWeightCut (b : ℕ) (X : Word n) : Bool :=
  decide (hammingWeight X < b)

def RepairEndpointSeparator (f d : Word n → Bool) : Prop :=
  (∀ X, ParityReach f (fun _ => false) X → d X = true) ∧
    ∀ X, ParityReach f X (fun _ => true) → d X = false

theorem CriticalCut.repairEndpointSeparator {f d : Word n → Bool} (cut : CriticalCut f d) :
    RepairEndpointSeparator f d :=
  ⟨fun _ => cut.true_of_parity_prefix,fun _ => cut.false_of_parity_suffix⟩

private theorem repairWeightCut_valid_of_empty {f : Word n → Bool} {q : ℕ}
    (positive : 0 < q) (room : q ≤ n)
    (empty : ∀ X, hammingWeight X = q → ¬ OnParity f X) :
    CriticalCut f (repairWeightCut q) := by
  constructor
  · simp [repairWeightCut,hammingWeight,positive]
  · simp [repairWeightCut,hammingWeight,not_lt_of_ge room]
  · intro X Y _ next _ legal
    apply Bool.le_iff_imp.mpr
    simp only [repairWeightCut,decide_eq_true_eq]
    intro below
    by_contra! above
    exact empty Y (by omega) legal

private theorem parityReach_of_reserved_word {f : Word n → Bool} {A B P : Word n}
    (left : A ≤ P) (right : P ≤ B)
    (allowed : ∀ X, A ≤ X → X ≤ B →
      (hammingWeight X = hammingWeight P → X = P) → OnParity f X) :
    ParityReach f A B := by
  have prefixPath : ParityReach f A P := by
    apply parityReach_of_interval left
    intro X lo hi
    exact allowed X lo (hi.trans right) (eq_of_le_of_hammingWeight_eq hi)
  have suffixPath : ParityReach f P B := by
    apply parityReach_of_interval right
    intro X lo hi
    exact allowed X (left.trans lo) hi (fun weight => (eq_of_le_of_hammingWeight_eq lo weight.symm).symm)
  exact prefixPath.trans suffixPath

/-- Open the two outer checks in one target and the middle check in the other.
The same promise separator works for both targets, while a coherent cut has
incompatible requirements at the two fixed probes. -/
theorem repair_pair_of_three_layers {U V L Z R : Word n}
    (positive : 0 < a) (room : c < n)
    (low : a < hammingWeight U) (lowMid : hammingWeight U < b)
    (midHigh : b < hammingWeight V) (high : hammingWeight V < c)
    (weightL : hammingWeight L = a) (weightZ : hammingWeight Z = b) (weightR : hammingWeight R = c)
    (left : L ≤ U) (toMid : U ≤ Z) (fromMid : Z ≤ V) (right : V ≤ R) :
    let F := repairParityTarget a b c (some L) none (some R)
    let G := repairParityTarget a b c none (some Z) none
    CriticalCut F (repairWeightCut b) ∧ CriticalCut G (repairWeightCut a) ∧
      RepairEndpointSeparator F (repairWeightCut b) ∧ RepairEndpointSeparator G (repairWeightCut b) ∧
      ParityReach F (fun _ => false) U ∧ ParityReach F V (fun _ => true) ∧ ParityReach G U V := by
  let F := repairParityTarget a b c (some L) none (some R)
  let G := repairParityTarget a b c none (some Z) none
  have cutF : CriticalCut F (repairWeightCut b) := by
    apply repairWeightCut_valid_of_empty (by omega) (by omega)
    intro X atB legal
    have impossible : (none : Option (Word n)) = some X :=
      ((onParity_repairParityTarget_iff _ _ _ X).mp legal).2.1 atB
    cases impossible
  have lowCutG : CriticalCut G (repairWeightCut a) := by
    apply repairWeightCut_valid_of_empty positive (by omega)
    intro X atA legal
    have impossible : (none : Option (Word n)) = some X :=
      ((onParity_repairParityTarget_iff _ _ _ X).mp legal).1 atA
    cases impossible
  have highCutG : CriticalCut G (repairWeightCut c) := by
    apply repairWeightCut_valid_of_empty (by omega) room.le
    intro X atC legal
    have impossible : (none : Option (Word n)) = some X :=
      ((onParity_repairParityTarget_iff _ _ _ X).mp legal).2.2 atC
    cases impossible
  have sepG : RepairEndpointSeparator G (repairWeightCut b) := by
    constructor
    · intro X reach
      have loWeight : hammingWeight X < a := of_decide_eq_true
        (lowCutG.true_of_parity_prefix reach)
      exact decide_eq_true (by omega)
    · intro X reach
      have hiWeight : ¬ hammingWeight X < c := of_decide_eq_false
        (highCutG.false_of_parity_suffix reach)
      exact decide_eq_false (by omega)
  have prefixPath : ParityReach F (fun _ => false) U := by
    apply parityReach_of_reserved_word (fun i => Bool.false_le (L i)) left
    intro X _ below same
    have wt := hammingWeight_mono below
    apply (onParity_repairParityTarget_iff _ _ _ X).mpr
    refine ⟨?_,fun atB => False.elim (by omega),fun atC => False.elim (by omega)⟩
    intro atA
    exact congrArg some (same (atA.trans weightL.symm)).symm
  have suffixPath : ParityReach F V (fun _ => true) := by
    apply parityReach_of_reserved_word right (fun i => Bool.le_true (R i))
    intro X above _ same
    have wt := hammingWeight_mono above
    apply (onParity_repairParityTarget_iff _ _ _ X).mpr
    refine ⟨fun atA => False.elim (by omega),fun atB => False.elim (by omega),?_⟩
    intro atC
    exact congrArg some (same (atC.trans weightR.symm)).symm
  have bridge : ParityReach G U V := by
    apply parityReach_of_reserved_word toMid fromMid
    intro X above below same
    have lowerWeight := hammingWeight_mono above
    have upperWeight := hammingWeight_mono below
    apply (onParity_repairParityTarget_iff _ _ _ X).mpr
    refine ⟨fun atA => False.elim (by omega),?_,fun atC => False.elim (by omega)⟩
    intro atB
    exact congrArg some (same (atB.trans weightZ.symm)).symm
  exact ⟨cutF,lowCutG,cutF.repairEndpointSeparator,sepG,prefixPath,suffixPath,bridge⟩

/-- A coherent cut for each of the two targets must disagree at a probe. -/
theorem repair_cuts_disagree_at_probe {F G cutF cutG : Word n → Bool} {U V : Word n}
    (prefixPath : ParityReach F (fun _ => false) U)
    (suffixPath : ParityReach F V (fun _ => true)) (bridge : ParityReach G U V)
    (fitF : CriticalCut F cutF) (fitG : CriticalCut G cutG) :
    cutF U ≠ cutG U ∨ cutF V ≠ cutG V := by
  by_contra! same
  have one := (fitF.true_of_parity_prefix prefixPath).symm.trans same.1
  have zero := (fitF.false_of_parity_suffix suffixPath).symm.trans same.2
  have increasing := fitG.le_of_parityReach bridge
  rw [← one,← zero] at increasing
  have impossible : false = true := Bool.le_iff_imp.mp increasing rfl
  cases impossible

private def coordinateBlock (start width : ℕ) (room : start+width ≤ n) : Finset (Fin n) :=
  Finset.univ.map (show Fin width ↪ Fin n from {
    toFun i := ⟨start+i.val,by have := i.isLt; omega⟩
    inj' := by
      intro i j eq
      have valEq := congrArg Fin.val eq
      change start+i.val = start+j.val at valEq
      exact Fin.ext (by omega)
  })

@[simp] private theorem coordinateBlock_card (start width : ℕ) (room : start+width ≤ n) :
    (coordinateBlock start width room).card = width := by
  simp [coordinateBlock]

private theorem mem_coordinateBlock {start width : ℕ} {room : start+width ≤ n} {i : Fin n} :
    i ∈ coordinateBlock start width room ↔ start ≤ i.val ∧ i.val < start+width := by
  unfold coordinateBlock
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    change start ≤ start+j.val ∧ start+j.val < start+width
    have := j.isLt
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨⟨i.val-start,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
    change start+(i.val-start) = i.val
    omega

private def supportWord (S : Finset (Fin n)) : Word n :=
  fun i => decide (i ∈ S)

private theorem supportWord_le {A B : Finset (Fin n)} (included : A ⊆ B) :
    supportWord A ≤ supportWord B := by
  intro i
  exact Bool.le_iff_imp.mpr fun yes => decide_eq_true (included (of_decide_eq_true yes))

private theorem supportWord_injective : Function.Injective (supportWord (n:=n)) := by
  intro A B equal
  ext i
  have same := congrFun equal i
  change decide (i ∈ A) = decide (i ∈ B) at same
  constructor
  · intro present
    exact of_decide_eq_true (same.symm.trans (decide_eq_true present))
  · intro present
    exact of_decide_eq_true (same.trans (decide_eq_true present))

@[simp] private theorem supportWord_weight (S : Finset (Fin n)) :
    hammingWeight (supportWord S) = S.card := by
  have support : Finset.univ.filter (fun i => supportWord S i = true) = S := by
    ext i
    simp [supportWord]
  rw [hammingWeight,support]

private def repairCandidates (initial bank : Finset (Fin n)) (m : ℕ) : Finset (Word n) :=
  (bank.powersetCard m).image (fun S => supportWord (initial ∪ S))

private theorem repairCandidates_card {initial bank : Finset (Fin n)}
    (disjoint : Disjoint initial bank) (m : ℕ) :
    (repairCandidates initial bank m).card = bank.card.choose m := by
  have inj : Set.InjOn (fun S => supportWord (initial ∪ S)) (bank.powersetCard m) := by
    intro A hA B hB eq
    have subA := (Finset.mem_powersetCard.mp hA).1
    have subB := (Finset.mem_powersetCard.mp hB).1
    have same := congrArg (fun S : Finset (Fin n) => S \ initial) (supportWord_injective eq)
    rwa [Finset.union_sdiff_cancel_left (disjoint.mono_right subA),
      Finset.union_sdiff_cancel_left (disjoint.mono_right subB)] at same
  rw [repairCandidates,Finset.card_image_of_injOn inj,Finset.card_powersetCard]

private theorem exists_reserved_word {initial bank : Finset (Fin n)} {m : ℕ}
    (disjoint : Disjoint initial bank) (Q : Finset (Word n)) (small : Q.card < bank.card.choose m) :
    ∃ X, X ∉ Q ∧ hammingWeight X = initial.card+m ∧
      supportWord initial ≤ X ∧ X ≤ supportWord (initial ∪ bank) := by
  obtain ⟨X,chosen,missed⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show Q.card < (repairCandidates initial bank m).card by rwa [repairCandidates_card disjoint])
  obtain ⟨S,allowed,rfl⟩ := Finset.mem_image.mp chosen
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp allowed
  refine ⟨_,missed,?_,supportWord_le Finset.subset_union_left,?_⟩
  · rw [supportWord_weight,Finset.card_union_of_disjoint (disjoint.mono_right sub),card]
  · exact supportWord_le (Finset.union_subset Finset.subset_union_left (sub.trans Finset.subset_union_right))

def repairLowProbe (m : ℕ) (room : 6*m ≤ n) : Word n :=
  supportWord (coordinateBlock 0 (2*m) (by omega))

def repairHighProbe (m : ℕ) (room : 6*m ≤ n) : Word n :=
  supportWord (coordinateBlock 0 (2*m) (by omega) ∪ coordinateBlock (2*m) (2*m) (by omega))

/-- Fewer than `(2*m).choose m` queries can miss the reserved word in each
of three separate layers. The two resulting targets agree on every query,
yet no two coherent cuts can give identical answers at both fixed probes. -/
theorem exists_query_indistinguishable_repair_worlds {m : ℕ} (positive : 0 < m)
    (room : 6*m ≤ n) (Q : Finset (Word n)) (small : Q.card < (2*m).choose m) :
    ∃ F G : Word n → Bool,
      (∀ X ∈ Q, F X = repairParityTarget m (3*m) (5*m) none none none X ∧
        G X = repairParityTarget m (3*m) (5*m) none none none X) ∧
      CriticalCut F (repairWeightCut (3*m)) ∧ CriticalCut G (repairWeightCut m) ∧
      RepairEndpointSeparator F (repairWeightCut (3*m)) ∧
      RepairEndpointSeparator G (repairWeightCut (3*m)) ∧
      ∀ cutF cutG, CriticalCut F cutF → CriticalCut G cutG →
        cutF (repairLowProbe m room) ≠ cutG (repairLowProbe m room) ∨
        cutF (repairHighProbe m room) ≠ cutG (repairHighProbe m room) := by
  let S₀ := coordinateBlock (n:=n) 0 (2*m) (by omega)
  let S₁ := coordinateBlock (n:=n) (2*m) (2*m) (by omega)
  let S₂ := coordinateBlock (n:=n) (4*m) (2*m) (by omega)
  have apart₀₁ : Disjoint S₀ S₁ := by
    apply Finset.disjoint_left.mpr
    intro i in₀ in₁
    have lo := mem_coordinateBlock.mp in₁
    have hi := mem_coordinateBlock.mp in₀
    omega
  have apart₂ : Disjoint (S₀ ∪ S₁) S₂ := by
    apply Finset.disjoint_left.mpr
    intro i inside in₂
    have lo := mem_coordinateBlock.mp in₂
    rcases Finset.mem_union.mp inside with in₀ | in₁
    · have hi := mem_coordinateBlock.mp in₀
      omega
    · have hi := mem_coordinateBlock.mp in₁
      omega
  obtain ⟨L,missL,weightL,_,left⟩ := exists_reserved_word
    (initial := ∅) (bank := S₀) (m := m) (by simp) Q
    (by simpa [S₀] using small)
  obtain ⟨Z,missZ,weightZ,toMid,fromMid⟩ := exists_reserved_word
    (m := m) apart₀₁ Q (by simpa [S₁] using small)
  obtain ⟨R,missR,weightR,right,_⟩ := exists_reserved_word
    (m := m) apart₂ Q (by simpa [S₂] using small)
  let U := repairLowProbe m room
  let V := repairHighProbe m room
  have UWeight : hammingWeight U = 2*m := by simp [U,repairLowProbe]
  have VWeight : hammingWeight V = 4*m := by
    change hammingWeight (supportWord (S₀ ∪ S₁)) = _
    simp only [supportWord_weight,Finset.card_union_of_disjoint apart₀₁,S₀,S₁,coordinateBlock_card]
    omega
  have lw : hammingWeight L = m := by simpa using weightL
  have zw : hammingWeight Z = 3*m := by
    rw [show S₀.card = 2*m by simp [S₀]] at weightZ
    omega
  have rw₀ : hammingWeight R = 5*m := by
    rw [Finset.card_union_of_disjoint apart₀₁,show S₀.card = 2*m by simp [S₀],
      show S₁.card = 2*m by simp [S₁]] at weightR
    omega
  have first : L ≤ U := by simpa [U,repairLowProbe,S₀] using left
  have centerLeft : U ≤ Z := toMid
  have centerRight : Z ≤ V := fromMid
  have last : V ≤ R := right
  obtain ⟨cutF,cutG,sepF,sepG,prefixPath,suffixPath,bridge⟩ :=
    repair_pair_of_three_layers positive (show 5*m < n by omega)
      (by rw [UWeight]; omega) (by rw [UWeight]; omega)
      (by rw [VWeight]; omega) (by rw [VWeight]; omega)
      lw zw rw₀ first centerLeft centerRight last
  refine ⟨repairParityTarget m (3*m) (5*m) (some L) none (some R),
    repairParityTarget m (3*m) (5*m) none (some Z) none,?_,cutF,cutG,sepF,sepG,?_⟩
  · intro X queried
    have differentL : L ≠ X := fun same => missL (same.symm ▸ queried)
    have differentZ : Z ≠ X := fun same => missZ (same.symm ▸ queried)
    have differentR : R ≠ X := fun same => missR (same.symm ▸ queried)
    simp [repairParityTarget,differentL,differentZ,differentR]
  · intro cutF cutG fitF fitG
    exact repair_cuts_disagree_at_probe prefixPath suffixPath bridge fitF fitG

theorem repair_critical_arity_room {t : ℕ} (large : 2 ≤ t) :
    0 < 2^t-2 ∧ 6*(2^t-2) ≤ 6*(2^t-1)-1 := by
  have pow : (2 : ℕ)^2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) large
  omega

end PEqualNP.ResolutionCover.SliceComparator
