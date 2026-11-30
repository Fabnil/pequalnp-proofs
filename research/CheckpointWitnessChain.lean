import PerTargetBridge
import PromiseCriticalPair

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open scoped BigOperators

variable {m p M : ℕ} {V W : PairVerifier m}

private abbrev Word (m p : ℕ) := Fin (6*m+p) → Bool

def glueTrack {α : Type*} (cut : ℕ) (L R : ℕ → α) (w : ℕ) : α :=
  if w ≤ cut then L w else R w

theorem glueTrack_mono {α : Type*} [Preorder α]
    {cut : ℕ} {L R : ℕ → α} (low : Monotone L) (high : Monotone R) (meet : L cut = R cut) :
    Monotone (glueTrack cut L R) := by
  intro i j ordered
  by_cases early : j ≤ cut
  · simpa [glueTrack,early,ordered.trans early] using low ordered
  · by_cases before : i ≤ cut
    · have cross := (low before).trans (meet.symm ▸ high (Nat.le_of_lt (Nat.lt_of_not_ge early)))
      simpa [glueTrack,before,early] using cross
    · simpa [glueTrack,before,early] using high ordered

private theorem weight_track {n : ℕ} {A B : Fin n → Bool} (ordered : A ≤ B) :
    ∃ Q : ℕ → Fin n → Bool, Monotone Q ∧ Q (hammingWeight A) = A ∧
      Q (hammingWeight B) = B ∧ ∀ w, hammingWeight A ≤ w → w ≤ hammingWeight B →
        hammingWeight (Q w) = w := by
  let parity (X : Fin n → Bool) := decide (hammingWeight X % 2 = 0)
  have path : ParityReach parity A B := parityReach_of_interval ordered (fun _ _ _ => rfl)
  obtain ⟨Q,grows,start,finish,levels⟩ := path.exists_weightTrack rfl
  exact ⟨Q,grows,start,finish,fun w lo hi => (levels w lo hi).1⟩

theorem full_track_through {n : ℕ} {A B : Fin n → Bool}
    (ordered : A ≤ B) (strict : hammingWeight A < hammingWeight B) :
    ∃ Q : ℕ → Fin n → Bool, Monotone Q ∧ Q 0 = (fun _ => false) ∧
      Q (hammingWeight A) = A ∧ Q (hammingWeight B) = B ∧ Q n = (fun _ => true) ∧
      ∀ w, w ≤ n → hammingWeight (Q w) = w := by
  obtain ⟨P,pMono,pZero,pEnd,pWeight⟩ := weight_track (fun i => Bool.false_le (A i))
  obtain ⟨C,cMono,cStart,cEnd,cWeight⟩ := weight_track ordered
  obtain ⟨R,rMono,rStart,rTop,rWeight⟩ := weight_track (fun i => Bool.le_true (B i))
  let middle := glueTrack (hammingWeight B) C R
  let Q := glueTrack (hammingWeight A) P middle
  have zeroWeight : hammingWeight (fun _ : Fin n => false) = 0 := by simp [hammingWeight]
  have topWeight : hammingWeight (fun _ : Fin n => true) = n := by simp [hammingWeight]
  rw [zeroWeight] at pZero pWeight
  rw [topWeight] at rTop rWeight
  have middleMono : Monotone middle := glueTrack_mono cMono rMono (cEnd.trans rStart.symm)
  have meets : P (hammingWeight A) = middle (hammingWeight A) := by
    simp [middle,glueTrack,strict.le,cStart,pEnd]
  refine ⟨Q,glueTrack_mono pMono middleMono meets,?_,?_,?_,?_,?_⟩
  · simp [Q,glueTrack,pZero]
  · simp [Q,glueTrack,pEnd]
  · simp [Q,middle,glueTrack,not_le_of_gt strict,cEnd]
  · have cap := hammingWeight_mono (fun i => Bool.le_true (B i))
    rw [topWeight] at cap
    have below : hammingWeight A < n := strict.trans_le cap
    by_cases same : n ≤ hammingWeight B
    · have equal := same.antisymm cap
      have bTop : B = fun _ => true := by rw [←rStart,←equal,rTop]
      change glueTrack (hammingWeight A) P middle n = _
      rw [glueTrack,ite_eq_right (not_le_of_gt below)]
      change glueTrack (hammingWeight B) C R n = _
      rw [glueTrack,ite_eq_left same]
      exact ((congrArg C equal).trans cEnd).trans bTop
    · simp [Q,middle,glueTrack,not_le_of_gt below,same,rTop]
  · intro w room
    by_cases before : w ≤ hammingWeight A
    · simpa [Q,glueTrack,before] using pWeight w (Nat.zero_le w) before
    · by_cases after : w ≤ hammingWeight B
      · simpa [Q,middle,glueTrack,before,after] using cWeight w (Nat.le_of_not_ge before) after
      · simpa [Q,middle,glueTrack,before,after] using rWeight w (Nat.le_of_not_ge after) room

/-- Ordered promised drops that start and end at the extremes of the cube. -/
structure CheckpointWitnessPairs (p : ℕ) (V W : PairVerifier m) (M : ℕ) where
  left : Fin (M-1) → Word m p
  right : Fin (M-1) → Word m p
  up : ∀ i, left i ≤ right i
  ordered : ∀ ⦃i j⦄, i < j → right i ≤ left j
  left_true : ∀ i, pairParity p V W (left i) = true
  right_false : ∀ i, pairParity p V W (right i) = false
  promised_left : ∀ i, CheckpointPromise p V W (left i)
  promised_right : ∀ i, CheckpointPromise p V W (right i)
  first : ∀ i, i.val = 0 → left i = (fun _ => false)
  last : ∀ i, i.val+1 = M-1 → right i = (fun _ => true)

theorem CheckpointWitnessPairs.hasRankDropPairs (C : CheckpointWitnessPairs p V W M) :
    HasRankDropPairs (pairParity p V W) (M-1) (fun _ => false) (fun _ => true) :=
  ⟨fun _ => Bool.false_le _,C.left,C.right,
    fun i => ⟨fun _ => Bool.false_le _,C.up i,fun _ => Bool.le_true _,
      C.left_true i,C.right_false i⟩,C.ordered⟩

private def witnessBanks (m p : ℕ) : Word m p :=
  packWord (fun _ => false) (fun _ => true) (fun _ => true)

private theorem witnessBanks_weight : hammingWeight (witnessBanks m p) = 4*m := by
  let X := witnessBanks m p
  have toNat (i : Fin (6*m+p)) : (X i).toNat = if X i = true then 1 else 0 := by
    cases X i <;> rfl
  have count : hammingWeight X = ∑ i, (X i).toNat := by
    simp_rw [toNat]
    rw [← Finset.sum_filter]
    simp [hammingWeight]
  rw [count]
  let bits : PairPorts m p → Bool :=
    Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (fun _ => false)))
  change (∑ i, (bits ((layoutIndex m p).symm i)).toNat) = 4*m
  rw [Equiv.sum_comp (layoutIndex m p).symm (fun j => (bits j).toNat)]
  simp [bits,Fintype.sum_sum_type,Fintype.card_prod]
  omega

/-- Delay all data bits until the two witness banks are full. Once the
checkpoint weights are avoided, the target is parity outside and
opposite parity inside the middle region on this chain. -/
private theorem witness_bank_track (positive : 0 < m) :
    ∃ Q : ℕ → Word m p, Monotone Q ∧ Q 0 = (fun _ => false) ∧
      Q (6*m+p) = (fun _ => true) ∧ ∀ w, w ≤ 6*m+p → w ≠ 2*m → w ≠ 4*m →
        CheckpointPromise p V W (Q w) ∧ pairParity p V W (Q w) =
          (if 2*m < w ∧ w < 4*m then decide (w%2=1) else decide (w%2=0)) := by
  have blank : hammingWeight (fun _ : Fin (6*m+p) => false) = 0 := by simp [hammingWeight]
  have full := witnessBanks_weight (m:=m) (p:=p)
  have growsHere : hammingWeight (fun _ : Fin (6*m+p) => false) <
      hammingWeight (witnessBanks m p) := by rw [blank,full]; omega
  obtain ⟨Q,grows,atBottom,_,atBanks,atTop,weight⟩ :=
    full_track_through (fun i => Bool.false_le (witnessBanks m p i)) growsHere
  rw [full] at atBanks
  refine ⟨Q,grows,atBottom,atTop,fun w cap low high => ?_⟩
  have level := weight w cap
  refine ⟨Or.inl ⟨by rwa [level],by rwa [level]⟩,?_⟩
  by_cases middle : 2*m < w ∧ w < 4*m
  · let i : Fin m := ⟨0,positive⟩
    have off (b : Fin 2) : Q w (dataPort i b) = false := by
      have below := grows middle.2.le (dataPort (p:=p) i b)
      rw [atBanks] at below
      simp only [witnessBanks,packWord_dataPort] at below
      cases bit : Q w (dataPort i b) <;> simp_all [Bool.le_iff_imp]
    have notOneHot : ¬ oneHotAt dataPort (Q w) := by
      intro valid
      have clash := valid i
      rw [off 0,off 1] at clash
      cases clash
    rcases Nat.mod_two_eq_zero_or_one w with even | odd
    · simp [pairParity,twoCheckpointParity,level,low,high,middle,notOneHot,even]
    · simp [pairParity,twoCheckpointParity,level,low,high,middle,notOneHot,odd]
  · simp [pairParity,twoCheckpointParity,level,low,high,middle]

def leftLevel (m j : ℕ) : ℕ :=
  if j < m then 2*j else if j < 2*m then 2*j+1 else 2*j+2

def rightLevel (m j : ℕ) : ℕ :=
  if j+1 = 2*m then 4*m+1 else leftLevel m j+1

/-- Read the fixed pairs of levels from a full track whose middle is
opposite parity and whose used levels are promised. -/
def checkpoint_pairs_of_track (positive : 0 < m) (shape : 6*m+p+1 = 2*M)
    (Q : ℕ → Word m p) (grows : Monotone Q) (atZero : Q 0 = (fun _ => false))
    (atTop : Q (6*m+p) = (fun _ => true))
    (labels : ∀ w, w ≤ 6*m+p → w ≠ 2*m → w ≠ 4*m →
      CheckpointPromise p V W (Q w) ∧ pairParity p V W (Q w) =
        (if 2*m < w ∧ w < 4*m then decide (w%2=1) else decide (w%2=0))) :
    CheckpointWitnessPairs p V W M := by
  let L (i : Fin (M-1)) := leftLevel m i.val
  let R (i : Fin (M-1)) := rightLevel m i.val
  have budget (i : Fin (M-1)) : R i ≤ 6*m+p := by
    have bound := i.isLt
    dsimp [R,rightLevel,leftLevel]
    split_ifs <;> omega
  have across (i : Fin (M-1)) : L i ≤ R i := by
    dsimp [L,R,rightLevel,leftLevel]
    split_ifs <;> omega
  have leftSkip (i : Fin (M-1)) : L i ≠ 2*m ∧ L i ≠ 4*m := by
    dsimp [L,leftLevel]
    split_ifs <;> omega
  have rightSkip (i : Fin (M-1)) : R i ≠ 2*m ∧ R i ≠ 4*m := by
    dsimp [R,rightLevel,leftLevel]
    split_ifs <;> omega
  have leftProp (i : Fin (M-1)) := labels (L i) ((across i).trans (budget i))
    (leftSkip i).1 (leftSkip i).2
  have rightProp (i : Fin (M-1)) := labels (R i) (budget i) (rightSkip i).1 (rightSkip i).2
  refine ⟨Q ∘ L,Q ∘ R,fun i => grows (across i),?_,?_,?_,
    fun i => (leftProp i).1,fun i => (rightProp i).1,?_,?_⟩
  · intro i j order
    change i.val < j.val at order
    apply grows
    dsimp [L,R,rightLevel,leftLevel]
    split_ifs <;> omega
  · intro i
    rw [Function.comp_apply,(leftProp i).2]
    dsimp [L,leftLevel]
    split_ifs <;> exact decide_eq_true (by omega)
  · intro i
    rw [Function.comp_apply,(rightProp i).2]
    dsimp [R,rightLevel,leftLevel]
    split_ifs <;> exact decide_eq_false (by omega)
  · intro i first
    have start : L i = 0 := by simp [L,leftLevel,first,positive]
    simpa only [Function.comp_apply,start] using atZero
  · intro i last
    have high : 2*m ≤ i.val := by omega
    have past : ¬ i.val+1=2*m := by omega
    have finish : R i = 6*m+p := by
      simp only [R,rightLevel,leftLevel,ite_eq_right past,
        ite_eq_right (show ¬ i.val < m by omega),ite_eq_right (not_lt_of_ge high)]
      omega
    simpa only [Function.comp_apply,finish] using atTop

/-- This chain avoids both checkpoint layers for every verifier pair.
The middle drops use the opposite-parity region with unset data rails. -/
theorem checkpoint_unconditional_pairs (positive : 0 < m) (shape : 6*m+p+1 = 2*M) :
    Nonempty (CheckpointWitnessPairs p V W M) := by
  obtain ⟨Q,grows,atZero,atTop,labels⟩ := witness_bank_track (V:=V) (W:=W) (p:=p) positive
  exact ⟨checkpoint_pairs_of_track positive shape Q grows atZero atTop labels⟩

section Error

variable {I : Type*} [Fintype I]

noncomputable def checkpointPointError (V W : PairVerifier m) (F : I → Word m p → Bool)
    (mass : I → ℝ) (X : Word m p) : ℝ :=
  ∑ j, if F j X = pairParity p V W X then 0 else mass j

private theorem intact_card_le (C : CheckpointWitnessPairs p V W M)
    (F : Word m p → Bool) (rank : Word m p → ℕ) (K : ℕ)
    (mono : Monotone rank)
    (rises : ∀ ⦃A B⦄, A ≤ B → F A = true → F B = false → rank A < rank B)
    (bounded : ∀ X, rank X ≤ K) :
    (Finset.univ.filter fun i : Fin (M-1) => F (C.left i) = true ∧ F (C.right i) = false).card
      ≤ K := by
  classical
  let intact := (Finset.univ : Finset (Fin (M-1))).filter
    (fun i => F (C.left i) = true ∧ F (C.right i) = false)
  have raise (i : Fin (M-1)) (member : i ∈ intact) :
      rank (C.left i) < rank (C.right i) := by
    have labels := (Finset.mem_filter.mp member).2
    exact rises (C.up i) labels.1 labels.2
  have distinct : Set.InjOn (rank ∘ C.left) (↑intact : Set (Fin (M-1))) := by
    intro i hi j hj equal
    change rank (C.left i) = rank (C.left j) at equal
    rcases lt_trichotomy i j with before | same | after
    · exact False.elim (((raise i hi).trans_le (mono (C.ordered before))).ne equal)
    · exact same
    · exact False.elim (((raise j hj).trans_le (mono (C.ordered after))).ne equal.symm)
  have fits : intact.image (rank ∘ C.left) ⊆ Finset.range K := by
    intro k member
    obtain ⟨i,hit,rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_range.mpr ((raise i hit).trans_le (bounded _))
  change intact.card ≤ K
  rw [← Finset.card_image_of_injOn distinct,← Finset.card_range K]
  exact Finset.card_le_card fits

/-- The expected sum of errors at the two endpoints of every certified
drop is at least the pair count minus the available rank. -/
theorem CheckpointWitnessPairs.summed_errors_ge
    (C : CheckpointWitnessPairs p V W M) (F : I → Word m p → Bool)
    (rank : I → Word m p → ℕ) (K : ℕ) (mono : ∀ j, Monotone (rank j))
    (rises : ∀ j ⦃A B⦄, A ≤ B → F j A = true → F j B = false → rank j A < rank j B)
    (bounded : ∀ j X, rank j X ≤ K)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) :
    ((M-1 : ℕ) : ℝ)-(K : ℝ) ≤
      (∑ i, checkpointPointError V W F mass (C.left i)) +
        ∑ i, checkpointPointError V W F mass (C.right i) := by
  classical
  let keeps (j : I) (i : Fin (M-1)) : Prop := F j (C.left i) = true ∧ F j (C.right i) = false
  have point (i : Fin (M-1)) :
      1 ≤ (∑ j, if keeps j i then mass j else 0) +
        checkpointPointError V W F mass (C.left i) + checkpointPointError V W F mass (C.right i) := by
    rw [← total,checkpointPointError,checkpointPointError,C.left_true,C.right_false,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases yes : F j (C.left i) = true <;> by_cases no : F j (C.right i) = false <;>
      simp [keeps,yes,no,nonneg j]
  have count :
      (∑ i : Fin (M-1), ∑ j, if keeps j i then mass j else 0) ≤ (K : ℝ) := calc
    _ = ∑ j, mass j * ((Finset.univ.filter fun i : Fin (M-1) => keeps j i).card : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul,mul_comm]
    _ ≤ ∑ j, mass j*(K : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have fit : (Finset.univ.filter fun i : Fin (M-1) => keeps j i).card ≤ K :=
        intact_card_le C (F j) (rank j) K (mono j) (rises j) (bounded j)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast fit) (nonneg j)
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]
  have summed := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
  have base : (∑ _ : Fin (M-1), (1 : ℝ)) = ((M-1 : ℕ) : ℝ) := by simp
  rw [base,Finset.sum_add_distrib,Finset.sum_add_distrib] at summed
  linarith

private theorem sum_error_except {J : Type*} [Fintype J] (E : J → ℝ)
    (i : J) (ε : ℝ) (cap : ∀ j, E j ≤ ε) :
    (∑ j, E j) ≤ ((Fintype.card J-1 : ℕ) : ℝ)*ε + E i := by
  classical
  calc
    _ = (∑ j ∈ Finset.univ.erase i, E j) + E i :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    _ ≤ (∑ _j ∈ Finset.univ.erase i, ε) + E i :=
      add_le_add (Finset.sum_le_sum fun j _ => cap j) le_rfl
    _ = _ := by simp [nsmul_eq_mul]

/-- At the universal boundary, improving accuracy at the two extremes
can save at most K/M in total, even for input-dependent scores. -/
theorem CheckpointWitnessPairs.endpoint_improvement_le
    (C : CheckpointWitnessPairs p V W M) (large : 2 ≤ M) (F : I → Word m p → Bool)
    (rank : I → Word m p → ℕ) (K : ℕ) (mono : ∀ j, Monotone (rank j))
    (rises : ∀ j ⦃A B⦄, A ≤ B → F j A = true → F j B = false → rank j A < rank j B)
    (bounded : ∀ j X, rank j X ≤ K)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W F mass X ≤ 1/2-(K : ℝ)/(2*(M : ℝ))) :
    let ε : ℝ := 1/2-(K : ℝ)/(2*(M : ℝ))
    (ε-checkpointPointError V W F mass (fun _ => false)) +
      (ε-checkpointPointError V W F mass (fun _ => true)) ≤ (K : ℝ)/(M : ℝ) := by
  let ε : ℝ := 1/2-(K : ℝ)/(2*(M : ℝ))
  let first : Fin (M-1) := ⟨0,by omega⟩
  let last : Fin (M-1) := ⟨M-2,by omega⟩
  have begin : C.left first = (fun _ => false) := C.first first rfl
  have finish : C.right last = (fun _ => true) := C.last last (by dsimp [last]; omega)
  have lower := C.summed_errors_ge F rank K mono rises bounded mass nonneg total
  have left := sum_error_except (fun i => checkpointPointError V W F mass (C.left i))
    first ε (fun i => error _ (C.promised_left i))
  have right := sum_error_except (fun i => checkpointPointError V W F mass (C.right i))
    last ε (fun i => error _ (C.promised_right i))
  simp only [Fintype.card_fin,begin,finish] at left right
  have firstCast : ((M-1 : ℕ) : ℝ) = (M : ℝ)-1 :=
    by rw [Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_one]
  have otherCast : ((M-1-1 : ℕ) : ℝ) = (M : ℝ)-2 := by
    rw [show M-1-1=M-2 by omega,Nat.cast_sub large]
    norm_num
  rw [firstCast] at lower
  rw [otherCast] at left right
  have gap : 2*((M : ℝ)-1)*ε-((M : ℝ)-1)+(K : ℝ) = (K : ℝ)/(M : ℝ) := by
    have positive : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M from by omega)
    dsimp [ε]
    field_simp [ne_of_gt positive]
    ring
  change (ε-checkpointPointError V W F mass (fun _ => false)) +
    (ε-checkpointPointError V W F mass (fun _ => true)) ≤ _
  nlinarith [lower,left,right,gap]

theorem CheckpointWitnessPairs.endpoint_improvement_of_compiled {s t : ℕ}
    (track : CheckpointWitnessPairs p V W M) (large : 2 ≤ M)
    (F : I → Word m p → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W F mass X ≤ 1/2-((2^t-1 : ℕ) : ℝ)/(2*(M : ℝ))) :
    let K : ℝ := ((2^t-1 : ℕ) : ℝ)
    let ε : ℝ := 1/2-K/(2*(M : ℝ))
    (ε-checkpointPointError V W F mass (fun _ => false)) +
      (ε-checkpointPointError V W F mass (fun _ => true)) ≤ K/(M : ℝ) := by
  have boundedRank (j : I) : ∃ rank : Word m p → ℕ, Monotone rank ∧
      (∀ ⦃A B⦄, A ≤ B → F j A = true → F j B = false → rank A < rank B) ∧
      ∀ X, rank X ≤ 2^t-1 := by
    obtain ⟨rank,mono,rises,cap,_,_⟩ := monotone_rank_guards_of_negationComputes (compiled j)
    exact ⟨rank,mono,rises,fun X => by have := cap X; omega⟩
  choose rank mono rises bounded using boundedRank
  exact track.endpoint_improvement_le large F rank (2^t-1) mono rises bounded
    mass nonneg total error

theorem checkpoint_endpoint_improvement_le {s t : ℕ} (positive : 0 < m)
    (shape : 6*m+p+1 = 2*M)
    (F : I → Word m p → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W F mass X ≤ 1/2-((2^t-1 : ℕ) : ℝ)/(2*(M : ℝ))) :
    let K : ℝ := ((2^t-1 : ℕ) : ℝ)
    let ε : ℝ := 1/2-K/(2*(M : ℝ))
    (ε-checkpointPointError V W F mass (fun _ => false)) +
      (ε-checkpointPointError V W F mass (fun _ => true)) ≤ K/(M : ℝ) := by
  obtain ⟨track⟩ := checkpoint_unconditional_pairs (V:=V) (W:=W) positive shape
  exact track.endpoint_improvement_of_compiled (by omega) F compiled mass nonneg total error

end Error

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
