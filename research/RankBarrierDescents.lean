import RankBarrierFamily
import ParityReachInterval

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

variable {n q : ℕ} {h : (Fin n → Bool) → Bool}

private theorem rails_fix_data {a b c d : Bool}
    (dataOrder : a ≤ b) (railOrder : c ≤ d) (aLegal : c = !a) (bLegal : d = !b) : a = b := by
  cases a <;> cases b
  · rfl
  · rw [aLegal,bLegal] at railOrder
    exact False.elim ((by decide : ¬ true ≤ false) railOrder)
  · exact False.elim ((by decide : ¬ true ≤ false) dataOrder)
  · rfl

private theorem bit_between {a b c : Bool} (low : a ≤ b) (high : b ≤ c) (same : a = c) : b = a :=
  le_antisymm (high.trans_eq same.symm) low

private theorem leftGuard_interval {A X B : Word n q} (low : A ≤ X) (high : X ≤ B)
    (start : leftGuard h A) (finish : leftGuard h B) : leftGuard h X := by
  have fixedData (i : Fin n) : data A i = data B i :=
    rails_fix_data ((low.trans high) (dataCoord n q i)) ((low.trans high) (leftRailCoord n q i))
      (start.2.2.1 i) (finish.2.2.1 i)
  have midData : data X = data A := funext fun i =>
    bit_between (low (dataCoord n q i)) (high (dataCoord n q i)) (fixedData i)
  refine ⟨?_,?_,?_, by rw [midData]; exact start.2.2.2⟩
  · exact (bit_between (low (sideCoord n q)) (high (sideCoord n q))
      (start.1.trans finish.1.symm)).trans start.1
  · intro i
    exact (bit_between (low (rightRailCoord n q i)) (high (rightRailCoord n q i))
      ((start.2.1 i).trans (finish.2.1 i).symm)).trans (start.2.1 i)
  · intro i
    rw [midData]
    have railFixed := (start.2.2.1 i).trans ((congrArg Bool.not (fixedData i)).trans (finish.2.2.1 i).symm)
    exact (bit_between (low (leftRailCoord n q i)) (high (leftRailCoord n q i)) railFixed).trans
      (start.2.2.1 i)

private theorem rightGuard_interval {A X B : Word n q} (low : A ≤ X) (high : X ≤ B)
    (start : rightGuard h A) (finish : rightGuard h B) : rightGuard h X := by
  have fixedData (i : Fin n) : data A i = data B i :=
    rails_fix_data ((low.trans high) (dataCoord n q i)) ((low.trans high) (rightRailCoord n q i))
      (start.2.2.1 i) (finish.2.2.1 i)
  have midData : data X = data A := funext fun i =>
    bit_between (low (dataCoord n q i)) (high (dataCoord n q i)) (fixedData i)
  refine ⟨?_,?_,?_, by rw [midData]; exact start.2.2.2⟩
  · exact (bit_between (low (sideCoord n q)) (high (sideCoord n q))
      (start.1.trans finish.1.symm)).trans start.1
  · intro i
    exact (bit_between (low (leftRailCoord n q i)) (high (leftRailCoord n q i))
      ((start.2.1 i).trans (finish.2.1 i).symm)).trans (start.2.1 i)
  · intro i
    rw [midData]
    have railFixed := (start.2.2.1 i).trans ((congrArg Bool.not (fixedData i)).trans (finish.2.2.1 i).symm)
    exact (bit_between (low (rightRailCoord n q i)) (high (rightRailCoord n q i)) railFixed).trans
      (start.2.2.1 i)

private theorem not_left_le_right (mono : Monotone h) {A B : Word n q}
    (left : leftGuard h A) (right : rightGuard h B) : ¬ A ≤ B := by
  intro order
  have rise := mono (show data A ≤ data B from fun i => order (dataCoord n q i))
  rw [left.2.2.2,right.2.2.2] at rise
  exact (by decide : ¬ true ≤ false) rise

private theorem not_right_le_left {A B : Word n q} (right : rightGuard h A)
    (left : leftGuard h B) : ¬ A ≤ B := by
  intro order
  have rise : side A ≤ side B := order (sideCoord n q)
  rw [right.1,left.1] at rise
  exact (by decide : ¬ true ≤ false) rise

private theorem target_of_left {X : Word n q} (guard : leftGuard h X) :
    target h X = decide (hammingWeight (leftControl X) % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp [target,guard,rightGuard,guard.1]

private theorem target_of_right {X : Word n q} (guard : rightGuard h X) :
    target h X = decide (hammingWeight (rightControl X) % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp [target,guard,leftGuard,guard.1]

/-- Count half the control weight between witnesses. The region below the
first witness has rank zero, and the region after the last has rank q. -/
private noncomputable def branchRank (guard : Word n q → Prop)
    (control : Word n q → Fin (2*q) → Bool) (X : Word n q) : ℕ := by
  classical
  exact if ∃ A, A ≤ X ∧ guard A then
    if ∃ B, X ≤ B ∧ guard B then hammingWeight (control X)/2 else q
    else 0

private theorem control_weight_le (u : Fin (2*q) → Bool) : hammingWeight u ≤ 2*q :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

private theorem branchRank_le (guard : Word n q → Prop)
    (control : Word n q → Fin (2*q) → Bool) (X : Word n q) : branchRank guard control X ≤ q := by
  classical
  unfold branchRank
  split_ifs
  · have := control_weight_le (control X)
    omega
  · rfl
  · exact Nat.zero_le _

private theorem branchRank_mono (guard : Word n q → Prop)
    {control : Word n q → Fin (2*q) → Bool} (mono : Monotone control) :
    Monotone (branchRank guard control) := by
  classical
  intro X Y order
  by_cases below : ∃ A, A ≤ X ∧ guard A
  · have below' : ∃ A, A ≤ Y ∧ guard A := by
      obtain ⟨A,low,valid⟩ := below
      exact ⟨A,low.trans order,valid⟩
    by_cases above' : ∃ B, Y ≤ B ∧ guard B
    · have above : ∃ B, X ≤ B ∧ guard B := by
        obtain ⟨B,high,valid⟩ := above'
        exact ⟨B,order.trans high,valid⟩
      simpa only [branchRank,ite_eq_left below,ite_eq_left below',ite_eq_left above,ite_eq_left above']
        using Nat.div_le_div_right (hammingWeight_mono (mono order))
    · have atY : branchRank guard control Y = q := by simp [branchRank,below',above']
      rw [atY]
      exact branchRank_le guard control X
  · simp [branchRank,below]

private theorem branchRank_rises {guard : Word n q → Prop}
    {control : Word n q → Fin (2*q) → Bool} (mono : Monotone control)
    (within : ∀ ⦃A X B⦄, A ≤ X → X ≤ B → guard A → guard B → guard X)
    {X Y : Word n q} (order : X ≤ Y) (start : guard X)
    (odd : hammingWeight (control X) % 2 = 1)
    (finish : guard Y → hammingWeight (control Y) % 2 ≠ 1) :
    branchRank guard control X < branchRank guard control Y := by
  classical
  have below : ∃ A, A ≤ X ∧ guard A := ⟨X,le_rfl,start⟩
  have above : ∃ B, X ≤ B ∧ guard B := ⟨X,le_rfl,start⟩
  have below' : ∃ A, A ≤ Y ∧ guard A := ⟨X,order,start⟩
  simp only [branchRank,ite_eq_left below,ite_eq_left above,ite_eq_left below']
  split
  next above' =>
    obtain ⟨B,high,last⟩ := above'
    have ends := finish (within order high start last)
    have grows := hammingWeight_mono (mono order)
    omega
  next =>
    have cap := control_weight_le (control X)
    omega

private theorem branchRank_zero {guard : Word n q → Prop} {control : Word n q → Fin (2*q) → Bool}
    {X : Word n q} (absent : ∀ A, A ≤ X → ¬ guard A) : branchRank guard control X = 0 := by
  classical
  have none : ¬ ∃ A, A ≤ X ∧ guard A := fun ⟨A,low,present⟩ => absent A low present
  simp [branchRank,none]

private theorem target_dropCount_le (mono : Monotone h) (X : Word n q) :
    dropCount (target h) X ≤ q := by
  let L : Word n q → ℕ := branchRank (leftGuard h) leftControl
  let R : Word n q → ℕ := branchRank (rightGuard h) rightControl
  have lControl : Monotone (leftControl (n := n) (q := q)) :=
    fun _ _ order i => order (leftControlCoord n q i)
  have rControl : Monotone (rightControl (n := n) (q := q)) :=
    fun _ _ order i => order (rightControlCoord n q i)
  have rankMono : Monotone (fun Y => max (L Y) (R Y)) :=
    fun _ _ order => max_le_max (branchRank_mono _ lControl order) (branchRank_mono _ rControl order)
  apply le_trans (dropCount_le_rank (target h) rankMono ?_ X)
    (max_le (branchRank_le _ _ X) (branchRank_le _ _ X))
  intro A B order start finish
  have active : (leftGuard h A ∧ hammingWeight (leftControl A) % 2 = 1) ∨
      (rightGuard h A ∧ hammingWeight (rightControl A) % 2 = 1) := of_decide_eq_true start
  rcases active with ⟨left,odd⟩ | ⟨right,odd⟩
  · have absent : R A = 0 := branchRank_zero (fun Y low guard => (not_right_le_left guard left) low)
    have rise := branchRank_rises lControl (fun _ _ _ => leftGuard_interval) order left odd (by
      intro guard odd
      rw [target_of_left guard,decide_eq_true odd] at finish
      contradiction)
    change L A < L B at rise
    simp only [absent,Nat.max_zero]
    exact rise.trans_le (le_max_left _ _)
  · have absent : L A = 0 := branchRank_zero (fun Y low guard => (not_left_le_right mono guard right) low)
    have rise := branchRank_rises rControl (fun _ _ _ => rightGuard_interval) order right odd (by
      intro guard odd
      rw [target_of_right guard,decide_eq_true odd] at finish
      contradiction)
    change R A < R B at rise
    simp only [absent,Nat.zero_max]
    exact rise.trans_le (le_max_right _ _)

private def initialOnes (q k : ℕ) : Fin (2*q) → Bool := fun i => decide (i.val < k)

private theorem initialOnes_mono (q : ℕ) : Monotone (initialOnes q) := by
  intro a b order i
  exact Bool.le_iff_imp.mpr fun bit => decide_eq_true ((of_decide_eq_true bit).trans_le order)

private theorem weight_initialOnes {k : ℕ} (room : k ≤ 2*q) :
    hammingWeight (initialOnes q k) = k := by
  unfold hammingWeight
  rw [show Finset.univ.filter (fun i => initialOnes q k i = true) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb room) from ?_]
  · simp
  · apply Finset.ext
    intro i
    rw [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨_,small⟩
      exact ⟨⟨i.val,of_decide_eq_true small⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · rintro ⟨j,_,rfl⟩
      exact ⟨Finset.mem_univ _,decide_eq_true j.isLt⟩

def leftPath (q : ℕ) (z : Fin n → Bool) (j : Fin (2*q)) : Word n q :=
  pack z (fun i => !z i) (fun _ => false) false (initialOnes q (j.val+1)) (fun _ => false)

def rightPath (q : ℕ) (z : Fin n → Bool) (j : Fin (2*q)) : Word n q :=
  pack z (fun _ => true) (fun i => !z i) true (fun _ => true) (initialOnes q (j.val+1))

theorem leftPath_mono (z : Fin n → Bool) : Monotone (leftPath q z) :=
  fun _ _ order => pack_mono le_rfl le_rfl le_rfl le_rfl
    (initialOnes_mono q (Nat.succ_le_succ order)) le_rfl

theorem rightPath_mono (z : Fin n → Bool) : Monotone (rightPath q z) :=
  fun _ _ order => pack_mono le_rfl le_rfl le_rfl le_rfl le_rfl
    (initialOnes_mono q (Nat.succ_le_succ order))

theorem leftPath_le_pivot (z : Fin n → Bool) (j : Fin (2*q)) :
    leftPath q z j ≤ pivot q z :=
  pack_mono le_rfl (fun _ => Bool.le_true _) le_rfl le_rfl (fun _ => Bool.le_true _) le_rfl

theorem pivot_le_rightPath (z : Fin n → Bool) (j : Fin (2*q)) :
    pivot q z ≤ rightPath q z j :=
  pack_mono le_rfl le_rfl (fun _ => Bool.false_le _) (by decide) le_rfl (fun _ => Bool.false_le _)

theorem target_leftPath {z : Fin n → Bool} (yes : h z = true) (j : Fin (2*q)) :
    target h (leftPath q z j) = decide (j.val % 2 = 0) := by
  have guard : leftGuard h (leftPath q z j) := by simp [leftGuard,leftPath,yes]
  rw [target_of_left guard,leftPath,leftControl_pack,weight_initialOnes (Nat.succ_le_of_lt j.isLt)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem target_rightPath {z : Fin n → Bool} (no : h z = false) (j : Fin (2*q)) :
    target h (rightPath q z j) = decide (j.val % 2 = 0) := by
  have guard : rightGuard h (rightPath q z j) := by simp [rightGuard,rightPath,no]
  rw [target_of_right guard,rightPath,rightControl_pack,weight_initialOnes (Nat.succ_le_of_lt j.isLt)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Every branch realizes q descents, while no chain can use both branches. -/
theorem target_dropCount (mono : Monotone h) :
    dropCount (target (q := q) h) (fun _ => true) = q := by
  apply le_antisymm (target_dropCount_le mono _)
  apply (exists_dropCertificate_iff_le_dropCount _ _ _).mp
  let z : Fin n → Bool := fun _ => false
  cases value : h z with
  | false =>
    refine ⟨rightPath q z,rightPath_mono z,fun _ _ => Bool.le_true _,?_⟩
    intro i
    rw [target_rightPath value,target_rightPath value,dropBefore_val,dropAfter_val]
    exact ⟨decide_eq_true (by omega),decide_eq_false (by omega)⟩
  | true =>
    refine ⟨leftPath q z,leftPath_mono z,fun _ _ => Bool.le_true _,?_⟩
    intro i
    rw [target_leftPath value,target_leftPath value,dropBefore_val,dropAfter_val]
    exact ⟨decide_eq_true (by omega),decide_eq_false (by omega)⟩

/-- A threshold of the canonical rank already contains the monotone
source function as a restriction. -/
theorem target_dropCount_pivot (mono : Monotone h) (z : Fin n → Bool) :
    dropCount (target h) (pivot q z) = if h z then q else 0 := by
  cases bit : h z with
  | true =>
    simp only [ite_eq_left]
    apply le_antisymm (target_dropCount_le mono _)
    apply (exists_dropCertificate_iff_le_dropCount _ _ _).mp
    refine ⟨leftPath q z,leftPath_mono z,leftPath_le_pivot z,?_⟩
    intro i
    rw [target_leftPath bit,target_leftPath bit,dropBefore_val,dropAfter_val]
    exact ⟨decide_eq_true (by omega),decide_eq_false (by omega)⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    by_contra nonzero
    obtain ⟨W,witness⟩ := dropCount_certificate (target h) (pivot q z)
    let first : Fin (dropCount (target h) (pivot q z)) := ⟨0,Nat.pos_of_ne_zero nonzero⟩
    let A := W (dropBefore first)
    have low : A ≤ pivot q z := witness.2.1 _
    have yes : target h A = true := (witness.2.2 first).1
    rcases of_decide_eq_true yes with ⟨inside,_⟩ | ⟨inside,_⟩
    · have dataOrder : data A ≤ z := by
        have atData : data (pivot q z) = z := data_pack ..
        rw [← atData]
        exact fun i => low (dataCoord n q i)
      have rise := mono dataOrder
      rw [inside.2.2.2,bit] at rise
      exact (by decide : ¬ true ≤ false) rise
    · have rise : side A ≤ side (pivot q z) := low (sideCoord n q)
      rw [inside.1,show side (pivot q z) = false from side_pack ..] at rise
      exact (by decide : ¬ true ≤ false) rise

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
