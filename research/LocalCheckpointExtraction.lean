import CheckpointOracleSearch

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n : ℕ} {f : (Fin n → Bool) → Bool} {A B : Fin n → Bool}

private theorem parityStep_outputs_differ (edge : ParityStep f A B) : f A ≠ f B := by
  have first : f A = decide (hammingWeight A % 2 = 0) := edge.2.2.1
  have last : f B = decide (hammingWeight B % 2 = 0) := edge.2.2.2
  have next := edge.2.1
  rw [first, last]
  by_cases even : hammingWeight A % 2 = 0
  · have odd : hammingWeight B % 2 ≠ 0 := by omega
    simp [even, odd]
  · have alternate : hammingWeight B % 2 = 0 := by omega
    simp [even, alternate]

private theorem parityReach_endpoints_of_ne (path : ParityReach f A B) (different : A ≠ B) :
    OnParity f A ∧ OnParity f B := by
  induction path with
  | refl => exact (different rfl).elim
  | @tail Y Z _ edge ih =>
    refine ⟨?_, edge.2.2.2⟩
    by_cases same : A = Y
    · rw [same]
      exact edge.2.2.1
    · exact (ih same).1

/-- The rank cut propagates along a parity path independently of the
function's behavior away from that path. -/
theorem criticalCutOfRank_le_of_localParityReach (path : ParityReach f A B)
    (R : (Fin n → Bool) → ℕ) (mono : Monotone R)
    (drops : ∀ ⦃X Y⦄, X ≤ Y → f X = true → f Y = false → R X < R Y) :
    criticalCutOfRank f R A ≤ criticalCutOfRank f R B := by
  induction path with
  | refl => exact le_rfl
  | @tail Y Z _ edge ih =>
    refine ih.trans ?_
    apply Bool.le_iff_imp.mpr
    simp only [criticalCutOfRank, decide_eq_true_eq]
    intro inside
    have next := edge.2.1
    have follows := mono edge.1
    have differs := parityStep_outputs_differ edge
    cases low : f Y <;> cases high : f Z
    · simp [low, high] at differs
    · simp only [low, Bool.toNat_false, Bool.toNat_true] at inside ⊢
      omega
    · have increase := drops edge.1 low high
      simp only [low, Bool.toNat_false, Bool.toNat_true] at inside ⊢
      omega
    · simp [low, high] at differs

/-- A finite support of a unit-step path works for every other function
with the same values on its vertices. -/
theorem ParityReach.exists_localSupport (path : ParityReach f A B) (start : OnParity f A) :
    ∃ S : Finset (Fin n → Bool), A ∈ S ∧ B ∈ S ∧
      S.card ≤ hammingWeight B-hammingWeight A+1 ∧
      (∀ X ∈ S, A ≤ X ∧ X ≤ B ∧ OnParity f X) ∧
      ∀ F : (Fin n → Bool) → Bool, (∀ X ∈ S, F X = f X) → ParityReach F A B := by
  classical
  induction path with
  | refl =>
    refine ⟨{A}, by simp, by simp, by simp, ?_, fun _ _ => Relation.ReflTransGen.refl⟩
    intro X member
    obtain rfl := Finset.mem_singleton.mp member
    exact ⟨le_rfl, le_rfl, start⟩
  | @tail Y Z prior edge ih =>
    obtain ⟨S, first, last, size, interval, replay⟩ := ih
    refine ⟨insert Z S, Finset.mem_insert_of_mem first, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · have grows := Finset.card_insert_le Z S
      have ordered := hammingWeight_mono (ParityReach.le prior)
      have step := edge.2.1
      omega
    · intro X member
      rcases Finset.mem_insert.mp member with rfl | old
      · exact ⟨(ParityReach.le prior).trans edge.1, le_rfl, edge.2.2.2⟩
      · obtain ⟨lo, hi, parity⟩ := interval X old
        exact ⟨lo, hi.trans edge.1, parity⟩
    · intro F agree
      have earlier := replay F (fun X member => agree X (Finset.mem_insert_of_mem member))
      exact earlier.tail ⟨edge.1, edge.2.1,
        (agree Y (Finset.mem_insert_of_mem last)).trans edge.2.2.1,
        (agree Z (Finset.mem_insert_self _ _)).trans edge.2.2.2⟩

namespace CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {m p r s : ℕ} {V W : PairVerifier m} {z : Fin m → Bool}

private theorem checkpointBit_eq_cutAtPivot (C : Circuit) (positive : 0 < m)
    (agrees : OnParity (fun X => C.eval (input X)) (pivotWord p z)) :
    checkpointBit p C z =
      criticalCutOfRank (fun X => C.eval (input X)) (notTranscriptRank (6*m+p) C)
        (pivotWord p z) := by
  let empty : PairVerifier m := fun _ _ => false
  have actual : C.eval (input (pivotWord p z)) = decide (hammingWeight (pivotWord p z) % 2 = 0) :=
    agrees
  have wanted : pairParity p empty empty (pivotWord p z) =
      decide (hammingWeight (pivotWord p z) % 2 = 0) := pairParity_pivot p empty empty z positive
  have same := actual.trans wanted.symm
  unfold checkpointBit
  rw [← criticalCutOfRank_pivot_eq_threshold p empty empty (notTranscriptRank (6*m+p) C) z positive]
  simp only [criticalCutOfRank, same]

private theorem criticalCutOfRank_top_false {F : (Fin (6*m+p) → Bool) → Bool}
    {R : (Fin (6*m+p) → Bool) → ℕ} (shape : 6*m+p+1 = 2*2^r)
    (cap : ∀ X, R X < 2^r) : criticalCutOfRank F R (fun _ => true) = false := by
  apply Bool.eq_false_of_not_eq_true
  simp only [criticalCutOfRank, decide_eq_true_eq]
  have weight : hammingWeight (fun _ : Fin (6*m+p) => true) = 6*m+p := by simp [hammingWeight]
  rw [weight]
  have bound := cap (fun _ => true)
  intro accepted
  cases bit : F (fun _ => true) <;> simp [bit, Bool.toNat] at accepted <;> omega

theorem checkpointBit_true_of_localParityPrefix (C : Circuit) (positive : 0 < m)
    (fit : Admissible (6*m+p) s C)
    (path : ParityReach (fun X => C.eval (input X)) (fun _ => false) (pivotWord p z)) :
    checkpointBit p C z = true := by
  have different : (fun _ : Fin (6*m+p) => false) ≠ pivotWord p z := by
    intro eq
    have weights := congrArg hammingWeight eq
    rw [pivotWord_weight] at weights
    simp [hammingWeight] at weights
    omega
  obtain ⟨start, finish⟩ := parityReach_endpoints_of_ne path different
  obtain ⟨mono, drops⟩ := notTranscriptRank_order C fit
  have follow := criticalCutOfRank_le_of_localParityReach path _ mono drops
  rw [checkpointBit_eq_cutAtPivot C positive finish]
  apply (Bool.le_iff_imp.mp follow)
  have bottom : C.eval (input (fun _ : Fin (6*m+p) => false)) = true := by
    simpa [OnParity, hammingWeight] using start
  simp [criticalCutOfRank, hammingWeight, bottom, Bool.toNat]

theorem checkpointBit_false_of_localParitySuffix (C : Circuit) (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (fit : Admissible (6*m+p) s C) (nots : notCount C ≤ r)
    (path : ParityReach (fun X => C.eval (input X)) (pivotWord p z) (fun _ => true)) :
    checkpointBit p C z = false := by
  have different : pivotWord p z ≠ (fun _ : Fin (6*m+p) => true) := by
    intro eq
    have weights := congrArg hammingWeight eq
    rw [pivotWord_weight] at weights
    simp [hammingWeight] at weights
    omega
  have start := (parityReach_endpoints_of_ne path different).1
  obtain ⟨mono, drops⟩ := notTranscriptRank_order C fit
  have follow := criticalCutOfRank_le_of_localParityReach path _ mono drops
  rw [checkpointBit_eq_cutAtPivot C positive start]
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have top := (Bool.le_iff_imp.mp follow) yes
  have no := criticalCutOfRank_top_false (F := fun X => C.eval (input X)) shape
    (fun X => (notTranscriptRank_lt C X).trans_le (Nat.pow_le_pow_right (by decide) nots))
  simp [no] at top

/-- At an odd pivot the first suffix edge contributes no drop and its
pivot endpoint can be omitted from the agreement test. -/
theorem checkpointBit_false_of_localParityTail (C : Circuit)
    (shape : 6*m+p+1 = 2*2^r) (fit : Admissible (6*m+p) s C) (nots : notCount C ≤ r)
    (odd : (3*m)%2 = 1) {Y : Fin (6*m+p) → Bool} (above : pivotWord p z ≤ Y)
    (weight : hammingWeight Y = 3*m+1)
    (path : ParityReach (fun X => C.eval (input X)) Y (fun _ => true)) :
    checkpointBit p C z = false := by
  have different : Y ≠ (fun _ : Fin (6*m+p) => true) := by
    intro eq
    have weights := congrArg hammingWeight eq
    rw [weight] at weights
    simp [hammingWeight] at weights
    omega
  have start := (parityReach_endpoints_of_ne path different).1
  have value : C.eval (input Y) = true := by
    have even : (3*m+1)%2 = 0 := by omega
    simpa only [OnParity, weight, even, decide_true] using start
  obtain ⟨mono, drops⟩ := notTranscriptRank_order C fit
  have follow := criticalCutOfRank_le_of_localParityReach path _ mono drops
  have moves := mono above
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have rank : ((3*m+1)/2-1)+1 ≤ notTranscriptRank (6*m+p) C (pivotWord p z) := by
    simpa only [checkpointBit, rankThreshold, decide_eq_true_eq] using yes
  have begins : criticalCutOfRank (fun X => C.eval (input X)) (notTranscriptRank (6*m+p) C) Y = true := by
    rw [criticalCutOfRank, decide_eq_true_eq, weight, value, Bool.toNat_true]
    omega
  have top := (Bool.le_iff_imp.mp follow) begins
  have no := criticalCutOfRank_top_false (F := fun X => C.eval (input X)) shape
    (fun X => (notTranscriptRank_lt C X).trans_le (Nat.pow_le_pow_right (by decide) nots))
  simp [no] at top

private theorem checkpointPromise_of_prefix_vertex (free : ConflictFree V W z)
    {X : Fin (6*m+p) → Bool} (upper : X ≤ pivotWord p z) (parity : OnParity (pairParity p V W) X) :
    CheckpointPromise p V W X := by
  have width := hammingWeight_mono upper
  rw [pivotWord_weight] at width
  by_cases atLower : hammingWeight X = 2*m
  · right
    have oneHot := pairParity_oneHot p V W parity (by omega) (by omega)
    have same := (decodeData_eq_of_le upper oneHot (pivot_data_oneHot p z)).trans (decodeData_pivot p z)
    rwa [same]
  · exact Or.inl ⟨atLower, by omega⟩

private theorem checkpointPromise_of_suffix_vertex (free : ConflictFree V W z)
    {X : Fin (6*m+p) → Bool} (lower : pivotWord p z ≤ X) (parity : OnParity (pairParity p V W) X) :
    CheckpointPromise p V W X := by
  have width := hammingWeight_mono lower
  rw [pivotWord_weight] at width
  by_cases atUpper : hammingWeight X = 4*m
  · right
    have oneHot := pairParity_oneHot p V W parity (by omega) (by omega)
    have same := (decodeData_eq_of_le lower (pivot_data_oneHot p z) oneHot).symm.trans (decodeData_pivot p z)
    rwa [same]
  · exact Or.inl ⟨by omega, atUpper⟩

theorem exists_checkpoint_prefix_support (p : ℕ) (V W : PairVerifier m) (positive : 0 < m)
    (z : Fin m → Bool) (free : ConflictFree V W z) (hasLeft : ∃ u, V z u = true) :
    ∃ S : Finset (Fin (6*m+p) → Bool), S.card ≤ 3*m+1 ∧
      (∀ X ∈ S, CheckpointPromise p V W X) ∧
      ∀ (C : Circuit) {s : ℕ}, Admissible (6*m+p) s C →
        (∀ X ∈ S, C.eval (input X) = pairParity p V W X) → checkpointBit p C z = true := by
  have path := (pairParity_prefix_iff p V W z positive).mpr hasLeft
  obtain ⟨S, _, _, size, inside, replay⟩ := path.exists_localSupport (pairParity_bottom p V W positive)
  have bottomWeight : hammingWeight (fun _ : Fin (6*m+p) => false) = 0 := by simp [hammingWeight]
  refine ⟨S, by simpa only [pivotWord_weight, bottomWeight, Nat.sub_zero] using size, ?_, ?_⟩
  · intro X found
    exact checkpointPromise_of_prefix_vertex free (inside X found).2.1 (inside X found).2.2
  · intro C s fit agrees
    exact checkpointBit_true_of_localParityPrefix C positive fit (replay _ agrees)

theorem exists_checkpoint_suffix_support (p : ℕ) (V W : PairVerifier m) (positive : 0 < m)
    (shape : 6*m+p+1 = 2*2^r) (z : Fin m → Bool) (free : ConflictFree V W z)
    (hasRight : ∃ v, W z v = true) :
    ∃ S : Finset (Fin (6*m+p) → Bool), S.card ≤ 6*m+p-3*m+1 ∧
      (∀ X ∈ S, CheckpointPromise p V W X) ∧
      ∀ (C : Circuit) {s : ℕ}, Admissible (6*m+p) s C → notCount C ≤ r →
        (∀ X ∈ S, C.eval (input X) = pairParity p V W X) → checkpointBit p C z = false := by
  have path := (pairParity_suffix_iff p V W z positive).mpr hasRight
  obtain ⟨S, _, _, size, inside, replay⟩ := path.exists_localSupport (pairParity_pivot p V W z positive)
  have topWeight : hammingWeight (fun _ : Fin (6*m+p) => true) = 6*m+p := by simp [hammingWeight]
  refine ⟨S, by simpa only [pivotWord_weight, topWeight] using size, ?_, ?_⟩
  · intro X found
    exact checkpointPromise_of_suffix_vertex free (inside X found).1 (inside X found).2.2
  · intro C s fit nots agrees
    exact checkpointBit_false_of_localParitySuffix C positive shape fit nots (replay _ agrees)

theorem exists_checkpoint_suffix_support_odd_pivot (p : ℕ) (V W : PairVerifier m)
    (positive : 0 < m) (shape : 6*m+p+1 = 2*2^r) (z : Fin m → Bool)
    (odd : (3*m)%2 = 1) (free : ConflictFree V W z) (hasRight : ∃ v, W z v = true) :
    ∃ S : Finset (Fin (6*m+p) → Bool), S.card ≤ 6*m+p-3*m ∧
      (∀ X ∈ S, CheckpointPromise p V W X) ∧
      ∀ (C : Circuit) {s : ℕ}, Admissible (6*m+p) s C → notCount C ≤ r →
        (∀ X ∈ S, C.eval (input X) = pairParity p V W X) → checkpointBit p C z = false := by
  have path := (pairParity_suffix_iff p V W z positive).mpr hasRight
  have low : hammingWeight (pivotWord p z) ≤ 3*m+1 := by rw [pivotWord_weight]; omega
  have high : 3*m+1 ≤ hammingWeight (fun _ : Fin (6*m+p) => true) := by
    simp [hammingWeight]
    omega
  obtain ⟨Y, weight, parity, head, tail⟩ :=
    path.exists_at_weight (k := 3*m+1) low high (pairParity_pivot p V W z positive)
  obtain ⟨S, _, _, size, inside, replay⟩ := tail.exists_localSupport parity
  have topWeight : hammingWeight (fun _ : Fin (6*m+p) => true) = 6*m+p := by simp [hammingWeight]
  have size' : S.card ≤ 6*m+p-3*m := by rw [topWeight, weight] at size; omega
  refine ⟨S, size', ?_, ?_⟩
  · intro X found
    exact checkpointPromise_of_suffix_vertex free (head.le.trans (inside X found).1)
      (inside X found).2.2
  · intro C s fit nots agrees
    exact checkpointBit_false_of_localParityTail C shape fit nots odd head.le weight
      (replay _ agrees)

theorem exists_balanced_critical_padding (m₀ : ℕ) (positive : 0 < m₀) :
    ∃ m r : ℕ, m₀ ≤ m ∧ m ≤ 4*m₀ ∧ 3*m+1 = 2^r := by
  induction m₀ with
  | zero => omega
  | succ prev ih =>
    by_cases isZero : prev = 0
    · subst prev
      exact ⟨1, 2, by decide, by decide, by decide⟩
    · obtain ⟨m, r, near, bound, center⟩ := ih (Nat.pos_of_ne_zero isZero)
      by_cases byNow : prev+1 ≤ m
      · exact ⟨m, r, byNow, by omega, center⟩
      · refine ⟨4*m+1, r+2, by omega, by omega, ?_⟩
        rw [pow_add, ← center]
        norm_num
        omega

/-- When both sides are balanced, a forced bit is determined by at most
half of the possible weights' worth of promised inputs. -/
theorem exists_balanced_checkpoint_support (V W : PairVerifier m)
    (positive : 0 < m) (center : 3*m+1 = 2^r) (z : Fin m → Bool)
    (free : ConflictFree V W z) (desired : Bool)
    (hasBranch : ∃ u, (if desired then V else W) z u = true) :
    ∃ S : Finset (Fin (6*m+1) → Bool), S.card ≤ 2^r ∧
      (∀ X ∈ S, CheckpointPromise 1 V W X) ∧
      ∀ (C : Circuit) {s : ℕ}, Admissible (6*m+1) s C → notCount C ≤ r →
        (∀ X ∈ S, C.eval (input X) = pairParity 1 V W X) → checkpointBit 1 C z = desired := by
  have shape : 6*m+1+1 = 2*2^r := by omega
  cases desired
  · have even : (2^r)%2 = 0 := by
      cases r with
      | zero => simp at center; omega
      | succ r => rw [pow_succ]; omega
    have odd : (3*m)%2 = 1 := by omega
    obtain ⟨S, size, promised, force⟩ := exists_checkpoint_suffix_support_odd_pivot 1 V W
      positive shape z odd free (by simpa using hasBranch)
    exact ⟨S, by omega, promised, force⟩
  · obtain ⟨S, size, promised, force⟩ := exists_checkpoint_prefix_support 1 V W
      positive z free (by simpa using hasBranch)
    exact ⟨S, by omega, promised, fun C _ fit _ agree => force C fit agree⟩

end CriticalPair
end PEqualNP.ResolutionCover.SliceComparator
