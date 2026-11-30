import CriticalRankCut
import NearFischerCanonicalBarrier

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n : ℕ}
variable {f c : (Fin n → Bool) → Bool} {X Y : Fin n → Bool}

/-- One increasing cube edge whose two endpoints agree with parity. -/
def ParityStep (f : (Fin n → Bool) → Bool) (X Y : Fin n → Bool) : Prop :=
  X ≤ Y ∧ hammingWeight Y = hammingWeight X+1 ∧ OnParity f X ∧ OnParity f Y

abbrev ParityReach (f : (Fin n → Bool) → Bool) := Relation.ReflTransGen (ParityStep f)

theorem CriticalCut.le_of_parityReach (cut : CriticalCut f c) (path : ParityReach f X Y) :
    c X ≤ c Y := by
  induction path with
  | refl => exact le_rfl
  | tail _ edge earlier => exact earlier.trans (cut.step edge.1 edge.2.1 edge.2.2.1 edge.2.2.2)

theorem CriticalCut.true_of_parity_prefix (cut : CriticalCut f c) (path : ParityReach f (fun _ => false) X) :
    c X = true :=
  (Bool.le_iff_imp.mp (cut.le_of_parityReach path)) cut.bottom

theorem CriticalCut.false_of_parity_suffix (cut : CriticalCut f c) (path : ParityReach f X (fun _ => true)) :
    c X = false := by
  apply Bool.eq_false_of_not_eq_true
  intro accepted
  have top := (Bool.le_iff_imp.mp (cut.le_of_parityReach path)) accepted
  simp [cut.top] at top

/-- The smallest candidate cut consists of all vertices reached from the bottom. -/
noncomputable def parityReachIndicator (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Bool := by
  classical
  exact decide (ParityReach f (fun _ => false) X)

@[simp] theorem parityReachIndicator_true_iff (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    parityReachIndicator f X = true ↔ ParityReach f (fun _ => false) X := by
  classical
  unfold parityReachIndicator
  rw [decide_eq_true_eq]

theorem parityReachIndicator_criticalCut (f : (Fin n → Bool) → Bool)
    (noPath : ¬ ParityReach f (fun _ => false) (fun _ => true)) :
    CriticalCut f (parityReachIndicator f) := by
  constructor
  · exact (parityReachIndicator_true_iff f _).mpr Relation.ReflTransGen.refl
  · exact Bool.eq_false_of_not_eq_true (fun yes => noPath ((parityReachIndicator_true_iff f _).mp yes))
  · intro A B order next first last
    apply Bool.le_iff_imp.mpr
    intro pre
    have start := (parityReachIndicator_true_iff f A).mp pre
    exact (parityReachIndicator_true_iff f B).mpr (start.tail ⟨order,next,first,last⟩)

/-- A critical cut exists precisely when the parity subgraph has no
increasing path from the bottom to the top of the cube. -/
theorem exists_criticalCut_iff_no_parity_path (f : (Fin n → Bool) → Bool) :
    (∃ c, CriticalCut f c) ↔ ¬ ParityReach f (fun _ => false) (fun _ => true) := by
  constructor
  · rintro ⟨c, cut⟩ path
    have top := cut.true_of_parity_prefix path
    simp [cut.top] at top
  · intro noPath
    exact ⟨parityReachIndicator f, parityReachIndicator_criticalCut f noPath⟩

private theorem weight_bottom : hammingWeight (fun _ : Fin n => false) = 0 := by
  simp [hammingWeight]

private theorem eq_bottom_of_weight_zero (X : Fin n → Bool) (zero : hammingWeight X = 0) :
    X = fun _ => false := by
  have empty := Finset.card_eq_zero.mp zero
  funext i
  apply Bool.eq_false_of_not_eq_true
  intro on
  have present : i ∈ (Finset.univ.filter fun j => X j = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,on⟩
  simp only [empty, Finset.notMem_empty] at present

theorem parityReach_of_fullParityChain (chain : HasFullParityChain f X) :
    ParityReach f (fun _ => false) X := by
  obtain ⟨C, ⟨ordered, finish, weights⟩, parity⟩ := chain
  have start := eq_bottom_of_weight_zero (C 0) (weights 0 (Nat.zero_le _))
  have prefixes (k : ℕ) (within : k ≤ hammingWeight X) : ParityReach f (fun _ => false) (C k) := by
    induction k with
    | zero => rw [start]
    | succ k ih =>
      have smaller : k ≤ hammingWeight X := by omega
      apply (ih smaller).tail
      refine ⟨ordered (Nat.le_succ _), ?_, ?_, ?_⟩
      · rw [weights (k+1) within, weights k smaller]
      · unfold OnParity
        rw [weights k smaller, parity k smaller]
      · unfold OnParity
        rw [weights (k+1) within, parity (k+1) within]
  rw [← finish]
  exact prefixes _ le_rfl

private theorem fullParityChain_extend {A B : Fin n → Bool}
    (chain : HasFullParityChain f A) (edge : ParityStep f A B) : HasFullParityChain f B := by
  obtain ⟨C, ⟨ordered, finish, weights⟩, parity⟩ := chain
  let D (k : ℕ) := if k ≤ hammingWeight A then C k else B
  have dMono : Monotone D := by
    intro i j order
    by_cases after : j ≤ hammingWeight A
    · have before := order.trans after
      simpa only [D, ite_eq_left before, ite_eq_left after] using ordered order
    · by_cases before : i ≤ hammingWeight A
      · have endpoint : C (hammingWeight A) ≤ B := by rw [finish]; exact edge.1
        have reaches : C i ≤ B := (ordered before).trans endpoint
        simpa only [D, ite_eq_left before, ite_eq_right after] using reaches
      · simp [D, before, after]
  have atB : ¬ hammingWeight B ≤ hammingWeight A := by have := edge.2.1; omega
  refine ⟨D, ⟨dMono, by simp [D, atB], ?_⟩, ?_⟩
  · intro k within
    by_cases earlier : k ≤ hammingWeight A
    · simpa only [D, ite_eq_left earlier] using weights k earlier
    · have last : k = hammingWeight B := by have := edge.2.1; omega
      simpa only [D, ite_eq_right earlier] using last.symm
  · intro k within
    by_cases earlier : k ≤ hammingWeight A
    · simpa only [D, ite_eq_left earlier] using parity k earlier
    · have last : k = hammingWeight B := by have := edge.2.1; omega
      have selected : D k = B := ite_eq_right earlier
      rw [selected, last]
      exact edge.2.2.2

theorem fullParityChain_of_parityReach (bottom : f (fun _ => false) = true)
    (path : ParityReach f (fun _ => false) X) : HasFullParityChain f X := by
  induction path with
  | refl =>
    refine ⟨fun _ _ => false, ⟨fun _ _ _ => le_rfl, rfl, ?_⟩, ?_⟩
    · intro k within
      simp only [weight_bottom] at within ⊢
      omega
    · intro k within
      have zero : k = 0 := Nat.eq_zero_of_le_zero (by simpa only [weight_bottom] using within)
      simp [bottom, zero]
  | tail _ edge earlier => exact fullParityChain_extend earlier edge

theorem parityReach_iff_fullParityChain (bottom : f (fun _ => false) = true) :
    ParityReach f (fun _ => false) X ↔ HasFullParityChain f X :=
  ⟨fullParityChain_of_parityReach bottom, parityReach_of_fullParityChain⟩

end PEqualNP.ResolutionCover.SliceComparator
