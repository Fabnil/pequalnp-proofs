import MonotoneNotTranscript
import PEqualNP.MetaComplexity.Helpers.LowMergeWires

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_meta_9022_aux.DualB (getD_ofFn)
open NotTranscript

variable {n r s : ℕ}

theorem MonotoneComputes.monotone {f : (Fin n → Bool) → Bool}
    (compiled : MonotoneComputes s f) : Monotone f := by
  obtain ⟨C,_,basis,sound⟩ := compiled
  intro X Y ordered
  apply Bool.le_iff_imp.mpr
  intro yes
  have raw : PEqualNP.MetaComplexity.LowMergeProof.LeL (input X) (input Y) := by
    intro j bit
    change (List.ofFn X ++ [false,true]).getD j false = true at bit
    change (List.ofFn Y ++ [false,true]).getD j false = true
    by_cases inside : j < n
    · rw [List.getD_append _ _ _ _ (by simpa using inside), getD_ofFn X ⟨j,inside⟩] at bit
      rw [List.getD_append _ _ _ _ (by simpa using inside), getD_ofFn Y ⟨j,inside⟩]
      exact Bool.le_iff_imp.mp (ordered ⟨j,inside⟩) bit
    · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt inside), List.length_ofFn]
      rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt inside), List.length_ofFn] at bit
      exact bit
  exact (sound Y).mp (PEqualNP.MetaComplexity.LowMergeProof.wires_mono C
    (fun gate mem => by simpa using (basis gate mem).1) _ _ (by simp [input])
    raw C.output ((sound X).mpr yes))

/-- Numeric rank of the actual NOT inputs, starting with the first NOT. -/
def notTranscriptRank (n : ℕ) (C : Circuit) (X : Fin n → Bool) : ℕ :=
  transcriptRank (actualTranscript C.gates (input X))

theorem notTranscriptRank_lt (C : Circuit) (X : Fin n → Bool) :
    notTranscriptRank n C X < 2^notCount C := by
  simpa only [notTranscriptRank,actualTranscript_length,gateCount_eq_notCount] using
    transcriptRank_lt (actualTranscript C.gates (input X))

private theorem rank_tests (C : Circuit) (fit : Admissible n s C) (i : ℕ) :
    MonotoneComputes (s+notCount C) (rankThreshold (notTranscriptRank n C) i) ∧
    MonotoneComputes (s+notCount C) (rankGuard (notTranscriptRank n C) (fun X => C.eval (input X)) i) := by
  let k := notCount C
  by_cases room : i < 2^k
  · let p := transcriptCode k i
    have len : p.length = gateCount C.gates := by
      simp [p,k,gateCount_eq_notCount]
    have equal := transcriptRank_code k i room
    have fold (b : Bool) (X : Fin n → Bool) :
        compareTranscript (actualTranscript C.gates (input X)) p b =
        (decide (i < notTranscriptRank n C X) || (decide (i = notTranscriptRank n C X) && b)) := by
      rw [compareTranscript_eq_of_length (len.trans (actualTranscript_length _ _).symm)]
      change ((decide (transcriptRank p < notTranscriptRank n C X)) ||
        (decide (transcriptRank p = notTranscriptRank n C X) && b)) = _
      rw [equal]
    constructor
    · apply MonotoneComputes.congr (monotone_compare_not_transcript C fit p len false)
      intro X
      rw [fold]
      simp [rankThreshold]
    · apply MonotoneComputes.congr (monotone_compare_not_transcript C fit p len true)
      intro X
      rw [fold]
      apply Bool.eq_iff_iff.mpr
      cases bit : C.eval (input X) <;> simp [rankThreshold,rankGuard,bit]
      omega
  · have below (X : Fin n → Bool) : notTranscriptRank n C X < i :=
      (notTranscriptRank_lt C X).trans_le (Nat.le_of_not_gt room)
    have constant := (monotone_const (n := n) false).mono (Nat.zero_le (s+notCount C))
    constructor
    · exact constant.congr (fun X => by simp [rankThreshold,not_lt_of_ge (below X).le])
    · exact constant.congr (fun X => by simp [rankThreshold,rankGuard,
        not_lt_of_ge (below X).le,not_le_of_gt (below X)])

/-- The rank of the actual NOT probes is monotone and increases at every
1-to-0 change. The statement uses the given gate list as its evaluator. -/
theorem notTranscriptRank_order (C : Circuit) (fit : Admissible n s C) :
    Monotone (notTranscriptRank n C) ∧
      ∀ ⦃X Y : Fin n → Bool⦄, X ≤ Y → C.eval (input X) = true → C.eval (input Y) = false →
        notTranscriptRank n C X < notTranscriptRank n C Y := by
  let R := notTranscriptRank n C
  have grows : Monotone R := by
    intro X Y ordered
    by_contra! decrease
    have yes : rankThreshold R (R Y) X = true := by
      simp [rankThreshold,decrease]
    have no := Bool.le_iff_imp.mp ((rank_tests C fit (R Y)).1.monotone ordered) yes
    simp [rankThreshold,R] at no
  refine ⟨grows, ?_⟩
  intro X Y ordered one zero
  by_contra! reverse
  have same : R X = R Y := (grows ordered).antisymm reverse
  have yes : rankGuard R (fun X => C.eval (input X)) (R Y) X = true := by
    simp [rankGuard,rankThreshold,same,one]
  have no := Bool.le_iff_imp.mp ((rank_tests C fit (R Y)).2.monotone ordered) yes
  simp [rankGuard,rankThreshold,R,zero] at no

/-- A single rank extracted from the circuit gives small monotone
thresholds and guards. -/
theorem monotone_rank_guards_of_negationComputes {f : (Fin n → Bool) → Bool}
    (compiled : NegationComputes s r f) :
    ∃ R : (Fin n → Bool) → ℕ,
      Monotone R ∧ (∀ ⦃X Y⦄, X ≤ Y → f X = true → f Y = false → R X < R Y) ∧
      (∀ X, R X < 2^r) ∧
      (∀ i : ℕ, MonotoneComputes (s+r) (rankThreshold R i)) ∧
      ∀ i : ℕ, MonotoneComputes (s+r) (rankGuard R f i) := by
  obtain ⟨C,fit,nots,correct⟩ := compiled
  let R := notTranscriptRank n C
  have budget := Nat.add_le_add_left nots s
  have thresholds (i : ℕ) : MonotoneComputes (s+r) (rankThreshold R i) :=
    (rank_tests C fit i).1.mono budget
  have guards (i : ℕ) : MonotoneComputes (s+r) (rankGuard R f i) := by
    apply MonotoneComputes.congr ((rank_tests C fit i).2.mono budget)
    intro X
    simp only [rankGuard,correct,R]
  obtain ⟨grows, drops⟩ := notTranscriptRank_order C fit
  refine ⟨R,grows,?_,fun X => (notTranscriptRank_lt C X).trans_le
    (Nat.pow_le_pow_right (by decide) nots),thresholds,guards⟩
  intro X Y ordered one zero
  exact drops ordered ((correct X).trans one) ((correct Y).trans zero)

def rankGuardNormalFormBudget (r a : ℕ) : ℕ :=
  (2^r-1)*a+2^r*a+4*(2^r-1)+2*2^r

/-- Reassembling the threshold and guard circuits shares all NOT gates. -/
theorem negationComputes_of_monotone_rank_guards {a : ℕ} {R : (Fin n → Bool) → ℕ}
    {f : (Fin n → Bool) → Bool} (range : ∀ X, R X < 2^r)
    (thresholds : ∀ i : ℕ, MonotoneComputes a (rankThreshold R i))
    (guards : ∀ i : ℕ, MonotoneComputes a (rankGuard R f i)) :
    NegationComputes (rankGuardNormalFormBudget r a) r f :=
  negation_compiles_rank_guards R f (by positivity) range le_rfl
    (fun i => thresholds i.val) (fun i => guards i.val)

end PEqualNP.ResolutionCover.SliceComparator
