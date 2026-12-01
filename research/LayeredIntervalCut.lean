import LayeredCutGraph
import Mathlib.Order.Fin.Basic

namespace PEqualNP.ResolutionCover.SliceComparator.LayeredCutGraph

variable {m L : ℕ} (G : LayeredCutGraph m L)

/-- Only the edges between the two named layers of a full tape are checked. -/
def IntervalEdges (a b : Fin (L + 1)) (tape : Fin (L + 1) → LayeredWord m) : Prop :=
  ∀ j : Fin L, a.val ≤ j.val → j.val < b.val →
    G.edge j (tape j.castSucc) (tape j.succ) = true

structure IntervalPath (a b : Fin (L + 1)) (A B : LayeredWord m → Bool)
    (tape : Fin (L + 1) → LayeredWord m) : Prop where
  starts : A (tape a) = true
  finishes : B (tape b) = true
  edges : G.IntervalEdges a b tape

def HasIntervalPath (a b : Fin (L + 1)) (A B : LayeredWord m → Bool) : Prop :=
  ∃ tape, G.IntervalPath a b A B tape

def IntervalReaches (a mid : Fin (L + 1)) (A : LayeredWord m → Bool)
    (x : LayeredWord m) : Prop :=
  ∃ tape, A (tape a) = true ∧ tape mid = x ∧ G.IntervalEdges a mid tape

def IntervalReachesFinish (mid b : Fin (L + 1)) (B : LayeredWord m → Bool)
    (x : LayeredWord m) : Prop :=
  ∃ tape, tape mid = x ∧ B (tape b) = true ∧ G.IntervalEdges mid b tape

variable {a mid b : Fin (L + 1)} {A B : LayeredWord m → Bool}

theorem hasIntervalPath_iff_at_layer (left : a ≤ mid) (right : mid ≤ b) :
    G.HasIntervalPath a b A B ↔
      ∃ x, G.IntervalReaches a mid A x ∧ G.IntervalReachesFinish mid b B x := by
  constructor
  · rintro ⟨tape, path⟩
    exact ⟨tape mid,
      ⟨tape, path.starts, rfl, fun j lo hi => path.edges j lo (Nat.lt_of_lt_of_le hi right)⟩,
      ⟨tape, rfl, path.finishes, fun j lo hi => path.edges j (Nat.le_trans left lo) hi⟩⟩
  · rintro ⟨x, ⟨p, starts, pMid, first⟩, ⟨q, qMid, finishes, last⟩⟩
    let tape (j : Fin (L + 1)) := if j.val ≤ mid.val then p j else q j
    have before (j : Fin (L + 1)) (inside : j.val ≤ mid.val) : tape j = p j :=
      ite_eq_left inside
    have after (j : Fin (L + 1)) (inside : mid.val ≤ j.val) : tape j = q j := by
      by_cases prior : j.val ≤ mid.val
      · have same : j = mid := Fin.ext (Nat.le_antisymm prior inside)
        subst j
        exact (before _ (Nat.le_refl _)).trans (pMid.trans qMid.symm)
      · exact ite_eq_right prior
    refine ⟨tape, ⟨?_, ?_, ?_⟩⟩
    · rw [before a left]
      exact starts
    · rw [after b right]
      exact finishes
    · intro j lo hi
      by_cases earlier : j.val < mid.val
      · rw [before j.castSucc (Nat.le_of_lt earlier), before j.succ earlier]
        exact first j lo earlier
      · have later : mid.val ≤ j.val := Nat.le_of_not_gt earlier
        rw [after j.castSucc later, after j.succ (Nat.le_trans later (Nat.le_succ _))]
        exact last j later hi

theorem intervalPaths_disjoint (left : a ≤ mid) (right : mid ≤ b)
    (safe : ¬ G.HasIntervalPath a b A B) (x : LayeredWord m) :
    ¬ (G.IntervalReaches a mid A x ∧ G.IntervalReachesFinish mid b B x) :=
  fun both => safe ((G.hasIntervalPath_iff_at_layer left right).mpr ⟨x, both⟩)

theorem intervalCut_split_safe {S : LayeredWord m → Bool}
    (accepts : ∀ x, G.IntervalReaches a mid A x → S x = true)
    (rejects : ∀ x, G.IntervalReachesFinish mid b B x → S x = false) :
    (¬ G.HasIntervalPath a mid A (fun x => !(S x))) ∧
      (¬ G.HasIntervalPath mid b S B) := by
  constructor
  · rintro ⟨tape, path⟩
    have yes := accepts (tape mid) ⟨tape, path.starts, rfl, path.edges⟩
    simpa [yes] using path.finishes
  · rintro ⟨tape, path⟩
    have no := rejects (tape mid) ⟨tape, rfl, path.finishes, path.edges⟩
    simpa [no] using path.starts

/-- A local cut propagates on the indicated interval and separates its endpoints. -/
structure IntervalCut (a b : Fin (L + 1)) (A B : LayeredWord m → Bool)
    (c : Fin (L + 1) → LayeredWord m → Bool) : Prop where
  accepts : ∀ x, A x = true → c a x = true
  rejects : ∀ x, B x = true → c b x = false
  step : ∀ j : Fin L, a.val ≤ j.val → j.val < b.val →
    ∀ ⦃x y⦄, G.edge j x y = true → c j.castSucc x ≤ c j.succ y

def intervalCutGlue (mid : Fin (L + 1)) (S : LayeredWord m → Bool)
    (cL cR : Fin (L + 1) → LayeredWord m → Bool) (i : Fin (L + 1)) : LayeredWord m → Bool :=
  if i = mid then S else if i < mid then cL i else cR i

@[simp] theorem intervalCutGlue_mid (S : LayeredWord m → Bool)
    (cL cR : Fin (L + 1) → LayeredWord m → Bool) :
    intervalCutGlue mid S cL cR mid = S := by
  simp [intervalCutGlue]

theorem intervalCutGlue_before {i : Fin (L + 1)} (before : i < mid)
    (S : LayeredWord m → Bool) (cL cR : Fin (L + 1) → LayeredWord m → Bool) :
    intervalCutGlue mid S cL cR i = cL i := by
  simp [intervalCutGlue, ne_of_lt before, before]

theorem intervalCutGlue_after {i : Fin (L + 1)} (after : mid < i)
    (S : LayeredWord m → Bool) (cL cR : Fin (L + 1) → LayeredWord m → Bool) :
    intervalCutGlue mid S cL cR i = cR i := by
  simp [intervalCutGlue, (ne_of_lt after).symm, not_lt_of_gt after]

theorem intervalCutGlue_valid (left : a ≤ mid) (right : mid ≤ b)
    {S : LayeredWord m → Bool} {cL cR : Fin (L + 1) → LayeredWord m → Bool}
    (cutL : G.IntervalCut a mid A (fun x => !(S x)) cL)
    (cutR : G.IntervalCut mid b S B cR) :
    G.IntervalCut a b A B (intervalCutGlue mid S cL cR) := by
  have leftCap (x) : cL mid x ≤ S x := by
    apply Bool.le_iff_imp.mpr
    intro inside
    cases value : S x
    · have rejected := cutL.rejects x (by simp [value])
      simp [rejected] at inside
    · rfl
  have rightCap (x) : S x ≤ cR mid x := Bool.le_iff_imp.mpr (cutR.accepts x)
  have below (i : Fin (L + 1)) (within : i ≤ mid) (x : LayeredWord m) :
      cL i x ≤ intervalCutGlue mid S cL cR i x := by
    rcases lt_or_eq_of_le within with earlier | rfl
    · rw [intervalCutGlue_before earlier]
    · simpa only [intervalCutGlue_mid] using leftCap x
  have above (i : Fin (L + 1)) (within : mid ≤ i) (x : LayeredWord m) :
      intervalCutGlue mid S cL cR i x ≤ cR i x := by
    rcases lt_or_eq_of_le within with later | rfl
    · rw [intervalCutGlue_after later]
    · simpa only [intervalCutGlue_mid] using rightCap x
  refine ⟨?_, ?_, ?_⟩
  · intro x starts
    exact Bool.le_iff_imp.mp (below a left x) (cutL.accepts x starts)
  · intro x finishes
    have le := above b right x
    rw [cutR.rejects x finishes] at le
    exact le_antisymm le (Bool.false_le _)
  · intro j lo hi x y edge
    by_cases earlier : j.val < mid.val
    · rw [intervalCutGlue_before (show j.castSucc < mid from earlier)]
      exact le_trans (cutL.step j lo earlier edge) (below j.succ earlier y)
    · have later : mid.val ≤ j.val := Nat.le_of_not_gt earlier
      rw [intervalCutGlue_after (show mid < j.succ from Nat.lt_succ_of_le later)]
      exact le_trans (above j.castSucc later x) (cutR.step j later hi edge)

def intervalShortCut (a : Fin (L + 1)) (A B : LayeredWord m → Bool)
    (j : Fin (L + 1)) (x : LayeredWord m) : Bool :=
  if j = a then A x else !(B x)

/-- A safe interval of length at most one uses only the two endpoint predicates. -/
theorem intervalShortCut_valid (order : a ≤ b) (one : b.val ≤ a.val + 1)
    (safe : ¬ G.HasIntervalPath a b A B) :
    G.IntervalCut a b A B (intervalShortCut a A B) := by
  have ordered : a.val ≤ b.val := order
  by_cases same : b = a
  · subst b
    refine ⟨fun x yes => by simpa [intervalShortCut] using yes, ?_, ?_⟩
    · intro x finishes
      have off : A x = false := by
        cases value : A x
        · rfl
        · exact (safe ⟨fun _ => x, ⟨value, finishes,
            fun j lo hi => (Nat.not_lt_of_ge lo hi).elim⟩⟩).elim
      simp [intervalShortCut, off]
    · intro j lo hi
      exact (Nat.not_lt_of_ge lo hi).elim
  · have diff : b.val ≠ a.val := fun eq => same (Fin.ext eq)
    have next : b.val = a.val + 1 := by omega
    refine ⟨fun x yes => by simpa [intervalShortCut] using yes,
      fun x yes => by simp [intervalShortCut, same, yes], ?_⟩
    intro j lo hi x y edge
    have fromA : j.castSucc = a := Fin.ext (by change j.val = a.val; omega)
    have intoB : j.succ = b := Fin.ext (by change j.val + 1 = b.val; omega)
    apply Bool.le_iff_imp.mpr
    rw [fromA, intoB]
    simp only [intervalShortCut, ite_eq_right same]
    intro starts
    cases finishes : B y
    · rfl
    · exfalso
      let tape (k : Fin (L + 1)) := if k = a then x else y
      refine safe ⟨tape, ⟨?_, ?_, ?_⟩⟩
      · simpa [tape] using starts
      · simpa [tape, same] using finishes
      · intro k lo' hi'
        have eq : k = j := Fin.ext (by omega)
        subst k
        simpa [tape, fromA, intoB, same] using edge

theorem hasIntervalPath_full_iff :
    G.HasIntervalPath 0 (Fin.last L) G.start G.finish ↔ G.HasFullPath := by
  constructor
  · rintro ⟨tape, path⟩
    exact ⟨tape, ⟨path.starts, path.finishes, fun j => path.edges j (Nat.zero_le _) j.isLt⟩⟩
  · rintro ⟨tape, path⟩
    exact ⟨tape, ⟨path.starts, path.finishes, fun j _ _ => path.edges j⟩⟩

theorem intervalCut_full_iff {c : Fin (L + 1) → LayeredWord m → Bool} :
    G.IntervalCut 0 (Fin.last L) G.start G.finish c ↔ LayeredGraphCut G c := by
  constructor
  · intro cut
    exact ⟨cut.accepts, cut.rejects, fun j => cut.step j (Nat.zero_le _) j.isLt⟩
  · intro cut
    exact ⟨cut.accepts, cut.rejects, fun j _ _ => cut.step j⟩

end PEqualNP.ResolutionCover.SliceComparator.LayeredCutGraph
