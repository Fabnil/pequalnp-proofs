import LayeredCutGraph
import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator

variable {m L r t : ℕ}

/-- An implication path whose arcs are certified by the endpoint checks
or by a single transition. Occurrences are separate positions, even
when they read the same literal. -/
structure LayeredImplicationPath (G : LayeredCutGraph m L) (r : ℕ) where
  layer : Fin (r+1) → Fin (L+1)
  value : Fin (r+1) → LayeredWord m → Bool
  event : Fin r → Fin (L+2)
  leftWithin : ∀ e, (layer e.castSucc).val ≤ (event e).val ∧
    (event e).val ≤ (layer e.castSucc).val+1
  rightWithin : ∀ e, (layer e.succ).val ≤ (event e).val ∧
    (event e).val ≤ (layer e.succ).val+1
  start : ∀ e x, (event e).val = 0 → G.start x = true →
    value e.castSucc x ≤ value e.succ x
  step : ∀ e (i : Fin L) x y, (event e).val = i.val+1 → G.edge i x y = true →
    (if layer e.castSucc = i.castSucc then value e.castSucc x else value e.castSucc y) ≤
      (if layer e.succ = i.castSucc then value e.succ x else value e.succ y)
  finish : ∀ e x, (event e).val = L+1 → G.finish x = true →
    value e.castSucc x ≤ value e.succ x

namespace LayeredImplicationPath

variable {G : LayeredCutGraph m L} (P : LayeredImplicationPath G r)

structure Prefix (i : Fin (L+1)) (x : LayeredWord m) (v : Fin (r+1) → Bool) : Prop where
  atLayer : ∀ j, P.layer j = i → v j = P.value j x
  checked : ∀ e, (P.event e).val ≤ i.val → v e.castSucc ≤ v e.succ

theorem initial_prefix {x : LayeredWord m} (accepted : G.start x = true) :
    P.Prefix 0 x (fun j => P.value j x) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro e before
  exact P.start e x (by change (P.event e).val ≤ 0 at before; omega) accepted

/-- Set the occurrences that enter the current layer to their values
on the new state. Past occurrences keep their selected values. -/
def advance (i : Fin L) (y : LayeredWord m) (v : Fin (r+1) → Bool)
    (j : Fin (r+1)) : Bool :=
  if P.layer j = i.succ then P.value j y else v j

theorem advance_preserves {i : Fin L} {y : LayeredWord m} {v : Fin (r+1) → Bool}
    {j : Fin (r+1)} (earlier : (P.layer j).val ≤ i.val) :
    P.advance i y v j = v j := by
  have other : P.layer j ≠ i.succ := by
    intro equal
    rw [equal] at earlier
    exact Nat.not_succ_le_self _ earlier
  simp [advance,other]

theorem advance_value {i : Fin L} {y : LayeredWord m} {v : Fin (r+1) → Bool}
    {j : Fin (r+1)} (next : P.layer j = i.succ) :
    P.advance i y v j = P.value j y := by simp [advance,next]

theorem prefix_step {i : Fin L} {x y : LayeredWord m} {v : Fin (r+1) → Bool}
    (valid : P.Prefix i.castSucc x v) (edge : G.edge i x y = true) :
    P.Prefix i.succ y (P.advance i y v) := by
  refine ⟨fun j atNew => P.advance_value atNew,?_⟩
  intro e atMost
  by_cases past : (P.event e).val ≤ i.val
  · rw [P.advance_preserves ((P.leftWithin e).1.trans past),
      P.advance_preserves ((P.rightWithin e).1.trans past)]
    exact valid.checked e past
  · have eventNow : (P.event e).val = i.val+1 := by
      change (P.event e).val ≤ i.val+1 at atMost
      omega
    have evaluate (j : Fin (r+1))
        (hi : (P.layer j).val ≤ (P.event e).val) (lo : (P.event e).val ≤ (P.layer j).val+1) :
        P.advance i y v j =
          if P.layer j = i.castSucc then P.value j x else P.value j y := by
      by_cases old : P.layer j = i.castSucc
      · rw [ite_eq_left old, P.advance_preserves (by simp [old])]
        exact valid.atLayer j old
      · have new : P.layer j = i.succ := by
          apply Fin.ext
          change (P.layer j).val = i.val+1
          have unequal : (P.layer j).val ≠ i.val := fun eq => old (Fin.ext eq)
          omega
        exact (P.advance_value new).trans (ite_eq_right old).symm
    rw [evaluate _ (P.leftWithin e).1 (P.leftWithin e).2,
      evaluate _ (P.rightWithin e).1 (P.rightWithin e).2]
    exact P.step e i x y eventNow edge

theorem prefix_finish {x : LayeredWord m} {v : Fin (r+1) → Bool}
    (valid : P.Prefix (Fin.last L) x v) (finishes : G.finish x = true) :
    v 0 ≤ v (Fin.last r) := by
  have everywhere (e : Fin r) : v e.castSucc ≤ v e.succ := by
    by_cases before : (P.event e).val ≤ L
    · exact valid.checked e before
    · have now : (P.event e).val = L+1 := by have := (P.event e).isLt; omega
      have atLast (j : Fin (r+1)) (within : (P.event e).val ≤ (P.layer j).val+1) :
          P.layer j = Fin.last L := by
        apply Fin.ext
        change (P.layer j).val = L
        have := (P.layer j).isLt
        omega
      rw [valid.atLayer _ (atLast _ (P.leftWithin e).2),
        valid.atLayer _ (atLast _ (P.rightWithin e).2)]
      exact P.finish e x now finishes
  exact Fin.induction (motive:=fun j => v 0 ≤ v j) le_rfl
    (fun e prior => prior.trans (everywhere e)) (Fin.last r)

end LayeredImplicationPath

/-- A refutation consists of an implication path and the reverse path
between the two polarities of a distinguished literal. -/
structure LayeredImplicationRefutation (G : LayeredCutGraph m L) (r t : ℕ) where
  first : LayeredImplicationPath G r
  second : LayeredImplicationPath G t
  anchor : Fin (L+1)
  firstStart : first.layer 0 = anchor
  firstEnd : first.layer (Fin.last r) = anchor
  secondStart : second.layer 0 = anchor
  secondEnd : second.layer (Fin.last t) = anchor
  firstFlip : ∀ x, first.value (Fin.last r) x = !first.value 0 x
  secondFlip : ∀ x, second.value 0 x = !first.value 0 x
  secondBack : ∀ x, second.value (Fin.last t) x = first.value 0 x

namespace LayeredImplicationRefutation

variable {G : LayeredCutGraph m L} (R : LayeredImplicationRefutation G r t)

/-- Only the two distinguished occurrences are tied across paths.
Other past occurrences can be assigned independently. -/
def HasPrefix (i : Fin (L+1)) (x : LayeredWord m) : Prop :=
  ∃ p q, R.first.Prefix i x p ∧ R.second.Prefix i x q ∧
    (R.anchor ≤ i → ∃ b : Bool, p 0 = b ∧ p (Fin.last r) = !b ∧
      q 0 = !b ∧ q (Fin.last t) = b)

noncomputable def cut (i : Fin (L+1)) (x : LayeredWord m) : Bool := by
  classical
  exact decide (R.HasPrefix i x)

theorem cut_valid : LayeredGraphCut G R.cut := by
  classical
  constructor
  · intro x starts
    apply decide_eq_true
    refine ⟨_,_,R.first.initial_prefix starts,R.second.initial_prefix starts,?_⟩
    intro _
    exact ⟨R.first.value 0 x,rfl,R.firstFlip x,R.secondFlip x,R.secondBack x⟩
  · intro x finishes
    apply decide_eq_false
    rintro ⟨p,q,validP,validQ,tied⟩
    obtain ⟨b,pinA,pinB,pinC,pinD⟩ := tied (Fin.le_last _)
    have ab := R.first.prefix_finish validP finishes
    have ba := R.second.prefix_finish validQ finishes
    rw [pinA,pinB] at ab
    rw [pinC,pinD] at ba
    cases b <;> simp_all [Bool.le_iff_imp]
  · intro i x y edge
    apply Bool.le_iff_imp.mpr
    intro accepted
    apply decide_eq_true
    simp only [cut,decide_eq_true_eq] at accepted
    obtain ⟨p,q,validP,validQ,tied⟩ := accepted
    have newP := R.first.prefix_step validP edge
    have newQ := R.second.prefix_step validQ edge
    refine ⟨_,_,newP,newQ,?_⟩
    intro arrives
    by_cases earlier : R.anchor ≤ i.castSucc
    · have atMost : R.anchor.val ≤ i.val := earlier
      obtain ⟨b,pinA,pinB,pinC,pinD⟩ := tied earlier
      refine ⟨b,?_,?_,?_,?_⟩
      · rw [R.first.advance_preserves (by rw [R.firstStart]; exact atMost),pinA]
      · rw [R.first.advance_preserves (by rw [R.firstEnd]; exact atMost),pinB]
      · rw [R.second.advance_preserves (by rw [R.secondStart]; exact atMost),pinC]
      · rw [R.second.advance_preserves (by rw [R.secondEnd]; exact atMost),pinD]
    · have now : R.anchor = i.succ := by
        apply Fin.ext
        change R.anchor.val ≤ i.val+1 at arrives
        change ¬ R.anchor.val ≤ i.val at earlier
        change R.anchor.val = i.val+1
        omega
      refine ⟨R.first.value 0 y,?_,?_,?_,?_⟩
      · exact newP.atLayer _ (R.firstStart.trans now)
      · exact (newP.atLayer _ (R.firstEnd.trans now)).trans (R.firstFlip y)
      · exact (newQ.atLayer _ (R.secondStart.trans now)).trans (R.secondFlip y)
      · exact (newQ.atLayer _ (R.secondEnd.trans now)).trans (R.secondBack y)

end LayeredImplicationRefutation
end PEqualNP.ResolutionCover.SliceComparator
