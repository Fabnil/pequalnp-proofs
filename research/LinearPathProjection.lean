import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.LinearPathProjection

variable {n : ℕ}

/-- A position reaches itself, and reaches later positions through active edges. -/
def Reach (active : Fin n → Prop) (p q : Fin (n + 1)) : Prop :=
  p ≤ q ∧ ∀ e : Fin n, p.val ≤ e.val → e.val < q.val → active e

def ConsecutivePinned (pinned : Fin (n + 1) → Prop) (p q : Fin (n + 1)) : Prop :=
  pinned p ∧ pinned q ∧ p < q ∧ ∀ j, p < j → j < q → ¬ pinned j

def Extends (active : Fin n → Prop) (pinned : Fin (n + 1) → Prop)
    (bit v : Fin (n + 1) → Bool) : Prop :=
  (∀ j, pinned j → v j = bit j) ∧ ∀ e, active e → v e.castSucc ≤ v e.succ

theorem Reach.refl (active : Fin n → Prop) (p : Fin (n + 1)) : Reach active p p :=
  ⟨le_rfl, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩

variable {active : Fin n → Prop} {pinned : Fin (n + 1) → Prop}
variable {bit : Fin (n + 1) → Bool}

theorem Reach.restrict {p q a b : Fin (n + 1)} (path : Reach active p q)
    (left : p ≤ a) (order : a ≤ b) (right : b ≤ q) : Reach active a b :=
  ⟨order, fun e lo hi => path.2 e (Nat.le_trans left lo) (Nat.lt_of_lt_of_le hi right)⟩

theorem Reach.next {p : Fin (n + 1)} {e : Fin n} (path : Reach active p e.castSucc)
    (on : active e) : Reach active p e.succ := by
  refine ⟨Nat.le_trans path.1 (Nat.le_succ _), ?_⟩
  intro j lo hi
  by_cases prior : j.val < e.val
  · exact path.2 j lo prior
  · have same : j = e := Fin.ext (by change j.val < e.val + 1 at hi; omega)
    simpa only [same] using on

theorem le_of_reach {v : Fin (n + 1) → Bool}
    (step : ∀ e : Fin n, active e → v e.castSucc ≤ v e.succ) {p q : Fin (n + 1)}
    (path : Reach active p q) : v p ≤ v q := by
  refine Fin.induction (motive := fun j => Reach active p j → v p ≤ v j) ?_ ?_ q path
  · intro first
    have same : p = (0 : Fin (n + 1)) := Fin.ext (Nat.eq_zero_of_le_zero first.1)
    simpa only [same] using (show v 0 ≤ v 0 from le_rfl)
  · intro e ih reached
    by_cases prior : p ≤ e.castSucc
    · have earlier := reached.restrict le_rfl prior (Nat.le_succ e.val)
      exact le_trans (ih earlier) (step e (reached.2 e prior (Nat.lt_succ_self _)))
    · have same : p = e.succ := by
        apply Fin.ext
        have bound : p.val ≤ e.val + 1 := reached.1
        change ¬ p.val ≤ e.val at prior
        change p.val = e.val + 1
        omega
      simpa only [same] using (show v e.succ ≤ v e.succ from le_rfl)

/-- Compatibility of consecutive pins propagates across every active subpath. -/
theorem pinned_le_of_consecutive
    (compatible : ∀ p q, ConsecutivePinned pinned p q → Reach active p q → bit p ≤ bit q)
    {p q : Fin (n + 1)} (pinP : pinned p) (pinQ : pinned q) (path : Reach active p q) :
    bit p ≤ bit q := by
  classical
  suffices all : ∀ (d : ℕ) (a b : Fin (n + 1)), b.val - a.val = d →
      pinned a → pinned b → Reach active a b → bit a ≤ bit b from
    all _ p q rfl pinP pinQ path
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b distance left right whole
    by_cases same : a = b
    · simpa only [same] using (show bit b ≤ bit b from le_rfl)
    have ordered : a < b := lt_of_le_of_ne whole.1 same
    by_cases inside : ∃ j, a < j ∧ j < b ∧ pinned j
    · obtain ⟨j, lo, hi, pinMid⟩ := inside
      have first := whole.restrict le_rfl lo.le hi.le
      have second := whole.restrict lo.le hi.le le_rfl
      change a.val < j.val at lo
      change j.val < b.val at hi
      exact le_trans (ih (j.val - a.val) (by omega) a j rfl left pinMid first)
        (ih (b.val - j.val) (by omega) j b rfl pinMid right second)
    · exact compatible a b ⟨left, right, ordered, fun j lo hi pin => inside ⟨j, lo, hi, pin⟩⟩ whole

/-- Assign one exactly where an active interval carries a pinned one. -/
noncomputable def propagate (active : Fin n → Prop) (pinned : Fin (n + 1) → Prop)
    (bit : Fin (n + 1) → Bool) (q : Fin (n + 1)) : Bool := by
  classical
  exact decide (∃ p, pinned p ∧ bit p = true ∧ Reach active p q)

@[simp] theorem propagate_true_iff (q : Fin (n + 1)) :
    propagate active pinned bit q = true ↔ ∃ p, pinned p ∧ bit p = true ∧ Reach active p q := by
  classical
  simp [propagate]

theorem propagate_step {e : Fin n} (on : active e) :
    propagate active pinned bit e.castSucc ≤ propagate active pinned bit e.succ := by
  apply Bool.le_iff_imp.mpr
  intro yes
  obtain ⟨p, pin, bitTrue, path⟩ := (propagate_true_iff _).mp yes
  exact (propagate_true_iff _).mpr ⟨p, pin, bitTrue, path.next on⟩

theorem propagate_extends
    (compatible : ∀ p q, ConsecutivePinned pinned p q → Reach active p q → bit p ≤ bit q) :
    Extends active pinned bit (propagate active pinned bit) := by
  refine ⟨?_, fun _ => propagate_step⟩
  intro q pinQ
  apply Bool.eq_iff_iff.mpr
  rw [propagate_true_iff]
  constructor
  · rintro ⟨p, pinP, yes, path⟩
    exact Bool.le_iff_imp.mp (pinned_le_of_consecutive compatible pinP pinQ path) yes
  · intro yes
    exact ⟨q, pinQ, yes, Reach.refl active q⟩

theorem exists_extension_iff (active : Fin n → Prop) (pinned : Fin (n + 1) → Prop)
    (bit : Fin (n + 1) → Bool) :
    (∃ v, Extends active pinned bit v) ↔
      ∀ p q, ConsecutivePinned pinned p q → Reach active p q → bit p ≤ bit q := by
  constructor
  · rintro ⟨v, pins, edges⟩ p q ⟨pinP, pinQ, _, _⟩ path
    simpa only [pins p pinP, pins q pinQ] using le_of_reach edges path
  · intro compatible
    exact ⟨propagate active pinned bit, propagate_extends compatible⟩

end PEqualNP.ResolutionCover.SliceComparator.LinearPathProjection
