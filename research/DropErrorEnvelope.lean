import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

namespace PEqualNP.ResolutionCover.SliceComparator

variable {α : Type*} [Preorder α]

/-- Each pair is ordered, and every earlier right endpoint precedes every
later left endpoint. -/
def OrderedProfileDrops (positive negative : α → Prop) (steps : List (α × α)) : Prop :=
  (∀ p ∈ steps, p.1 ≤ p.2 ∧ positive p.1 ∧ negative p.2) ∧
    steps.Pairwise (fun p q => p.2 ≤ q.1)

def profileDropWeight (lower upper : α → ℝ) (steps : List (α × α)) : ℝ :=
  (steps.map fun p => lower p.1-upper p.2).sum

private theorem weight_le_interval {lower upper A : α → ℝ} (mono : Monotone A) {hi : ℝ}
    (steps : List (α × α)) (ordered : steps.Pairwise (fun p q => p.2 ≤ q.1))
    (each : ∀ p ∈ steps, lower p.1-upper p.2 ≤ A p.2-A p.1)
    (ends : ∀ p ∈ steps, A p.2 ≤ hi) (lo : ℝ) (room : lo ≤ hi)
    (starts : ∀ p ∈ steps, lo ≤ A p.1) :
    profileDropWeight lower upper steps ≤ hi-lo := by
  induction steps generalizing lo with
  | nil => simpa [profileDropWeight] using sub_nonneg.mpr room
  | cons first rest ih =>
    obtain ⟨ahead,sorted⟩ := List.pairwise_cons.mp ordered
    have firstWeight := each first (by simp)
    have firstStart := starts first (by simp)
    have firstEnd := ends first (by simp)
    have remaining := ih sorted (fun p mem => each p (List.mem_cons_of_mem _ mem))
      (fun p mem => ends p (List.mem_cons_of_mem _ mem)) (A first.2) firstEnd
      (fun p mem => mono (ahead p mem))
    change lower first.1-upper first.2+profileDropWeight lower upper rest ≤ hi-lo
    linarith

private theorem exists_monotone_envelope_of_weighted_drops
    (positive negative : α → Prop) (lower upper : α → ℝ) (K : ℝ)
    (qualifies : ∀ x y, x ≤ y → upper y < lower x → positive x ∧ negative y)
    (bound : ∀ steps, OrderedProfileDrops positive negative steps →
      profileDropWeight lower upper steps ≤ K) :
    ∃ A B : α → ℝ, Monotone A ∧ Monotone B ∧
      (∀ x, 0 ≤ A x ∧ A x ≤ K) ∧ ∀ x, lower x ≤ B x-A x ∧ B x-A x ≤ upper x := by
  let histories (x : α) : Set ℝ :=
    {s | ∃ steps : List (α × α), OrderedProfileDrops positive negative steps ∧
      (∀ p ∈ steps, p.2 ≤ x) ∧ profileDropWeight lower upper steps = s}
  let A (x : α) : ℝ := sSup (histories x)
  have zero_mem (x : α) : 0 ∈ histories x := by
    refine ⟨[],?_,by simp,by simp [profileDropWeight]⟩
    simp [OrderedProfileDrops]
  have histories_nonempty (x : α) : (histories x).Nonempty := ⟨0,zero_mem x⟩
  have histories_bdd (x : α) : BddAbove (histories x) := by
    refine ⟨K,?_⟩
    rintro _ ⟨steps,good,_,rfl⟩
    exact bound steps good
  have A_mono : Monotone A := by
    intro x y le
    apply csSup_le_csSup (histories_bdd y) (histories_nonempty x)
    rintro _ ⟨steps,good,ends,rfl⟩
    exact ⟨steps,good,fun p mem => (ends p mem).trans le,rfl⟩
  have append_value {x y : α} (le : x ≤ y) (yes : positive x) (no : negative y)
      {s : ℝ} (mem : s ∈ histories x) : s+lower x-upper y ∈ histories y := by
    obtain ⟨steps,good,ends,weight⟩ := mem
    refine ⟨steps ++ [(x,y)],⟨?_,?_⟩,?_,?_⟩
    · intro p present
      rcases List.mem_append.mp present with old | last
      · exact good.1 p old
      · have same : p = (x,y) := by simpa using last
        subst p
        exact ⟨le,yes,no⟩
    · rw [List.pairwise_append]
      refine ⟨good.2,by simp,?_⟩
      intro p old q last
      have same : q = (x,y) := by simpa using last
      subst q
      exact ends p old
    · intro p present
      rcases List.mem_append.mp present with old | last
      · exact (ends p old).trans le
      · have same : p = (x,y) := by simpa using last
        subst p
        exact le_rfl
    · calc
        profileDropWeight lower upper (steps ++ [(x,y)]) =
            profileDropWeight lower upper steps + (lower x-upper y) := by
          simp [profileDropWeight,List.sum_append]
        _ = _ := by linarith
  have compatible {x y : α} (le : x ≤ y) : A x+lower x ≤ A y+upper y := by
    by_cases gap : upper y < lower x
    · obtain ⟨yes,no⟩ := qualifies x y le gap
      have rise : A x ≤ A y+upper y-lower x := by
        apply csSup_le (histories_nonempty x)
        intro s mem
        have enlarged : s+lower x-upper y ≤ A y :=
          le_csSup (histories_bdd y) (append_value le yes no mem)
        linarith
      linarith
    · linarith [A_mono le]
  let values (x : α) : Set ℝ := {s | ∃ y, y ≤ x ∧ A y+lower y = s}
  let B (x : α) : ℝ := sSup (values x)
  have value_self (x : α) : A x+lower x ∈ values x := ⟨x,le_rfl,rfl⟩
  have values_nonempty (x : α) : (values x).Nonempty := ⟨_,value_self x⟩
  have values_bdd (x : α) : BddAbove (values x) := by
    refine ⟨A x+upper x,?_⟩
    rintro _ ⟨y,le,rfl⟩
    exact compatible le
  refine ⟨A,B, A_mono,?_,?_,?_⟩
  · intro x y le
    apply csSup_le_csSup (values_bdd y) (values_nonempty x)
    rintro _ ⟨z,below,rfl⟩
    exact ⟨z,below.trans le,rfl⟩
  · intro x
    refine ⟨le_csSup (histories_bdd x) (zero_mem x),csSup_le (histories_nonempty x) ?_⟩
    rintro _ ⟨steps,good,_,rfl⟩
    exact bound steps good
  · intro x
    have lowerBound : A x+lower x ≤ B x := le_csSup (values_bdd x) (value_self x)
    have upperBound : B x ≤ A x+upper x := by
      apply csSup_le (values_nonempty x)
      rintro _ ⟨y,le,rfl⟩
      exact compatible le
    constructor <;> linarith

/-- Weighted sequences of ordered pairs describe exactly the constraints
on the rank when lower and upper bounds on the vote are prescribed. -/
theorem monotone_envelope_iff_weighted_drops
    (positive negative : α → Prop) (lower upper : α → ℝ) (K : ℝ) (K_nonneg : 0 ≤ K)
    (qualifies : ∀ x y, x ≤ y → upper y < lower x → positive x ∧ negative y) :
    (∃ A B : α → ℝ, Monotone A ∧ Monotone B ∧
      (∀ x, 0 ≤ A x ∧ A x ≤ K) ∧ ∀ x, lower x ≤ B x-A x ∧ B x-A x ≤ upper x) ↔
      ∀ steps, OrderedProfileDrops positive negative steps → profileDropWeight lower upper steps ≤ K := by
  constructor
  · rintro ⟨A,B,A_mono,B_mono,cap,fit⟩ steps ordered
    have each (p : α × α) (mem : p ∈ steps) :
        lower p.1-upper p.2 ≤ A p.2-A p.1 := by
      have order := B_mono (ordered.1 p mem).1
      linarith [(fit p.1).1,(fit p.2).2]
    simpa using weight_le_interval A_mono steps ordered.2 each (fun p _ => (cap p.2).2)
      0 K_nonneg (fun p _ => (cap p.1).1)
  · exact exists_monotone_envelope_of_weighted_drops positive negative lower upper K qualifies

noncomputable def promisedErrorLower (P : α → Prop) (f : α → Bool) (ε : α → ℝ) (x : α) : ℝ := by
  classical
  exact if P x ∧ f x = true then 1-ε x else 0

noncomputable def promisedErrorUpper (P : α → Prop) (f : α → Bool) (ε : α → ℝ) (x : α) : ℝ := by
  classical
  exact if P x ∧ f x = false then ε x else 1

/-- Feasibility with a different pointwise error bound at each promised
input is equivalent to all weighted descent inequalities. -/
theorem monotone_error_envelope_iff
    (P : α → Prop) (f : α → Bool) (ε : α → ℝ)
    (valid : ∀ x, P x → 0 ≤ ε x ∧ ε x ≤ 1) (K : ℕ) :
    (∃ A B : α → ℝ, Monotone A ∧ Monotone B ∧
      (∀ x, 0 ≤ A x ∧ A x ≤ (K : ℝ)) ∧
      ∀ x, promisedErrorLower P f ε x ≤ B x-A x ∧ B x-A x ≤ promisedErrorUpper P f ε x) ↔
      ∀ steps, OrderedProfileDrops (fun x => P x ∧ f x = true) (fun x => P x ∧ f x = false) steps →
        profileDropWeight (promisedErrorLower P f ε) (promisedErrorUpper P f ε) steps ≤ (K : ℝ) := by
  apply monotone_envelope_iff_weighted_drops _ _ _ _ _ (Nat.cast_nonneg _)
  intro x y _ gap
  classical
  by_cases yes : P x ∧ f x = true <;> by_cases no : P y ∧ f y = false
  · exact ⟨yes,no⟩
  · rw [promisedErrorLower,ite_eq_left yes,promisedErrorUpper,ite_eq_right no] at gap
    linarith [(valid x yes.1).1]
  · rw [promisedErrorLower,ite_eq_right yes,promisedErrorUpper,ite_eq_left no] at gap
    linarith [(valid y no.1).1]
  · rw [promisedErrorLower,ite_eq_right yes,promisedErrorUpper,ite_eq_right no] at gap
    linarith

end PEqualNP.ResolutionCover.SliceComparator
