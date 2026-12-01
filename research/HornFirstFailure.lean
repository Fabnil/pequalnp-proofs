import HornRefutation
import Mathlib.Data.Finset.Max

namespace PEqualNP.ResolutionCover.SliceComparator.HornCut.Refutation

variable {I V : Type} {R : I → Rule V} (D : Refutation R)

abbrev Position := Fin (D.steps.length+1)

def producer (j : D.Position) : I := Fin.lastCases D.last D.reason j

theorem head_step (j : Fin D.steps.length) :
    (R (D.producer j.castSucc)).head = some (D.steps.get j) := by
  simpa [producer] using D.reason_head j

theorem head_last : (R (D.producer (Fin.last D.steps.length))).head = none := by
  simpa [producer] using D.last_head

private theorem body_before {j : D.Position} {v : V}
    (used : v ∈ (R (D.producer j)).body) :
    ∃ k : D.Position, k < j ∧ (R (D.producer k)).head = some v := by
  induction j using Fin.lastCases with
  | last =>
    have member : v ∈ D.steps := D.last_body v (by simpa [producer] using used)
    obtain ⟨k,equal⟩ := List.mem_iff_get.mp member
    exact ⟨k.castSucc, k.isLt, (D.head_step k).trans (congrArg some equal)⟩
  | cast j =>
    have member : v ∈ (R (D.reason j)).body := by simpa [producer] using used
    obtain ⟨k,before,equal⟩ := D.toDerivation.reason_body_precedes j v member
    exact ⟨k.castSucc,before,(D.head_step k).trans (congrArg some equal)⟩

/-- The contradiction is a final, always failing step. -/
def Fails (seen : V → Prop) (x : V → Bool) (j : D.Position) : Prop :=
  match (R (D.producer j)).head with
  | none => True
  | some v => seen v ∧ x v = false

private noncomputable def failures (seen : V → Prop) (x : V → Bool) : Finset D.Position := by
  classical
  exact Finset.univ.filter (D.Fails seen x)

@[simp] private theorem mem_failures (seen : V → Prop) (x : V → Bool) (j : D.Position) :
    j ∈ D.failures seen x ↔ D.Fails seen x j := by
  classical
  simp [failures]

private theorem failures_nonempty (seen : V → Prop) (x : V → Bool) :
    (D.failures seen x).Nonempty := by
  exact ⟨Fin.last _, (D.mem_failures _ _ _).mpr (by simp [Fails,D.head_last])⟩

noncomputable def first (seen : V → Prop) (x : V → Bool) : D.Position :=
  (D.failures seen x).min' (D.failures_nonempty seen x)

theorem first_fails (seen : V → Prop) (x : V → Bool) : D.Fails seen x (D.first seen x) :=
  (D.mem_failures _ _ _).mp (Finset.min'_mem _ _)

theorem first_le_of_fails {seen : V → Prop} {x : V → Bool} {j : D.Position}
    (fails : D.Fails seen x j) : D.first seen x ≤ j :=
  Finset.min'_le _ _ ((D.mem_failures _ _ _).mpr fails)

theorem fails_of_agree {seen other : V → Prop} {x y : V → Bool}
    (agrees : ∀ v, seen v → other v ∧ y v = x v) {j : D.Position}
    (fails : D.Fails seen x j) : D.Fails other y j := by
  cases head : (R (D.producer j)).head with
  | none => simp [Fails,head]
  | some v =>
    simp only [Fails,head] at fails ⊢
    exact ⟨(agrees v fails.1).1,(agrees v fails.1).2.trans fails.2⟩

theorem first_eq_of_subset {seen other : V → Prop} {x y : V → Bool}
    (agrees : ∀ v, seen v → other v ∧ y v = x v)
    (fails : D.Fails seen x (D.first other y)) :
    D.first seen x = D.first other y :=
  le_antisymm (D.first_le_of_fails fails)
    (D.first_le_of_fails (D.fails_of_agree agrees (D.first_fails _ _)))

/-- If the body is observed, the first failing rule is falsified locally. -/
theorem producer_false (seen : V → Prop) (x : V → Bool)
    (bodySeen : ∀ v, v ∈ (R (D.producer (D.first seen x))).body → seen v) :
    ¬ (R (D.producer (D.first seen x))).Holds x := by
  let j := D.first seen x
  have body : ∀ v ∈ (R (D.producer j)).body, x v = true := by
    intro v member
    obtain ⟨k,earlier,head⟩ := D.body_before member
    apply Bool.eq_true_of_not_eq_false
    intro absent
    have failed : D.Fails seen x k := by
      simp [Fails,head,bodySeen v member,absent]
    exact (not_lt_of_ge (D.first_le_of_fails failed)) earlier
  intro valid
  obtain ⟨v,head,yes⟩ := valid body
  change (R (D.producer j)).head = some v at head
  have failed := D.first_fails seen x
  change D.Fails seen x j at failed
  simp [Fails,head,yes] at failed

end PEqualNP.ResolutionCover.SliceComparator.HornCut.Refutation
