import Mathlib
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.HornCut.DecisionList

open PEqualNP.Outside.L_lib_823 (Cb)

variable {ι : Type}

/-- Scan inputs in order and return the label of the first false input. -/
def evaluate (tests : List (ι × Bool)) (fallback : Bool) (x : ι → Bool) : Bool :=
  match tests with
  | [] => fallback
  | (i, label) :: rest => if x i then evaluate rest fallback x else label

theorem evaluate_eq_find (tests : List (ι × Bool)) (fallback : Bool) (x : ι → Bool) :
    evaluate tests fallback x = ((tests.find? fun p => !(x p.1)).map Prod.snd).getD fallback := by
  induction tests with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, label⟩ := p
    cases h : x i
    · simp [evaluate, h]
    · simpa [evaluate, List.find?_cons, h] using ih

theorem evaluate_map_filter {J : Type} (ranks : List J) (kept : J → Bool)
    (port : J → ι) (label : J → Bool) (fallback : Bool) (x : ι → Bool) :
    evaluate ((ranks.filter kept).map fun j => (port j, label j)) fallback x =
      ((ranks.find? fun j => kept j && !(x (port j))).map label).getD fallback := by
  simp [evaluate_eq_find, Function.comp_def]

theorem evaluate_of_all_true (tests : List (ι × Bool)) (fallback : Bool) (x : ι → Bool)
    (all_true : ∀ p ∈ tests, x p.1 = true) :
    evaluate tests fallback x = fallback := by
  have missing : (tests.find? fun p => !(x p.1)) = none :=
    List.find?_eq_none.mpr (fun p hp => by simp [all_true p hp])
  rw [evaluate_eq_find, missing]
  rfl

theorem evaluate_of_first_false (tests : List (ι × Bool)) (fallback : Bool) (x : ι → Bool)
    {j : ℕ} (hj : j < tests.length)
    (first_false : x tests[j].1 = false)
    (earlier_true : ∀ k : ℕ, (hk : k < j) → x (tests[k]'(hk.trans hj)).1 = true) :
    evaluate tests fallback x = tests[j].2 := by
  have found : (tests.find? fun p => !(x p.1)) = some tests[j] := by
    apply List.find?_eq_some_iff_getElem.mpr
    exact ⟨by simp [first_false], ⟨j, hj, rfl, fun k hk => by simp [earlier_true k hk]⟩⟩
  rw [evaluate_eq_find, found]
  rfl

theorem evaluate_congr (tests : List (ι × Bool)) (fallback : Bool) {x y : ι → Bool}
    (agree : ∀ p ∈ tests, x p.1 = y p.1) :
    evaluate tests fallback x = evaluate tests fallback y := by
  induction tests with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, label⟩ := p
    have head : x i = y i := agree (i, label) (by simp)
    have tail : ∀ p ∈ rest, x p.1 = y p.1 :=
      fun p hp => agree p (List.mem_cons_of_mem _ hp)
    simp only [evaluate, head, ih tail]

private theorem cb_singleton (i : ι) (label fallback : Bool) :
    Cb ι 1 (evaluate [(i, label)] fallback) := by
  cases label <;> cases fallback
  · apply Cb.congr (Cb.const false)
    intro x
    cases h : x i <;> simp [evaluate, h]
  · apply Cb.congr ((Cb.var i).mono (by decide))
    intro x
    cases h : x i <;> simp [evaluate, h]
  · apply Cb.congr (Cb.var i).not
    intro x
    cases h : x i <;> simp [evaluate, h]
  · apply Cb.congr (Cb.const true)
    intro x
    cases h : x i <;> simp [evaluate, h]

/-- The last test costs at most one gate. Each preceding test adds one
AND, or one NOT and one OR. The empty list costs one constant gate. -/
theorem cb_evaluate (tests : List (ι × Bool)) (fallback : Bool) :
    Cb ι (2 * (tests.length - 1) + 1) (evaluate tests fallback) := by
  induction tests with
  | nil => exact Cb.const fallback
  | cons p rest ih =>
    obtain ⟨i, label⟩ := p
    by_cases empty : rest = []
    · subst rest
      exact cb_singleton i label fallback
    have positive : 0 < rest.length := List.length_pos_iff.mpr empty
    cases label
    · have c := (Cb.var i).and ih
      apply Cb.congr (c.mono (by simp only [List.length_cons]; omega))
      intro x
      cases h : x i <;> simp [evaluate, h]
    · have c := (Cb.var i).not.or ih
      apply Cb.congr (c.mono (by simp only [List.length_cons]; omega))
      intro x
      cases h : x i <;> simp [evaluate, h]

end PEqualNP.ResolutionCover.SliceComparator.HornCut.DecisionList
