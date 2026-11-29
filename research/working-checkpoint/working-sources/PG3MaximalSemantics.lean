import PEqualNP.Defs

namespace PnpResearch.PG3Maximal

abbrev Label := Fin 13
abbrev Assignment := Fin 26 → Bool

abbrev incident (p l : Label) : Prop := p = l ∨ p = l + 1 ∨ p = l + 3 ∨ p = l + 9

def avoidingLines (P : Finset Label) : Finset Label :=
  Finset.univ.filter fun l => ∀ p ∈ P, ¬incident p l

def avoidingPoints (L : Finset Label) : Finset Label :=
  Finset.univ.filter fun p => ∀ l ∈ L, ¬incident p l

def assignment (P L : Finset Label) : Assignment :=
  Fin.append (fun p : Label => decide (p ∈ P)) (fun l : Label => decide (l ∈ L))

def closed (P : Finset Label) : Prop := avoidingPoints (avoidingLines P) = P

def edgeFunction (x : Assignment) : Bool :=
  decide (∃ p l : Label, incident p l ∧ x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true)

theorem mem_avoidingLines {P : Finset Label} {l : Label} :
    l ∈ avoidingLines P ↔ ∀ p ∈ P, ¬incident p l := by
  simp [avoidingLines]

theorem mem_avoidingPoints {L : Finset Label} {p : Label} :
    p ∈ avoidingPoints L ↔ ∀ l ∈ L, ¬incident p l := by
  simp [avoidingPoints]

theorem assignment_point_true (P L : Finset Label) (p : Label) :
    assignment P L (Fin.castAdd 13 p) = true ↔ p ∈ P := by
  simp [assignment]

theorem assignment_line_true (P L : Finset Label) (l : Label) :
    assignment P L (Fin.natAdd 13 l) = true ↔ l ∈ L := by
  simp only [assignment, Fin.append_right, decide_eq_true_eq]

theorem subset_closure (P : Finset Label) : P ⊆ avoidingPoints (avoidingLines P) := by
  intro p hp
  exact mem_avoidingPoints.mpr fun l hl => mem_avoidingLines.mp hl p hp

theorem avoidingLines_closure (P : Finset Label) :
    avoidingLines (avoidingPoints (avoidingLines P)) = avoidingLines P := by
  ext l
  constructor
  · intro used
    exact mem_avoidingLines.mpr fun p hp => mem_avoidingLines.mp used p (subset_closure P hp)
  · intro initial
    exact mem_avoidingLines.mpr fun p hp => mem_avoidingPoints.mp hp l initial

theorem closure_closed (P : Finset Label) : closed (avoidingPoints (avoidingLines P)) := by
  unfold closed
  rw [avoidingLines_closure]

theorem closed_iff_maximal (P : Finset Label) :
    closed P ↔ ∀ p ∉ P, ∃ l ∈ avoidingLines P, incident p l := by
  classical
  constructor
  · intro h p omitted
    by_contra! avoid
    have added : p ∈ avoidingPoints (avoidingLines P) :=
      mem_avoidingPoints.mpr (by simpa [incident] using avoid)
    exact omitted (h ▸ added)
  · intro maximal
    apply Finset.Subset.antisymm _ (subset_closure P)
    intro p available
    by_contra omitted
    obtain ⟨l, hl, edge⟩ := maximal p omitted
    exact mem_avoidingPoints.mp available l hl edge

theorem edgeFunction_assignment_eq_false {P L : Finset Label} (h : L ⊆ avoidingLines P) :
    edgeFunction (assignment P L) = false := by
  apply decide_eq_false_iff_not.mpr
  rintro ⟨p, l, edge, hp, hl⟩
  exact mem_avoidingLines.mp (h ((assignment_line_true P L l).mp hl))
    p ((assignment_point_true P L p).mp hp) edge

theorem edgeFunction_pair_eq_true {p l : Label} (h : incident p l) :
    edgeFunction (assignment {p} {l}) = true := by
  exact decide_eq_true ⟨p, l, h, (assignment_point_true {p} {l} p).mpr (Finset.mem_singleton_self p),
    (assignment_line_true {p} {l} l).mpr (Finset.mem_singleton_self l)⟩

/-- Every negative input is contained in a closed point-line rectangle with no incidence. -/
theorem below_closed_of_false (x : Assignment) (negative : edgeFunction x = false) :
    ∃ P : Finset Label, closed P ∧
      ∀ i, x i = true → assignment P (avoidingLines P) i = true := by
  let P : Finset Label := Finset.univ.filter fun p => x (Fin.castAdd 13 p) = true
  let L : Finset Label := Finset.univ.filter fun l => x (Fin.natAdd 13 l) = true
  have noEdge : ¬ ∃ p l : Label, incident p l ∧
      x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true :=
    decide_eq_false_iff_not.mp negative
  have noHit : L ⊆ avoidingLines P := by
    intro l hl
    apply mem_avoidingLines.mpr
    intro p hp edge
    exact noEdge ⟨p, l, edge, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hl).2⟩
  let Q := avoidingPoints (avoidingLines P)
  refine ⟨Q, closure_closed P, ?_⟩
  intro i
  refine Fin.addCases (m := 13) (n := 13)
    (motive := fun j => x j = true → assignment Q (avoidingLines Q) j = true) ?_ ?_ i
  · intro p on
    have selected : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, on⟩
    exact (assignment_point_true Q (avoidingLines Q) p).mpr (subset_closure P selected)
  · intro l on
    have selected : l ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, on⟩
    exact (assignment_line_true Q (avoidingLines Q) l).mpr
      ((avoidingLines_closure P).symm ▸ noHit selected)

/-- Monotone incidence recognition is equivalent to the incident pairs and the closed negative inputs. -/
theorem computes_iff_tests (f : Assignment → Bool)
    (mono : ∀ x y : Assignment, (∀ i, x i = true → y i = true) → f x = true → f y = true) :
    (∀ x : Assignment, f x = edgeFunction x) ↔
      (∀ p l : Label, incident p l → f (assignment {p} {l}) = true) ∧
      (∀ P : Finset Label, closed P → f (assignment P (avoidingLines P)) = false) := by
  constructor
  · intro computes
    exact ⟨fun p l edge => (computes _).trans (edgeFunction_pair_eq_true edge),
      fun P _ => (computes _).trans (edgeFunction_assignment_eq_false (Finset.Subset.rfl))⟩
  · rintro ⟨accepts, rejects⟩ x
    cases status : edgeFunction x with
    | false =>
      obtain ⟨P, hP, hu⟩ := below_closed_of_false x status
      cases value : f x with
      | false => rfl
      | true =>
        have contradiction := mono _ _ hu value
        rw [rejects P hP] at contradiction
        contradiction
    | true =>
      obtain ⟨p, l, edge, hp, hl⟩ := of_decide_eq_true status
      have below (i : Fin 26) : assignment {p} {l} i = true → x i = true := by
        refine Fin.addCases (m := 13) (n := 13)
          (motive := fun j => assignment {p} {l} j = true → x j = true) ?_ ?_ i
        · intro p' same
          have equal : p' = p := Finset.mem_singleton.mp ((assignment_point_true {p} {l} p').mp same)
          exact equal.symm ▸ hp
        · intro l' same
          have equal : l' = l := Finset.mem_singleton.mp ((assignment_line_true {p} {l} l').mp same)
          exact equal.symm ▸ hl
      exact mono _ _ below (accepts p l edge)

end PnpResearch.PG3Maximal
