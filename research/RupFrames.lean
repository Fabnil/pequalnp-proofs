import PEqualNP.Defs.SearchRUP

namespace PnpResearch.RupFrames

open PEqualNP.ProofComplexity PEqualNP.Search

variable {V : Type}

def Consistent (frame : Literal V → Prop) : Prop :=
  ∀ l, frame l → ¬ frame (negLit l)

def Stable (frame : Literal V → Prop) (clause : Clause V) : Prop :=
  (∃ l ∈ clause, frame l) ∨
  ∃ l ∈ clause, ∃ k ∈ clause, l ≠ k ∧ ¬ frame (negLit l) ∧ ¬ frame (negLit k)

def Dead (frame : Literal V → Prop) (clause : Clause V) : Prop :=
  ∀ l ∈ clause, frame (negLit l)

private theorem neg_neg (l : Literal V) : negLit (negLit l) = l := by
  rcases l with ⟨v, b⟩
  cases b <;> rfl

private theorem stable_not_dead {S : Literal V → Prop} (ok : Consistent S)
    {d : Clause V} (h : Stable S d) : ¬ Dead S d := by
  intro dead
  rcases h with ⟨l, hl, holds⟩ | ⟨l, hl, _, _, _, openLit, _⟩
  · exact ok l holds (dead l hl)
  · exact openLit (dead l hl)

private theorem frame_contains_propagation {S : Literal V → Prop} {Γ : Set (Clause V)}
    {A : Set (Literal V)} (ok : Consistent S) (stable : ∀ d ∈ Γ, Stable S d)
    (extendsA : ∀ l ∈ A, S l) {l : Literal V} (forced : UPForces Γ A l) : S l := by
  induction forced with
  | hyp premise => exact extendsA _ premise
  | @unit d l hd hl step ih =>
    rcases stable d hd with ⟨k, hk, holds⟩ | ⟨k, hk, q, hq, neq, unk, unq⟩
    · by_cases e : k = l
      · exact e ▸ holds
      · exact (ok k holds (ih k hk e)).elim
    · by_cases e : k = l
      · exact (unq (ih q hq (fun h => neq (e.trans h.symm)))).elim
      · exact (unk (ih k hk e)).elim

private theorem assumption_of_both {Γ : Set (Clause V)} {A : Set (Literal V)}
    (noDead : ∀ d ∈ Γ, ¬ Dead (UPForces Γ A) d) {l : Literal V}
    (positive : UPForces Γ A l) (negative : UPForces Γ A (negLit l)) : l ∈ A := by
  cases positive with
  | hyp h => exact h
  | @unit d l hd hl step =>
    exfalso
    apply noDead d hd
    intro k hk
    by_cases eq : k = l
    · simpa only [eq] using negative
    · exact step k hk eq

private theorem stable_closure {Γ : Set (Clause V)} {A : Set (Literal V)}
    (noDead : ∀ d ∈ Γ, ¬ Dead (UPForces Γ A) d) : ∀ d ∈ Γ, Stable (UPForces Γ A) d := by
  classical
  intro d hd
  by_cases holds : ∃ l ∈ d, UPForces Γ A l
  · exact Or.inl holds
  · have live : ∃ l ∈ d, ¬ UPForces Γ A (negLit l) := by
      by_contra h
      exact noDead d hd (fun l hl => by
        by_contra no
        exact h ⟨l, hl, no⟩)
    obtain ⟨l, hl, openLit⟩ := live
    by_cases pair : ∃ k ∈ d, k ≠ l ∧ ¬ UPForces Γ A (negLit k)
    · obtain ⟨k, hk, neq, openK⟩ := pair
      exact Or.inr ⟨l, hl, k, hk, Ne.symm neq, openLit, openK⟩
    · have last : UPForces Γ A l := UPForces.unit hd hl (fun k hk neq => by
        by_contra no
        exact pair ⟨k, hk, neq, no⟩)
      exact (holds ⟨l, hl, last⟩).elim

/-- For consistent assumptions, failure of unit propagation is equivalent to the
existence of a consistent partial assignment that is closed under all known clauses. -/
theorem no_conflict_iff_frame (Γ : Set (Clause V)) (A : Set (Literal V))
    (consistentAssumptions : Consistent (fun l => l ∈ A)) :
    (¬ ∃ d ∈ Γ, Dead (UPForces Γ A) d) ↔
      ∃ S : Literal V → Prop, Consistent S ∧
        (∀ l ∈ A, S l) ∧ ∀ d ∈ Γ, Stable S d := by
  constructor
  · intro noConflict
    have noDead : ∀ d ∈ Γ, ¬ Dead (UPForces Γ A) d :=
      fun d hd dead => noConflict ⟨d, hd, dead⟩
    refine ⟨UPForces Γ A, ?_, fun _ h => UPForces.hyp h, stable_closure noDead⟩
    intro l positive negative
    exact consistentAssumptions l (assumption_of_both noDead positive negative)
      (assumption_of_both noDead negative (by simpa only [neg_neg] using positive))
  · rintro ⟨S, ok, extendsA, stable⟩ ⟨d, hd, conflict⟩
    exact stable_not_dead ok (stable d hd)
      (fun l hl => frame_contains_propagation ok stable extendsA (conflict l hl))

/-- A nontautological clause is RUP exactly when no stable frame falsifies it. -/
theorem rup_iff_no_frame (Γ : Set (Clause V)) (C : Clause V)
    (ok : Consistent (fun l => l ∈ negLit '' (↑C : Set (Literal V)))) :
    IsRUP Γ C ↔ ¬ ∃ S : Literal V → Prop, Consistent S ∧
      Dead S C ∧ ∀ d ∈ Γ, Stable S d := by
  classical
  have ext (S : Literal V → Prop) :
      (∀ l ∈ negLit '' (↑C : Set (Literal V)), S l) ↔ Dead S C := by
    constructor
    · intro all l hl
      exact all (negLit l) ⟨l, hl, rfl⟩
    · rintro dead _ ⟨l, hl, rfl⟩
      exact dead l hl
  have h := no_conflict_iff_frame Γ (negLit '' (↑C : Set (Literal V))) ok
  change (¬ IsRUP Γ C) ↔ _ at h
  simp only [ext] at h
  constructor
  · intro rup frame
    exact (h.mpr frame) rup
  · intro noFrame
    by_contra noRup
    exact noFrame (h.mp noRup)

def Admissible (S : Literal V → Prop) : List (Clause V) → Prop
  | [] => True
  | c :: previous =>
      Admissible S previous ∧ ((∀ d ∈ previous, Stable S d) → ¬ Dead S c)

def Unit (S : Literal V → Prop) (C : Clause V) : Prop :=
  ¬ Stable S C ∧ ¬ Dead S C

/-- A frame is blocked if a unit clause precedes any clause falsified by the frame.
The recursive list is in the project's newest-first order. -/
def Blocks (S : Literal V → Prop) : List (Clause V) → Prop
  | [] => False
  | c :: previous =>
      Blocks S previous ∨ ((∀ d ∈ previous, ¬ Dead S d) ∧ Unit S c)

private theorem admissible_of_no_dead (S : Literal V → Prop) :
    ∀ ρ : List (Clause V), (∀ d ∈ ρ, ¬ Dead S d) → Admissible S ρ := by
  intro ρ
  induction ρ with
  | nil => exact fun _ => trivial
  | cons c tail ih =>
    intro h
    exact ⟨ih (fun d hd => h d (List.mem_cons_of_mem _ hd)),
      fun _ => h c List.mem_cons_self⟩

theorem blocks_iff (S : Literal V → Prop) (ok : Consistent S) (ρ : List (Clause V)) :
    Blocks S ρ ↔ Admissible S ρ ∧ (∃ d ∈ ρ, ¬ Stable S d) := by
  classical
  induction ρ with
  | nil => simp [Blocks, Admissible]
  | cons c tail ih =>
    constructor
    · rintro (previous | ⟨noDead, unit⟩)
      · obtain ⟨ad, d, hd, unstable⟩ := ih.mp previous
        exact ⟨⟨ad, fun all => (unstable (all d hd)).elim⟩,
          d, List.mem_cons_of_mem c hd, unstable⟩
      · exact ⟨⟨admissible_of_no_dead S tail noDead, fun _ => unit.2⟩,
          c, List.mem_cons_self, unit.1⟩
    · rintro ⟨⟨ad, neDead⟩, witness⟩
      by_cases earlier : ∃ d ∈ tail, ¬ Stable S d
      · exact Or.inl (ih.mpr ⟨ad, earlier⟩)
      · have st : ∀ d ∈ tail, Stable S d := fun d hd => by
          by_contra no
          exact earlier ⟨d, hd, no⟩
        obtain ⟨d, hd, h⟩ := witness
        rw [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact Or.inr ⟨fun d hd => stable_not_dead ok (st d hd), h, neDead st⟩
        · exact (h (st d hd)).elim

/-- Checking every base-stable frame characterizes a nontautological RUP trace. -/
theorem run_iff_admissible (F : Set (Clause V)) (ρ : List (Clause V))
    (nonTaut : ∀ c ∈ ρ, Consistent (fun l => l ∈ negLit '' (↑c : Set (Literal V)))) :
    IsRUPRun F ρ ↔
      ∀ S : Literal V → Prop, Consistent S → (∀ d ∈ F, Stable S d) → Admissible S ρ := by
  induction ρ with
  | nil => exact ⟨fun _ _ _ _ => trivial, fun _ => IsRUPRun.nil⟩
  | cons c tail ih =>
    have tailNonTaut : ∀ d ∈ tail, Consistent (fun l => l ∈ negLit '' (↑d : Set (Literal V))) :=
      fun d hd => nonTaut d (List.mem_cons_of_mem _ hd)
    constructor
    · intro run S ok base
      cases run with
      | learn past rup =>
        refine ⟨(ih tailNonTaut).mp past S ok base, fun old dead => ?_⟩
        have impossible := (rup_iff_no_frame _ c (nonTaut c List.mem_cons_self)).mp rup
        exact impossible ⟨S, ok, dead, fun d hd => hd.elim (base d) (old d)⟩
    · intro frames
      apply IsRUPRun.learn ((ih tailNonTaut).mpr (fun S ok base => (frames S ok base).1))
      apply (rup_iff_no_frame _ c (nonTaut c List.mem_cons_self)).mpr
      rintro ⟨S, ok, dead, stable⟩
      exact (frames S ok (fun d hd => stable d (Or.inl hd))).2
        (fun d hd => stable d (Or.inr hd)) dead

/-- In a refutation ending with the empty clause, every base-stable frame must
have been blocked before that last clause. -/
theorem refutation_iff_blocks (F : Set (Clause V)) (ρ : List (Clause V))
    (nonTaut : ∀ c ∈ (∅ :: ρ), Consistent (fun l => l ∈ negLit '' (↑c : Set (Literal V)))) :
    IsRUPRun F (∅ :: ρ) ↔
      ∀ S : Literal V → Prop, Consistent S → (∀ d ∈ F, Stable S d) → Blocks S ρ := by
  classical
  rw [run_iff_admissible F _ nonTaut]
  constructor
  · intro adm S ok base
    have h := adm S ok base
    apply (blocks_iff S ok ρ).mpr
    refine ⟨h.1, ?_⟩
    by_contra none
    have allStable : ∀ d ∈ ρ, Stable S d := fun d hd => by
      by_contra no
      exact none ⟨d, hd, no⟩
    exact h.2 allStable (by simp [Dead])
  · intro blocks S ok base
    obtain ⟨ad, d, hd, unstable⟩ := (blocks_iff S ok ρ).mp (blocks S ok base)
    exact ⟨ad, fun all => (unstable (all d hd)).elim⟩

end PnpResearch.RupFrames
