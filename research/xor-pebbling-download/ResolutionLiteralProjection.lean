import Mathlib
import PEqualNP.Defs.ProofComplexity

/-!
Ordinary resolution under a signed literal substitution, allowing constants
and collisions. Each live image is represented by a derived subclause.

The local signed-pivot pruning adapts `PEqualNP/Outside/L_pcx_270.lean`
under the repository's Apache-2.0 license. Here the argument also handles
constant pivots and tracks the line count and width of list derivations.
-/

namespace ResolutionLiteralProjection

open PEqualNP.ProofComplexity

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- A target literal or a constant truth value. -/
abbrev Term (W : Type) := Bool ⊕ Literal W

private def flipTerm : Term W → Term W
  | .inl b => .inl (!b)
  | .inr (v, b) => .inr (v, !b)

private def imageLit (f : V → Term W) (l : Literal V) : Term W :=
  if l.2 then f l.1 else flipTerm (f l.1)

private def singletonClause : Term W → Clause W
  | .inl _ => ∅
  | .inr l => {l}

/-- The nonconstant image literals, with duplicate images counted only once. -/
def imageClause (f : V → Term W) (C : Clause V) : Clause W :=
  C.biUnion (fun l => singletonClause (imageLit f l))

private def Clean (C : Clause W) : Prop :=
  ∀ v s, (v, s) ∈ C → (v, !s) ∉ C

omit [DecidableEq W] in
private theorem clean_subset {A B : Clause W} (h : A ⊆ B) (clean : Clean B) : Clean A :=
  fun v s hp hn => clean v s (h hp) (h hn)

private theorem clean_insert {A : Clause W} {w : W} {s : Bool}
    (clean : Clean A) (absent : (w, !s) ∉ A) : Clean (insert (w, s) A) := by
  intro v b hp hn
  rcases Finset.mem_insert.mp hp with hp | hp <;> rcases Finset.mem_insert.mp hn with hn | hn
  · cases b <;> cases s <;> simp_all
  · cases hp
    exact absent hn
  · have hv : v = w := congrArg Prod.fst hn
    have hs : (!b) = s := congrArg Prod.snd hn
    subst v
    subst s
    exact absent (by simpa using hp)
  · exact clean v b hp hn

/-- Only images without a true constant or a complementary pair need a line. -/
def Live (f : V → Term W) (C : Clause V) : Prop :=
  (∀ l ∈ C, imageLit f l ≠ .inl true) ∧ Clean (imageClause f C)

omit [DecidableEq V] in
private theorem image_mono (f : V → Term W) {A B : Clause V} (h : A ⊆ B) :
    imageClause f A ⊆ imageClause f B :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

private theorem live_insert {f : V → Term W} {l : Literal V} {C : Clause V}
    (noTrue : ∀ q ∈ C, imageLit f q ≠ .inl true)
    (hl : imageLit f l ≠ .inl true) (clean : Clean (imageClause f (insert l C))) :
    Live f (insert l C) := by
  refine ⟨?_, clean⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hl
  · exact noTrue q hq

@[simp]
private theorem image_insert (f : V → Term W) (l : Literal V) (C : Clause V) :
    imageClause f (insert l C) = singletonClause (imageLit f l) ∪ imageClause f C := by
  simp [imageClause, Finset.biUnion_insert]

omit [DecidableEq V] in
private theorem image_card_le (f : V → Term W) (C : Clause V) : (imageClause f C).card ≤ C.card := by
  calc
    _ ≤ ∑ l ∈ C, (singletonClause (imageLit f l)).card := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ C, (1 : ℕ) := Finset.sum_le_sum fun l _ => by
      cases imageLit f l <;> simp [singletonClause]
    _ = C.card := by simp

private def Addition (ρ : List (Clause W)) (T : Clause W) : Prop :=
  T ∈ ρ ∨ ∃ A ∈ ρ, ∃ B ∈ ρ, IsResolvent A B T

private theorem prune_literal {ρ : List (Clause W)} {A B : Clause W} {w : W} (s : Bool)
    (clean : Clean (A ∪ B))
    (left : Clean (insert (w, s) A) →
      ∃ A' ∈ ρ, A' ⊆ insert (w, s) A)
    (right : Clean (insert (w, !s) B) →
      ∃ B' ∈ ρ, B' ⊆ insert (w, !s) B) :
    ∃ T ⊆ A ∪ B, Addition ρ T := by
  have subA : A ⊆ A ∪ B := Finset.subset_union_left
  have subB : B ⊆ A ∪ B := Finset.subset_union_right
  by_cases hp : (w, s) ∈ A ∪ B
  · have incl := Finset.insert_subset_iff.mpr ⟨hp, subA⟩
    obtain ⟨T, hπ, hT⟩ := left (clean_subset incl clean)
    exact ⟨T, hT.trans incl, Or.inl hπ⟩
  by_cases hn : (w, !s) ∈ A ∪ B
  · have incl := Finset.insert_subset_iff.mpr ⟨hn, subB⟩
    obtain ⟨T, hπ, hT⟩ := right (clean_subset incl clean)
    exact ⟨T, hT.trans incl, Or.inl hπ⟩
  obtain ⟨A', hA', hA⟩ := left (clean_insert (clean_subset subA clean) fun h => hn (subA h))
  have hpB : (w, !(!s)) ∉ B := by simpa using fun h => hp (subB h)
  obtain ⟨B', hB', hB⟩ := right (clean_insert (clean_subset subB clean) hpB)
  have dropA : A'.erase (w, s) ⊆ A ∪ B := by
    intro l hl
    obtain ⟨apart, mem⟩ := Finset.mem_erase.mp hl
    exact subA ((Finset.mem_insert.mp (hA mem)).resolve_left apart)
  have dropB : B'.erase (w, !s) ⊆ A ∪ B := by
    intro l hl
    obtain ⟨apart, mem⟩ := Finset.mem_erase.mp hl
    exact subB ((Finset.mem_insert.mp (hB mem)).resolve_left apart)
  by_cases ha : (w, s) ∈ A'
  · by_cases hb : (w, !s) ∈ B'
    · refine ⟨A'.erase (w, s) ∪ B'.erase (w, !s), Finset.union_subset dropA dropB, Or.inr ?_⟩
      cases s
      · exact ⟨B', hB', A', hA', w, hb, ha, Finset.union_comm _ _⟩
      · exact ⟨A', hA', B', hB', w, ha, hb, rfl⟩
    · rw [Finset.erase_eq_of_notMem hb] at dropB
      exact ⟨B', dropB, Or.inl hB'⟩
  · rw [Finset.erase_eq_of_notMem ha] at dropA
    exact ⟨A', dropA, Or.inl hA'⟩

private theorem prune_resolution (f : V → Term W) {C D R : Clause V}
    {ρ : List (Clause W)} (step : IsResolvent C D R) (live : Live f R)
    (left : Live f C → ∃ C' ∈ ρ, C' ⊆ imageClause f C)
    (right : Live f D → ∃ D' ∈ ρ, D' ⊆ imageClause f D) :
    ∃ T ⊆ imageClause f R, Addition ρ T := by
  obtain ⟨v, pos, neg, rfl⟩ := step
  let A := C.erase (v, true)
  let B := D.erase (v, false)
  have eqC : C = insert (v, true) A := (Finset.insert_erase pos).symm
  have eqD : D = insert (v, false) B := (Finset.insert_erase neg).symm
  rw [eqC] at left
  rw [eqD] at right
  have subA : imageClause f A ⊆ imageClause f (A ∪ B) :=
    image_mono f Finset.subset_union_left
  have subB : imageClause f B ⊆ imageClause f (A ∪ B) :=
    image_mono f Finset.subset_union_right
  have fieldA (l) (h : l ∈ A) : imageLit f l ≠ .inl true :=
    live.1 l (Finset.mem_union_left _ h)
  have fieldB (l) (h : l ∈ B) : imageLit f l ≠ .inl true :=
    live.1 l (Finset.mem_union_right _ h)
  cases h : f v with
  | inl b =>
    cases b
    · have ilit : imageLit f (v, true) = .inl false := h
      have eq : imageClause f (insert (v, true) A) = imageClause f A := by
        simp [ilit, singletonClause]
      obtain ⟨T, hm, ht⟩ := left (live_insert fieldA (by simp [ilit])
        (by rw [eq]; exact clean_subset subA live.2))
      exact ⟨T, (eq ▸ ht).trans subA, Or.inl hm⟩
    · have ilit : imageLit f (v, false) = .inl false := by simp [imageLit, h, flipTerm]
      have eq : imageClause f (insert (v, false) B) = imageClause f B := by
        simp [ilit, singletonClause]
      obtain ⟨T, hm, ht⟩ := right (live_insert fieldB (by simp [ilit])
        (by rw [eq]; exact clean_subset subB live.2))
      exact ⟨T, (eq ▸ ht).trans subB, Or.inl hm⟩
  | inr literal =>
    obtain ⟨w, s⟩ := literal
    have ilit : imageLit f (v, false) = .inr (w, !s) := by simp [imageLit, h, flipTerm]
    have eq₁ : imageClause f (insert (v, true) A) = insert (w, s) (imageClause f A) := by
      simp [imageLit, h, singletonClause, Finset.singleton_union]
    have eq₂ : imageClause f (insert (v, false) B) = insert (w, !s) (imageClause f B) := by
      simp [ilit, singletonClause, Finset.singleton_union]
    have eq : imageClause f (A ∪ B) = imageClause f A ∪ imageClause f B := by
      simp [imageClause, Finset.union_biUnion]
    rw [eq]
    exact prune_literal s (eq ▸ live.2)
      (fun hh => by
        obtain ⟨T, hm, inc⟩ := left (live_insert fieldA (by simp [imageLit, h]) (eq₁.symm ▸ hh))
        exact ⟨T, hm, eq₁ ▸ inc⟩)
      (fun hh => by
        obtain ⟨T, hm, inc⟩ := right (live_insert fieldB (by simp [ilit]) (eq₂.symm ▸ hh))
        exact ⟨T, hm, eq₂ ▸ inc⟩)

/-- The CNF consists of the unsatisfied-constant-free, nontautological images. -/
def imageCNF (f : V → Term W) (F : Set (Clause V)) : Set (Clause W) :=
  {D | ∃ C ∈ F, Live f C ∧ imageClause f C = D}

private def Covers (f : V → Term W) (π : List (Clause V)) (ρ : List (Clause W)) : Prop :=
  ∀ C ∈ π, Live f C → ∃ T ∈ ρ, T ⊆ imageClause f C

private def Supported (f : V → Term W) (π : List (Clause V)) (ρ : List (Clause W)) : Prop :=
  ∀ T ∈ ρ, ∃ C ∈ π, T ⊆ imageClause f C

omit [DecidableEq V] in
private theorem extend {f : V → Term W} {F : Set (Clause W)}
    {π : List (Clause V)} {ρ : List (Clause W)} {C : Clause V}
    (trace : IsDerivation F ρ) (covers : Covers f π ρ) (supported : Supported f π ρ)
    (next : Live f C → ∃ T ⊆ imageClause f C, T ∈ F ∨ Addition ρ T) :
    ∃ ρ', IsDerivation F ρ' ∧ ρ'.length ≤ ρ.length + 1 ∧
      Covers f (C :: π) ρ' ∧ Supported f (C :: π) ρ' := by
  classical
  have build {ρ' : List (Clause W)}
      (trace' : IsDerivation F ρ') (budget : ρ'.length ≤ ρ.length + 1)
      (kept : ∀ T ∈ ρ, T ∈ ρ')
      (fresh : ∀ T ∈ ρ', T ∈ ρ ∨ T ⊆ imageClause f C)
      (newCovered : Live f C → ∃ T ∈ ρ', T ⊆ imageClause f C) :
      ∃ σ, IsDerivation F σ ∧ σ.length ≤ ρ.length + 1 ∧
        Covers f (C :: π) σ ∧ Supported f (C :: π) σ := by
    refine ⟨ρ', trace', budget, ?_, ?_⟩
    · intro A mem live
      rcases List.mem_cons.mp mem with rfl | older
      · exact newCovered live
      · obtain ⟨T, old, inc⟩ := covers A older live
        exact ⟨T, kept T old, inc⟩
    · intro T mem
      rcases fresh T mem with old | inc
      · obtain ⟨A, ha, sub⟩ := supported T old
        exact ⟨A, List.mem_cons_of_mem _ ha, sub⟩
      · exact ⟨C, List.mem_cons_self, inc⟩
  by_cases h : Live f C
  · obtain ⟨T, subset, hx⟩ := next h
    have push (trace' : IsDerivation F (T :: ρ)) := by
      apply build trace' (by simp) (fun _ => List.mem_cons_of_mem _)
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | old
        · exact Or.inr subset
        · exact Or.inl old
      · exact fun _ => ⟨T, List.mem_cons_self, subset⟩
    rcases hx with ax | prev | ⟨A, ha, B, hb, step⟩
    · exact push (.ax trace ax)
    · exact build trace (by omega) (fun _ => id) (fun _ => Or.inl) (fun _ => ⟨T, prev, subset⟩)
    · exact push (.res trace ha hb step)
  · exact build trace (by omega) (fun _ => id) (fun _ => Or.inl) (fun live => (h live).elim)

private theorem derivation_projection (f : V → Term W) {F : Set (Clause V)}
    {π : List (Clause V)} (trace : IsDerivation F π) :
    ∃ ρ, IsDerivation (imageCNF f F) ρ ∧ ρ.length ≤ π.length ∧
      Covers f π ρ ∧ Supported f π ρ := by
  induction trace with
  | nil => exact ⟨[], .nil, by simp, by simp [Covers], by simp [Supported]⟩
  | @ax π C _ ax ih =>
    obtain ⟨ρ, valid, budget, covers, supported⟩ := ih
    obtain ⟨ρ', valid', budget', covers', supported'⟩ := extend valid covers supported (fun live =>
      ⟨imageClause f C, Finset.Subset.refl _, Or.inl ⟨C, ax, live, rfl⟩⟩)
    exact ⟨ρ', valid', by simp; omega, covers', supported'⟩
  | @res π C D R _ left right step ih =>
    obtain ⟨ρ, valid, budget, covers, supported⟩ := ih
    obtain ⟨ρ', valid', budget', covers', supported'⟩ := extend valid covers supported (fun live => by
      obtain ⟨T, inc, addable⟩ := prune_resolution f step live (covers C left) (covers D right)
      exact ⟨T, inc, Or.inr addable⟩)
    exact ⟨ρ', valid', by simp; omega, covers', supported'⟩

/-- Noninjective signed substitution, including constants, preserves ordinary
resolution refutations and does not increase their length or width. -/
theorem refutation_projection (f : V → Term W) {F : Set (Clause V)}
    {π : List (Clause V)} (proof : IsRefutation F π) :
    ∃ ρ, IsRefutation (imageCNF f F) ρ ∧ ρ.length ≤ π.length ∧
      ∀ T ∈ ρ, ∃ C ∈ π, T.card ≤ C.card := by
  obtain ⟨ρ, valid, budget, covers, supported⟩ := derivation_projection f proof.1
  have liveEmpty : Live f ∅ := by simp [Live, Clean, imageClause]
  obtain ⟨E, inρ, inc⟩ := covers ∅ proof.2 liveEmpty
  have hE : E = ∅ := by simpa [imageClause] using inc
  refine ⟨ρ, ⟨valid, hE ▸ inρ⟩, budget, ?_⟩
  intro T hT
  obtain ⟨C, inπ, inc⟩ := supported T hT
  exact ⟨C, inπ, (Finset.card_le_card inc).trans (image_card_le f C)⟩

end ResolutionLiteralProjection

#print axioms ResolutionLiteralProjection.refutation_projection
