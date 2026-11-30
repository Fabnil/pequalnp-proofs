import UnambiguousSparseCover

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.SparseTriples

variable {v m : ℕ} {len : Fin m → ℕ}

/-- One additional clause of width one, at the last index. -/
def appendUnitLengths (len : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  Fin.lastCases 1 len

@[simp] theorem appendUnitLengths_castSucc (len : Fin m → ℕ) (h : Fin m) :
    appendUnitLengths len h.castSucc = len h := by
  simp [appendUnitLengths]

@[simp] theorem appendUnitLengths_last (len : Fin m → ℕ) :
    appendUnitLengths len (Fin.last m) = 1 := by
  simp [appendUnitLengths]

def appendUnit (F : Formula v m len) (i : Fin v) (desired : Bool) :
    Formula v (m + 1) (appendUnitLengths len) :=
  Fin.lastCases (motive := fun h => Fin (appendUnitLengths len h) → Fin v × Bool)
    (fun _ => (i, desired)) (fun h j => F h (Fin.cast (appendUnitLengths_castSucc len h) j))

@[simp] theorem appendUnit_castSucc (F : Formula v m len) (i : Fin v) (desired : Bool)
    (h : Fin m) (j : Fin (appendUnitLengths len h.castSucc)) :
    appendUnit F i desired h.castSucc j = F h (Fin.cast (appendUnitLengths_castSucc len h) j) := by
  simp [appendUnit]

@[simp] theorem appendUnit_last (F : Formula v m len) (i : Fin v) (desired : Bool)
    (j : Fin (appendUnitLengths len (Fin.last m))) :
    appendUnit F i desired (Fin.last m) j = (i, desired) := by
  simp [appendUnit]

theorem satisfies_appendUnit_iff (U : Finset (Fin v)) (F : Formula v m len)
    (i : Fin v) (desired : Bool) (X Y : Fin v → Bool) :
    Satisfies U (appendUnit F i desired) X Y ↔ Satisfies U F X Y ∧ Y i = desired := by
  constructor
  · intro sat
    refine ⟨⟨sat.1, fun h => ?_⟩, ?_⟩
    · obtain ⟨j, hj⟩ := sat.2 h.castSucc
      exact ⟨Fin.cast (appendUnitLengths_castSucc len h) j,
        by simpa only [appendUnit_castSucc] using hj⟩
    · obtain ⟨j, hj⟩ := sat.2 (Fin.last m)
      simpa only [appendUnit_last] using hj
  · rintro ⟨sat, accept⟩
    refine ⟨sat.1, fun h => Fin.lastCases ?_ (fun j => ?_) h⟩
    · exact ⟨Fin.cast (appendUnitLengths_last len).symm 0,
        by simpa only [appendUnit_last] using accept⟩
    · obtain ⟨a, ha⟩ := sat.2 j
      exact ⟨Fin.cast (appendUnitLengths_castSucc len j).symm a,
        by simpa only [appendUnit_castSucc, Fin.cast_cast, Fin.cast_eq_self] using ha⟩

theorem occurrences_appendUnitLengths (len : Fin m → ℕ) :
    occurrences (appendUnitLengths len) = occurrences len + 1 := by
  unfold occurrences
  rw [Fin.sum_univ_castSucc]
  simp only [appendUnitLengths_castSucc, appendUnitLengths_last]

def prefixAcceptFormula (n : ℕ) (tag : Fin (n + 1)) :
    Formula (PrefixExample.variableCount n) (PrefixExample.clauses n + 1)
      (appendUnitLengths (PrefixExample.lengths n)) :=
  appendUnit (PrefixExample.formula n) (PrefixExample.raw tag) true

noncomputable def prefixAcceptBoard (n : ℕ) (tag : Fin (n + 1)) :=
  Board (PrefixExample.pins n) (prefixAcceptFormula n tag)

noncomputable def prefixAcceptVerifier (n : ℕ) (tag : Fin (n + 1))
    (X : Fin (PrefixExample.variableCount n) → Bool)
    (word : Fin (prefixAcceptBoard n tag).card → Bool) : Bool :=
  sparseCoverVerifier (PrefixExample.pins n) (prefixAcceptFormula n tag) X word

theorem satisfies_prefixAccept_iff (n : ℕ) (tag : Fin (n + 1))
    (X Y : Fin (PrefixExample.variableCount n) → Bool) :
    Satisfies (PrefixExample.pins n) (prefixAcceptFormula n tag) X Y ↔
      X (PrefixExample.raw tag) = true ∧ Y = PrefixExample.selector X := by
  rw [prefixAcceptFormula, satisfies_appendUnit_iff]
  constructor
  · rintro ⟨sat, accept⟩
    refine ⟨?_, PrefixExample.selector_unique X Y sat⟩
    rwa [← ((PrefixExample.satisfies_iff X Y).mp sat).1 tag]
  · rintro ⟨accept, rfl⟩
    exact ⟨PrefixExample.selector_satisfies X, by simpa only [PrefixExample.selector_raw] using accept⟩

theorem prefixAcceptVerifier_exists_iff (n : ℕ) (tag : Fin (n + 1))
    (X : Fin (PrefixExample.variableCount n) → Bool) :
    (∃ word, prefixAcceptVerifier n tag X word = true) ↔ X (PrefixExample.raw tag) = true := by
  change (∃ word : Fin (Board (PrefixExample.pins n) (prefixAcceptFormula n tag)).card → Bool,
    sparseCoverVerifier (PrefixExample.pins n) (prefixAcceptFormula n tag) X word = true) ↔ _
  rw [sparseCoverVerifier_exists_iff]
  simp only [satisfies_prefixAccept_iff]
  exact ⟨fun ⟨_, accept, _⟩ => accept, fun accept => ⟨_, accept, rfl⟩⟩

theorem prefixAcceptVerifier_existsUnique_iff (n : ℕ) (tag : Fin (n + 1))
    (X : Fin (PrefixExample.variableCount n) → Bool) :
    (∃! word, prefixAcceptVerifier n tag X word = true) ↔ X (PrefixExample.raw tag) = true := by
  change (∃! word : Fin (Board (PrefixExample.pins n) (prefixAcceptFormula n tag)).card → Bool,
    sparseCoverVerifier (PrefixExample.pins n) (prefixAcceptFormula n tag) X word = true) ↔ _
  rw [sparseCoverVerifier_existsUnique_iff]
  simp only [satisfies_prefixAccept_iff]
  exact ⟨fun ⟨_, ⟨accept, _⟩, _⟩ => accept,
    fun accept => ⟨_, ⟨accept, rfl⟩, fun _ sat => sat.2⟩⟩

theorem prefixAcceptVerifier_no_witness (n : ℕ) (tag : Fin (n + 1))
    (X : Fin (PrefixExample.variableCount n) → Bool) (reject : X (PrefixExample.raw tag) = false) :
    ∀ word, prefixAcceptVerifier n tag X word = false := by
  intro word
  apply Bool.eq_false_of_not_eq_true
  intro accept
  have selected := (prefixAcceptVerifier_exists_iff n tag X).mp ⟨word, accept⟩
  simp [reject] at selected

theorem prefixAcceptBoard_card_le (n : ℕ) (tag : Fin (n + 1)) :
    (prefixAcceptBoard n tag).card ≤ 54 * n + 42 := by
  unfold prefixAcceptBoard
  refine (board_card (PrefixExample.pins n) (prefixAcceptFormula n tag)).trans ?_
  rw [slots, occurrences_appendUnitLengths, PrefixExample.occurrences_eq]
  unfold PrefixExample.variableCount
  omega

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
