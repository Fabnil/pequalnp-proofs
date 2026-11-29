import PermanentAssignmentRows

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145 (BoardValid IsActive Triple)
open PEqualNP.ProofComplexity (Satisfies)

/-- The triples whose corresponding Boolean flags are true. -/
def selectedTriples (B : Finset Triple) (b : ↥B → Bool) : Finset Triple :=
  (Finset.univ.filter (fun t => b t = true)).image Subtype.val

theorem selectedTriples_subset (B : Finset Triple) (b : ↥B → Bool) :
    selectedTriples B b ⊆ B := by
  intro t ht
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
  exact r.property

@[simp] theorem mem_selectedTriples (B : Finset Triple) (b : ↥B → Bool) (t : ↥B) :
    t.val ∈ selectedTriples B b ↔ b t = true := by
  rw [selectedTriples, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, eq⟩
    have same : r = t := Subtype.ext eq
    simpa only [same] using (Finset.mem_filter.mp hr).2
  · intro truth
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, truth⟩, rfl⟩

def flagsOfTriples (B W : Finset Triple) (t : ↥B) : Bool := decide (t.val ∈ W)

theorem selectedTriples_flags (B W : Finset Triple) (sub : W ⊆ B) :
    selectedTriples B (flagsOfTriples B W) = W := by
  ext t
  constructor
  · intro hit
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hit
    exact of_decide_eq_true (Finset.mem_filter.mp hr).2
  · intro hit
    let row : ↥B := ⟨t, sub hit⟩
    exact (mem_selectedTriples B (flagsOfTriples B W) row).mpr (decide_eq_true hit)

theorem fullMenu_isActive {n q : ℕ} (i : Fin 3) (j : ℕ) :
    IsActive q (fullMenu n) i j ↔ j < n + q := by
  constructor
  · rintro (⟨a, _, rfl⟩ | ⟨_, upper⟩)
    · exact a.isLt.trans_le (Nat.le_add_right _ _)
    · exact upper
  · intro upper
    by_cases old : j < n
    · exact Or.inl ⟨⟨j, old⟩, Finset.mem_univ _, rfl⟩
    · exact Or.inr ⟨Nat.le_of_not_lt old, upper⟩

private theorem selectedTriples_count (B : Finset Triple) (b : ↥B → Bool) (i : Fin 3) (j : ℕ) :
    (((Finset.univ : Finset ↥B).filter (fun t => t.val i = j)).filter
      (fun t => b t = true)).card =
      (@Finset.filter Triple (fun t => t i = j) (fun _ => Classical.propDecidable _)
        (selectedTriples B b)).card := by
  have same : (@Finset.filter Triple (fun t => t i = j) (fun _ => Classical.propDecidable _)
      (selectedTriples B b)) = (selectedTriples B b).filter (fun t => t i = j) := by
    ext t
    simp only [Finset.mem_filter]
  rw [same]
  unfold selectedTriples
  rw [Finset.filter_image, Finset.card_image_of_injective _ Subtype.val_injective]
  simp only [Finset.filter_filter, and_comm]

/-- On a board whose vertex labels fill `0, ..., n+q-1`, perfect CNF
satisfaction is precisely cover validity for the full menu. -/
theorem perfectCNF_iff_full_cover (B : Finset Triple) (n q : ℕ)
    (vertices : ∀ i j, PerfectCover.incident B (i, j) ↔ j < n + q) (b : ↥B → Bool) :
    Satisfies b (PerfectCover.perfectCNF B) ↔ BoardValid q (fullMenu n) (selectedTriples B b) := by
  classical
  rw [PerfectCover.perfectCNF, boardCNF, satisfies_cover_iff]
  unfold BoardValid
  simp only [Prod.forall, selectedTriples_count, vertices, fullMenu_isActive]
  constructor <;> intro valid i j
  all_goals
    have count := valid i j
    by_cases active : j < n + q <;> simp only [active, ite_true, ite_false] at count ⊢
    all_goals
      convert count using 1
      apply congrArg Finset.card
      ext t
      simp only [Finset.mem_filter]

end PEqualNP.ResolutionCover.SparseAssignment
