import CutWitnessSearch

namespace PEqualNP.ResolutionCover.SliceComparator.TriangularWitnessTail

open CutWitnessSearch (Word value value_lt ofValue ofValue_value)

variable {p : ℕ}

/-- The bit of the trial word at the first differing address. -/
def FirstRise (a b : Word p) : Prop :=
  ∃ j : Fin p, (∀ i : Fin p, i < j → a i = b i) ∧ a j = false ∧ b j = true

private theorem firstRise_cons (a b : Word (p + 1)) :
    FirstRise a b ↔ (a 0 = false ∧ b 0 = true) ∨
      (a 0 = b 0 ∧ FirstRise (Fin.tail a) (Fin.tail b)) := by
  constructor
  · rintro ⟨j, before, low, high⟩
    refine Fin.cases ?_ ?_ j before low high
    · intro _ lo hi
      exact Or.inl ⟨lo, hi⟩
    · intro k earlier lo hi
      refine Or.inr ⟨earlier 0 (Fin.succ_pos k), k, ?_, lo, hi⟩
      intro i older
      exact earlier i.succ (Fin.succ_lt_succ_iff.mpr older)
  · rintro (⟨low, high⟩ | ⟨head, j, before, low, high⟩)
    · exact ⟨0, fun i impossible => (Fin.not_lt_zero i impossible).elim, low, high⟩
    · refine ⟨j.succ, ?_, low, high⟩
      intro i
      refine Fin.cases (fun _ => head) (fun k older => ?_) i
      exact before k (Fin.succ_lt_succ_iff.mp older)

theorem value_lt_iff_firstRise (a b : Word p) : value a < value b ↔ FirstRise a b := by
  induction p with
  | zero => simp [FirstRise, CutWitnessSearch.value]
  | succ p ih =>
    have capA := value_lt (Fin.tail a)
    have capB := value_lt (Fin.tail b)
    have expandA : value a = (if a 0 then 2 ^ p else 0) + value (Fin.tail a) := rfl
    have expandB : value b = (if b 0 then 2 ^ p else 0) + value (Fin.tail b) := rfl
    rw [firstRise_cons, ← ih, expandA, expandB]
    cases a 0 <;> cases b 0 <;> simp <;> omega

abbrev Rules (p : ℕ) := (i : Fin p) → Word i.val → Bool

def predicts (rule : Rules p) (trial : Word p) (i : Fin p) : Bool :=
  rule i (fun j => trial (Fin.castLT j (lt_of_lt_of_le j.isLt (Nat.le_of_lt i.isLt))))

def Checks (rule : Rules p) (trial : Word p) (i : Fin p) : Prop :=
  trial i = predicts rule trial i

private theorem prediction_eq_of_prefix {rule : Rules p} {trial sol : Word p} {j : Fin p}
    (before : ∀ i : Fin p, i < j → trial i = sol i) :
    predicts rule trial j = predicts rule sol j := by
  apply congrArg (rule j)
  funext i
  exact before _ i.isLt

private theorem prefix_eq_of_checks {rule : Rules p} {trial sol : Word p}
    (solution : ∀ i, Checks rule sol i) {j : ℕ}
    (before : ∀ i : Fin p, i.val < j → Checks rule trial i) :
    ∀ i : Fin p, i.val < j → trial i = sol i := by
  have agree (r : ℕ) : ∀ i : Fin p, i.val = r → r < j → trial i = sol i := by
    induction r using Nat.strong_induction_on with
    | ind r earlier =>
      intro i atR inside
      have onPrefix (k : Fin p) (older : k < i) : trial k = sol k := by
        exact earlier k.val (by change k.val < i.val at older; omega) k rfl (by omega)
      exact (before i (by omega)).trans ((prediction_eq_of_prefix onPrefix).trans (solution i).symm)
  intro i less
  exact agree i.val i rfl less

/-- In topological witness order, local consistency of a trial word decides
lexicographic comparison with the solution without evaluating that solution. -/
theorem tail_iff_local_checks (rule : Rules p) (sol trial : Word p)
    (solution : ∀ j, Checks rule sol j) :
    value trial ≤ value sol ↔
      (∀ j, Checks rule trial j) ∨
      ∃ j : Fin p, (∀ i : Fin p, i < j → Checks rule trial i) ∧
        trial j = false ∧ ¬ Checks rule trial j := by
  constructor
  · intro order
    rcases lt_or_eq_of_le order with lt | equal
    · obtain ⟨j, agreeBefore, low, high⟩ := (value_lt_iff_firstRise trial sol).mp lt
      refine Or.inr ⟨j, ?_, low, ?_⟩
      · intro i earlier
        unfold Checks
        rw [agreeBefore i earlier,
          prediction_eq_of_prefix (fun k hk => agreeBefore k (hk.trans earlier))]
        exact solution i
      · intro checkAtJ
        have agrees : trial j = sol j :=
          checkAtJ.trans ((prediction_eq_of_prefix agreeBefore).trans (solution j).symm)
        rw [low, high] at agrees
        cases agrees
    · have same := congrArg (ofValue p) equal
      simp only [ofValue_value] at same
      rw [same]
      exact Or.inl solution
  · rintro (every | ⟨j, before, low, mismatch⟩)
    · have equal : trial = sol := by
        funext i
        exact prefix_eq_of_checks solution (fun j _ => every j) i i.isLt
      rw [equal]
    · have earlier : ∀ i : Fin p, i < j → trial i = sol i :=
        prefix_eq_of_checks solution before
      have high : sol j = true := by
        cases out : sol j
        · exfalso
          apply mismatch
          exact (low.trans out.symm).trans
            ((solution j : sol j = predicts rule sol j).trans (prediction_eq_of_prefix earlier).symm)
        · rfl
      exact ((value_lt_iff_firstRise trial sol).mpr ⟨j, earlier, low, high⟩).le

end PEqualNP.ResolutionCover.SliceComparator.TriangularWitnessTail
