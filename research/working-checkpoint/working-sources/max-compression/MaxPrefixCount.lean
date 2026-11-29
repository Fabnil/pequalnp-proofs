import MonotoneRealBinaryMatching

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

variable {V : Type} {s : ℕ}

def prefixMaxCount (C : Circuit V s) (j : ℕ) : ℕ :=
  (C.maximumGates.filter (fun g => g.val < j)).card

theorem prefixMaxCount_zero (C : Circuit V s) : prefixMaxCount C 0 = 0 := by
  simp [prefixMaxCount]

theorem prefixMaxCount_full (C : Circuit V s) : prefixMaxCount C s = C.maximumGates.card := by
  unfold prefixMaxCount
  exact congrArg Finset.card (Finset.filter_true_of_mem fun g _ => g.isLt)

theorem prefixMaxCount_step (C : Circuit V s) (g : Fin s) :
    prefixMaxCount C (g.val+1) =
      prefixMaxCount C g.val + (if g ∈ C.maximumGates then 1 else 0) := by
  let previous := C.maximumGates.filter (fun x => x.val < g.val)
  let next := C.maximumGates.filter (fun x => x.val < g.val+1)
  have added (x : Fin s) : x ∈ next ↔ x ∈ previous ∨ (x = g ∧ g ∈ C.maximumGates) := by
    simp only [previous, next, Finset.mem_filter]
    constructor
    · rintro ⟨hx, order⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ order) with earlier | equal
      · exact Or.inl ⟨hx, earlier⟩
      · have same : x = g := Fin.ext equal
        cases same
        exact Or.inr ⟨rfl, hx⟩
    · rintro (⟨hx, earlier⟩ | ⟨rfl, hg⟩)
      · exact ⟨hx, earlier.trans (Nat.lt_succ_self _)⟩
      · exact ⟨hg, Nat.lt_succ_self _⟩
  change next.card = previous.card + _
  by_cases present : g ∈ C.maximumGates
  · have same : next = insert g previous := by
      ext x
      rw [added, Finset.mem_insert]
      tauto
    have new : g ∉ previous := by simp [previous]
    rw [same, Finset.card_insert_of_notMem new, ite_eq_left present]
  · have same : next = previous := by
      ext x
      rw [added]
      simp [present]
    rw [same, ite_eq_right present, Nat.add_zero]

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.MonotoneReal

noncomputable def inputNode (V : Type) [Fintype V] (i : V) : Fin (Fintype.card V+1) :=
  (Fintype.equivFin V i).castSucc

variable {V : Type} [Fintype V]

/-- The input coordinates precede the shared zero, which is the circuit's output. -/
noncomputable def inputAndZero : Circuit V (Fintype.card V+1) where
  gates := Fin.lastCases (motive := fun g => Gate V g.val) (.constant 0)
    (fun i => .input ((Fintype.equivFin V).symm i))
  output := Fin.last (Fintype.card V)

theorem eval_inputAndZero (w : V → ℝ) (i : V) :
    (inputAndZero (V := V)).eval w (inputNode V i) = w i := by
  have gate : (inputAndZero (V := V)).gates (inputNode V i) = .input i := by
    simp [inputAndZero, inputNode]
  rw [Circuit.eval_step, gate]

end PEqualNP.ResolutionCover.MonotoneReal
