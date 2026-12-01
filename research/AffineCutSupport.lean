import AffineLayerCut

namespace PEqualNP.ResolutionCover.SliceComparator.AffineParityCut

open scoped BigOperators

variable {I : Type} [Fintype I] {m L : ℕ}

namespace Blocks

variable (A : Blocks I m L)

abbrev Interfaces (m L : ℕ) := Fin (L+1) → Finset (Fin m)

/-- A forgotten coordinate has one copy for the incoming block and one for
the outgoing block. Visible coordinates always use the first copy. -/
def copySide (visible : Interfaces m L) (e : ℕ) (v : Variables m L) : Bool :=
  if v.2 ∈ visible v.1 then false else decide (v.1.val < e)

def splitCoeff (visible : Interfaces m L) (r : I) (v : Variables m L × Bool) : F₂ :=
  if copySide visible (A.event r).val v.1 = v.2 then A.coeff r v.1 else 0

def splitVal (visible : Interfaces m L) (x : Variables m L × Bool → F₂)
    (e : ℕ) (v : Variables m L) : F₂ :=
  x (v, copySide visible e v)

omit [Fintype I] in
theorem dot_splitCoeff (visible : Interfaces m L) (r : I) (x : Variables m L × Bool → F₂) :
    dot (A.splitCoeff visible r) x =
      dot (A.coeff r) (splitVal visible x (A.event r).val) := by
  rw [dot, Fintype.sum_prod_type, dot]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.sum_bool]
  cases side : copySide visible (A.event r).val v <;> simp [splitCoeff,splitVal,side]

omit [Fintype I] in
theorem forget_fullPath_of_split {visible : Interfaces m L} {x : Variables m L × Bool → F₂}
    (solution : ∀ r, dot (A.splitCoeff visible r) x = A.rhs r) :
    (CutInterfaceAbstraction.forget A.graph visible).HasFullPath := by
  let z := splitVal visible x
  let representative : Fin (L+1) → LayeredWord m := word (fun v => x (v,false))
  have checks (e : ℕ) : A.Checks e (z e) := by
    intro r event
    simpa only [A.dot_splitCoeff visible r x, event, z] using solution r
  have agree (e : ℕ) (i : Fin (L+1)) :
      CutInterfaceAbstraction.Agree (visible i) (word (z e) i) (representative i) := by
    intro j member
    simp [word,z,representative,splitVal,copySide,member]
  refine ⟨representative, ⟨?_,?_,?_⟩⟩
  · apply (CutInterfaceAbstraction.forget_start A.graph visible _).mpr
    refine ⟨word (z 0) 0,?_,agree 0 0⟩
    exact (A.accepts_iff _).mpr ((A.checks_start).mpr (checks 0))
  · apply (CutInterfaceAbstraction.forget_finish A.graph visible _).mpr
    refine ⟨word (z (L+1)) (Fin.last L),?_,agree (L+1) (Fin.last L)⟩
    exact (A.finishes_iff _).mpr ((A.checks_finish).mpr (checks (L+1)))
  · intro i
    apply (CutInterfaceAbstraction.forget_edge A.graph visible i _ _).mpr
    let e := i.val+1
    refine ⟨word (z e) i.castSucc, word (z e) i.succ, ?_, agree e i.castSucc, agree e i.succ⟩
    exact (A.edge_iff i _ _).mpr ((A.checks_edge i).mpr (checks e))

private theorem combine_split_zero {visible : Interfaces m L} {u : I → F₂}
    (cancel : ∀ v, (∑ r, u r * A.splitCoeff visible r v) = 0) :
    ∀ v, A.combineCoeff u v = 0 := by
  intro v
  calc
    A.combineCoeff u v =
        (∑ r, u r * A.splitCoeff visible r (v,false)) +
        (∑ r, u r * A.splitCoeff visible r (v,true)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      cases h : copySide visible (A.event r).val v <;> simp [splitCoeff,h]
    _ = 0 := by rw [cancel (v,false), cancel (v,true), add_zero]

private theorem split_off_support {visible : Interfaces m L} {u : I → F₂}
    (cancel : ∀ v, (∑ r, u r * A.splitCoeff visible r v) = 0)
    (i : Fin (L+1)) (j : Fin m) (outside : j ∉ visible i) :
    A.layerCoeff u i j = 0 := by
  rw [← cancel ((i,j),false)]
  apply Finset.sum_congr rfl
  intro r _
  by_cases e : (A.event r).val ≤ i.val
  · simp [prefixWeight,splitCoeff,copySide,outside,e,not_lt_of_ge e]
  · simp [prefixWeight,splitCoeff,copySide,outside,e,lt_of_not_ge e]

theorem supported_cut_of_coeff {visible : Interfaces m L} {u : I → F₂}
    (zero : ∀ i j, j ∉ visible i → A.layerCoeff u i j = 0) :
    CutInterfaceAbstraction.Supported visible (A.cut u) := by
  intro i x y eq
  have value : dot (A.layerCoeff u i) (bit ∘ x) = dot (A.layerCoeff u i) (bit ∘ y) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases inside : j ∈ visible i
    · exact congrArg (fun b => A.layerCoeff u i j * bit b) (eq j inside)
    · rw [zero i j inside]
      simp
  simp only [cut,value]

/-- An arbitrary coherent cut with prescribed input supports can be replaced
by parity tests using a subset of those same coordinates at every layer. -/
theorem exists_inconsistent_with_support {visible : Interfaces m L}
    {c : Fin (L+1) → LayeredWord m → Bool}
    (valid : LayeredGraphCut A.graph c) (support : CutInterfaceAbstraction.Supported visible c) :
    ∃ u, A.Inconsistent u ∧ ∀ i j, j ∉ visible i → A.layerCoeff u i j = 0 := by
  have safe := (CutInterfaceAbstraction.cut_of_supported A.graph visible valid support).no_fullPath
  obtain ⟨u, cancel, rhs⟩ := (no_solution_iff (A.splitCoeff visible) A.rhs).mp (by
    rintro ⟨x,solution⟩
    exact safe (A.forget_fullPath_of_split solution))
  exact ⟨u, ⟨A.combine_split_zero cancel,rhs⟩, A.split_off_support cancel⟩

theorem exists_supported_cut_iff_certificate (visible : Interfaces m L) :
    (∃ c, LayeredGraphCut A.graph c ∧ CutInterfaceAbstraction.Supported visible c) ↔
      ∃ u, A.Inconsistent u ∧ ∀ i j, j ∉ visible i → A.layerCoeff u i j = 0 := by
  constructor
  · rintro ⟨c, valid, support⟩
    exact A.exists_inconsistent_with_support valid support
  · rintro ⟨u, cert, zero⟩
    exact ⟨A.cut u, A.cut_valid cert, A.supported_cut_of_coeff zero⟩

end Blocks
end PEqualNP.ResolutionCover.SliceComparator.AffineParityCut
