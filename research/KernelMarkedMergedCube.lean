import Mathlib

namespace PEqualNP.Research.KernelMarkedMergedCube

variable {E R : Type*} [AddCommGroup E] [CommSemiring R]

noncomputable def kernelMarker (K : AddSubgroup E) (x : E) : R := by
  classical
  exact if x ∈ K then 1 else 0

/-- The product of two slices translated by a point in the kernel keeps a single marker. -/
theorem markedTranslationProduct (K : AddSubgroup E) (H : E → R)
    {z : E} (hz : z ∈ K) (x : E) :
    (H x * kernelMarker K x) * (H (x + z) * kernelMarker K (x + z)) =
      (H x * H (x + z)) * kernelMarker K x := by
  classical
  have ht : x + z ∈ K ↔ x ∈ K := by
    constructor
    · intro hxz
      simpa using K.sub_mem hxz hz
    · intro hx
      exact K.add_mem hx hz
  by_cases hx : x ∈ K <;> simp [kernelMarker, ht, hx]

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

def blockPoint (S : Finset α) : α → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

theorem blockPoint_union {S T : Finset α} (h : Disjoint S T) :
    blockPoint (S ∪ T) = blockPoint S + blockPoint T := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · exact False.elim (Finset.disjoint_left.mp h hS hT)
  · simp [blockPoint, hS, hT]
  · simp [blockPoint, hS, hT]
  · simp [blockPoint, hS, hT]

def MergedZero (J : Type*) [DecidableEq J] (U : Finset α)
    (f : (α → ZMod 2) → R) : Prop :=
  ∀ B : J → Finset α,
    (∀ i, (B i).Nonempty) →
    (∀ i, B i ⊆ U) →
    (∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j)) →
    ∃ S : Finset J, f (blockPoint (S.biUnion B)) = 0

/-- Adding one block to a cube transfers a zero to the two-slice product on the smaller cube. -/
theorem mergedZero_translationProduct {U T : Finset α} {f : (α → ZMod 2) → R}
    (h : MergedZero (Option ι) (T ∪ U) f)
    (hT : T.Nonempty) (hdisj : Disjoint T U) :
    MergedZero ι U (fun x => f x * f (x + blockPoint T)) := by
  classical
  intro B hB hBU hpair
  let C : Option ι → Finset α := fun i => i.elim T B
  have hC : ∀ i, (C i).Nonempty := by
    intro i
    cases i with
    | none => exact hT
    | some j => exact hB j
  have hCU : ∀ i, C i ⊆ T ∪ U := by
    intro i
    cases i with
    | none => exact Finset.subset_union_left
    | some j => exact (hBU j).trans Finset.subset_union_right
  have hCpair : ∀ ⦃i j⦄, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    cases i with
    | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j => exact hdisj.mono_right (hBU j)
    | some i =>
        cases j with
        | none => exact hdisj.symm.mono_left (hBU i)
        | some j => exact hpair (fun h => hij (congrArg some h))
  obtain ⟨S, hS⟩ := h C hC hCU hCpair
  let S' : Finset ι := Finset.univ.filter (fun i => some i ∈ S)
  have hpart : S.biUnion C = (if none ∈ S then T else ∅) ∪ (S'.biUnion B) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨j, hj, hij⟩
      cases j with
      | none =>
          exact Or.inl (by simpa [hj, C] using hij)
      | some j =>
          exact Or.inr ⟨j, by simp [S', hj], hij⟩
    · rintro (hi | ⟨j, hj, hij⟩)
      · by_cases hn : none ∈ S
        · exact ⟨none, hn, by simpa [hn, C] using hi⟩
        · simp [hn] at hi
      · exact ⟨some j, by simpa [S'] using hj, hij⟩
  have hS'U : S'.biUnion B ⊆ U := by
    intro i hi
    obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
    exact hBU j hij
  refine ⟨S', ?_⟩
  by_cases hn : none ∈ S
  · have heq : S.biUnion C = S'.biUnion B ∪ T := by
      simpa [hn, Finset.union_comm] using hpart
    rw [heq, blockPoint_union (hdisj.symm.mono_left hS'U)] at hS
    simp [hS]
  · have heq : S.biUnion C = S'.biUnion B := by
      simpa [hn] using hpart
    rw [heq] at hS
    simp [hS]

#print axioms markedTranslationProduct
#print axioms mergedZero_translationProduct

end PEqualNP.Research.KernelMarkedMergedCube

