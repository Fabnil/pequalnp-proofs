import PathProductAssignment

namespace PEqualNP.ResolutionCover.PathScale

variable {V : Type} {s : ℕ} {gates : Finset (Fin s)}

private noncomputable def directProduct (c : ℝ) : Finset ℝ :=
  if 0 < c then {c} else ∅

private noncomputable def extendProducts (c : ℝ) (P : Finset ℝ) : Finset ℝ :=
  if 0 < c then P.image (fun q => c * q) else ∅

private theorem mem_directProduct (c p : ℝ) :
    p ∈ directProduct c ↔ 0 < c ∧ p = c := by
  by_cases hc : 0 < c <;> simp [directProduct, hc]

private theorem mem_extendProducts (c : ℝ) (P : Finset ℝ) (p : ℝ) :
    p ∈ extendProducts c P ↔ 0 < c ∧ ∃ q ∈ P, c * q = p := by
  by_cases hc : 0 < c <;> simp [extendProducts, hc]

/-- All products along positive dependency paths from `h` to the output.
The two operand coefficients are separate choices when a path enters a minimum. -/
noncomputable def Diagram.pathProducts (D : Diagram V gates) (h : ↥gates) : Finset ℝ :=
  directProduct (D.output.prior h) ∪
    (Finset.univ : Finset ↥gates).biUnion (fun g =>
      if _later : h.val.val < g.val.val then
        let P := D.pathProducts g
        extendProducts ((D.left g).prior h) P ∪ extendProducts ((D.right g).prior h) P
      else ∅)
termination_by s - h.val.val
decreasing_by
  have := g.val.isLt
  omega

theorem Diagram.mem_pathProducts (D : Diagram V gates) (h : ↥gates) (p : ℝ) :
    p ∈ D.pathProducts h ↔
      (0 < D.output.prior h ∧ p = D.output.prior h) ∨
      ∃ g : ↥gates, h.val.val < g.val.val ∧
        ((0 < (D.left g).prior h ∧ ∃ q ∈ D.pathProducts g, (D.left g).prior h * q = p) ∨
         (0 < (D.right g).prior h ∧ ∃ q ∈ D.pathProducts g, (D.right g).prior h * q = p)) := by
  rw [pathProducts, Finset.mem_union, mem_directProduct]
  apply or_congr Iff.rfl
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine exists_congr fun g => ?_
  by_cases later : h.val.val < g.val.val <;> simp [later, mem_extendProducts]

theorem Diagram.pathProducts_positive (D : Diagram V gates) (h : ↥gates) {p : ℝ}
    (hp : p ∈ D.pathProducts h) : 0 < p := by
  rcases (D.mem_pathProducts h p).mp hp with ⟨positive, rfl⟩ | ⟨g, later, link⟩
  · exact positive
  · rcases link with ⟨weight, q, member, rfl⟩ | ⟨weight, q, member, rfl⟩
    · exact mul_pos weight (D.pathProducts_positive g member)
    · exact mul_pos weight (D.pathProducts_positive g member)
termination_by s - h.val.val
decreasing_by all_goals
  have := g.val.isLt
  omega

end PEqualNP.ResolutionCover.PathScale
