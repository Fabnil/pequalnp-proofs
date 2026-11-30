import BlockMaxAffineCircuit
import OptimizerSum

namespace PEqualNP.ResolutionCover.ExplicitReal

open RationalSimulation (DescriptionBound)
open scoped BigOperators

variable {U V : Type} {s t : ℕ}

/-- Renaming raw input coordinates leaves every affine row unchanged. -/
theorem unit_renameInputs {C : Circuit U s} (unit : UnitMaxAffine C) (inputAt : U → V) :
    UnitMaxAffine (C.renameInputs inputAt) := by
  intro i
  have shape := unit i
  simp only [Circuit.renameInputs]
  cases form : C.gates i with
  | input _ | maximum _ _ => trivial
  | affine _ _ =>
    rw [form] at shape
    exact shape
  | clamp _ | minimum _ _ | neg _ => simp only [form, Gate.IsUnitMaxAffine] at shape

/-- The splice shifts right-hand references and adds a unit affine row. -/
theorem unit_add {P : Circuit V s} {Q : Circuit V t}
    (left : UnitMaxAffine P) (right : UnitMaxAffine Q) : UnitMaxAffine (P.add Q) := by
  intro i
  refine Fin.addCases (motive := fun j => ((P.add Q).gates j).IsUnitMaxAffine) ?_ ?_ i
  · intro j
    refine Fin.addCases (motive := fun k => ((P.add Q).gates (k.castAdd 1)).IsUnitMaxAffine)
      ?_ ?_ j
    · intro k
      simpa only [Circuit.add, Fin.addCases_left] using left k
    · intro k
      have shape := right k
      simp only [Circuit.add, Fin.addCases_left, Fin.addCases_right]
      cases form : Q.gates k with
      | input _ | maximum _ _ => trivial
      | affine bias refs =>
        rw [form] at shape
        obtain ⟨zero,cap,coeff⟩ := shape
        refine ⟨zero,by simpa only [List.length_map] using cap,?_⟩
        intro r mem
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
        exact coeff u hu
      | clamp _ | minimum _ _ | neg _ => simp only [form, Gate.IsUnitMaxAffine] at shape
  · intro j
    have zero : j=0 := Subsingleton.elim _ _
    subst j
    simp [Circuit.add, Gate.IsUnitMaxAffine, unitWeight]

private theorem exists_unit_fin_sum {n : ℕ} (budget : Fin n → ℕ)
    (f : Fin n → (V → ℝ) → ℝ)
    (parts : ∀ i, ∃ (r : ℕ) (C : Circuit V r), UnitMaxAffine C ∧
      DescriptionBound C (budget i) ∧ ∀ w, eval C w C.output = f i w) :
    ∃ (r : ℕ) (C : Circuit V r), UnitMaxAffine C ∧
      DescriptionBound C (1 + ∑ i, (budget i+3)) ∧
      ∀ w, eval C w C.output = ∑ i, f i w := by
  induction n with
  | zero =>
    let C : Circuit V 1 := ⟨fun _ => .affine 0 [], 0⟩
    refine ⟨1,C,?_,?_,?_⟩
    · intro i
      simp [C, Gate.IsUnitMaxAffine]
    · have cost : (1 + ∑ i : Fin 0, (budget i+3)) = 1 := by simp
      rw [cost]
      constructor
      · rfl
      · simp [Circuit.readCount, C, Gate.readCount]
      · simp [Circuit.parameters, C, Gate.parameters]
      · intro a member
        have zero : a=0 := by simpa [Circuit.parameters, C, Gate.parameters] using member
        subst a
        decide
    · intro w
      rw [eval]
      simp [C]
  | succ n ih =>
    obtain ⟨r,P,unitP,descP,runP⟩ := parts 0
    obtain ⟨l,Q,unitQ,descQ,runQ⟩ := ih (fun i => budget i.succ)
      (fun i => f i.succ) (fun i => parts i.succ)
    refine ⟨r+l+1,P.add Q,unit_add unitP unitQ,?_,?_⟩
    · have cost : budget 0 + (1 + ∑ i : Fin n, (budget i.succ+3)) + 3 =
          1 + ∑ i, (budget i+3) := by
        rw [Fin.sum_univ_succ]
        omega
      rw [←cost]
      exact DescriptionBound.add_circuits descP descQ
    · intro w
      rw [Fin.sum_univ_succ, Circuit.eval_add, runP w, runQ w]

/-- Assemble a finite family with separate description budgets. -/
theorem exists_unit_circuit_sum {I : Type} [Fintype I] (budget : I → ℕ)
    (f : I → (V → ℝ) → ℝ)
    (parts : ∀ i, ∃ (r : ℕ) (C : Circuit V r), UnitMaxAffine C ∧
      DescriptionBound C (budget i) ∧ ∀ w, eval C w C.output = f i w) :
    ∃ (r : ℕ) (C : Circuit V r), UnitMaxAffine C ∧
      DescriptionBound C (1 + ∑ i, (budget i+3)) ∧
      ∀ w, eval C w C.output = ∑ i, f i w := by
  classical
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  obtain ⟨r,C,unit,desc,run⟩ := exists_unit_fin_sum (fun i => budget (e i))
    (fun i => f (e i)) (fun i => parts (e i))
  have cost : (∑ i, (budget (e i)+3)) = ∑ i, (budget i+3) :=
    e.sum_comp (fun i => budget i+3)
  rw [cost] at desc
  refine ⟨r,C,unit,desc,?_⟩
  intro w
  exact (run w).trans (e.sum_comp (fun i => f i w))

end PEqualNP.ResolutionCover.ExplicitReal
