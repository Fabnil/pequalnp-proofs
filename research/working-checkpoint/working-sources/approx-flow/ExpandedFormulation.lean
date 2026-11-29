import DistanceBase

namespace PEqualNP.ResolutionCover.Polytope

open scoped BigOperators

variable {V : Type}

/-- The points within the given distance of a point of `P`. -/
noncomputable def l1Expansion [Fintype V] (P : Set (V → ℝ)) (d : ℝ) : Set (V → ℝ) :=
  {x | ∃ y ∈ P, l1Distance x y ≤ d}

-- Reindex a finite family of variables and inequalities by `Fin`.
private noncomputable def reindexExpandedFormulation
    {I W : Type} [Fintype I] [Fintype W] {m : ℕ} {P : Set (V → ℝ)}
    (ineq : I → (W → ℝ) →ᵃ[ℝ] ℝ) (eqs : Fin m → (W → ℝ) →ᵃ[ℝ] ℝ)
    (project : (W → ℝ) →ᵃ[ℝ] (V → ℝ))
    (same : project '' {z | (∀ i, ineq i z ≤ 0) ∧ ∀ j, eqs j z = 0} = P) :
    LinearFormulation P (Fintype.card I) := by
  let wires := Fintype.equivFin W
  let inequalities := Fintype.equivFin I
  let read := (readCoordinates wires).toAffineMap
  let le := fun i => (ineq (inequalities.symm i)).comp read
  let eq := fun j => (eqs j).comp read
  have constraints (x : Fin (Fintype.card W) → ℝ) :
      (∀ i, le i x ≤ 0) ∧ (∀ j, eq j x = 0) ↔
        (∀ i, ineq i (read x) ≤ 0) ∧ ∀ j, eqs j (read x) = 0 := by
    constructor
    · rintro ⟨le', eq'⟩
      exact ⟨fun i => by simpa [le] using le' (inequalities i), eq'⟩
    · rintro ⟨le', eq'⟩
      exact ⟨fun i => le' (inequalities.symm i), eq'⟩
  refine { dimension := Fintype.card W, equations := m,
           le := le, eq := eq, projection := project.comp read, projects := ?_ }
  rw [← same]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨read x, (constraints x).mp hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    let x : Fin (Fintype.card W) → ℝ := fun w => z (wires.symm w)
    have decoded : read x = z := by
      funext w
      change z (wires.symm (wires w)) = z w
      rw [Equiv.symm_apply_apply]
    refine ⟨x, (constraints x).mpr (by simpa only [decoded, Set.mem_ofPred_eq] using hz), ?_⟩
    change project (read x) = project z
    rw [decoded]

/-- Bound absolute errors by auxiliary coordinates and charge one inequality for their sum. -/
noncomputable def LinearFormulation.l1Expansion [Fintype V] {P : Set (V → ℝ)} {r : ℕ}
    (E : LinearFormulation P r) (d : ℝ) :
    LinearFormulation (Polytope.l1Expansion P d) (r+2*Fintype.card V+1) := by
  classical
  let W := Fin E.dimension ⊕ (V ⊕ V)
  let I := Fin r ⊕ ((V × Fin 2) ⊕ Unit)
  let old : (W → ℝ) →ₗ[ℝ] (Fin E.dimension → ℝ) := readCoordinates Sum.inl
  let err (i : V) : (W → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inr (Sum.inl i))
  let lim (i : V) : (W → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inr (Sum.inr i))
  let ineq : I → (W → ℝ) →ᵃ[ℝ] ℝ
    | .inl i => (E.le i).comp old.toAffineMap
    | .inr (.inl (i, b)) => (if b = 0 then -err i - lim i else err i - lim i).toAffineMap
    | .inr (.inr _) => (∑ i : V, lim i).toAffineMap - AffineMap.const ℝ (W → ℝ) d
  let eqs (j : Fin E.equations) : (W → ℝ) →ᵃ[ℝ] ℝ := (E.eq j).comp old.toAffineMap
  let error : (W → ℝ) →ₗ[ℝ] (V → ℝ) := readCoordinates (fun i => Sum.inr (Sum.inl i))
  let project := E.projection.comp old.toAffineMap + error.toAffineMap
  have projected (z : W → ℝ) (i : V) :
      project z i = E.projection (old z) i + z (Sum.inr (Sum.inl i)) := rfl
  have exactImage :
      project '' {z | (∀ i, ineq i z ≤ 0) ∧ ∀ j, eqs j z = 0} = Polytope.l1Expansion P d := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hEq⟩, rfl⟩
      have hy : E.projection (old z) ∈ P := by
        have h : E.projection (old z) ∈ E.projection ''
            {y | (∀ i, E.le i y ≤ 0) ∧ ∀ j, E.eq j y = 0} :=
          ⟨old z, ⟨fun i => hz (.inl i), hEq⟩, rfl⟩
        simpa only [E.projects] using h
      refine ⟨E.projection (old z), hy, ?_⟩
      have charge : (∑ i : V, z (Sum.inr (Sum.inr i))) ≤ d := by
        simpa [ineq, lim, sub_nonpos] using hz (.inr (.inr ()))
      unfold l1Distance
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) charge
      rw [projected, add_sub_cancel_left]
      have hneg : -z (Sum.inr (Sum.inl i)) ≤ z (Sum.inr (Sum.inr i)) := by
        simpa [ineq, err, lim, sub_nonpos] using hz (.inr (.inl (i, 0)))
      have hpos : z (Sum.inr (Sum.inl i)) ≤ z (Sum.inr (Sum.inr i)) := by
        simpa [ineq, err, lim, sub_nonpos] using hz (.inr (.inl (i, 1)))
      exact abs_le.mpr ⟨by linarith only [hneg], hpos⟩
    · rintro ⟨y, hy, hdist⟩
      have h : y ∈ E.projection '' {z | (∀ i, E.le i z ≤ 0) ∧ ∀ j, E.eq j z = 0} := by
        simpa only [E.projects] using hy
      obtain ⟨u, hu, hProject⟩ := h
      let z : W → ℝ
        | .inl i => u i
        | .inr (.inl i) => x i - y i
        | .inr (.inr i) => |x i - y i|
      have hOld : old z = u := rfl
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · rintro (i | (⟨i, b⟩ | _))
        · change E.le i (old z) ≤ 0
          rw [hOld]
          exact hu.1 i
        · fin_cases b
          · simpa [ineq, err, lim, z, sub_nonpos] using neg_le_abs (x i - y i)
          · simpa [ineq, err, lim, z, sub_nonpos] using le_abs_self (x i - y i)
        · simpa [ineq, lim, z, sub_nonpos, l1Distance] using hdist
      · intro j
        change E.eq j (old z) = 0
        rw [hOld]
        exact hu.2 j
      · funext i
        rw [projected, hOld, hProject]
        change y i + (x i - y i) = x i
        ring
  have count : Fintype.card I = r+2*Fintype.card V+1 := by
    simp [I, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm, Nat.add_assoc]
  rw [← count]
  exact reindexExpandedFormulation ineq eqs project exactImage

/-- Add one inequality to the projection and pull it back to the lifted variables. -/
noncomputable def LinearFormulation.restrictLE {P : Set (V → ℝ)} {r : ℕ}
    (E : LinearFormulation P r) (f : (V → ℝ) →ᵃ[ℝ] ℝ) :
    LinearFormulation (P ∩ {x | f x ≤ 0}) (r+1) := by
  let le : Fin (r+1) → (Fin E.dimension → ℝ) →ᵃ[ℝ] ℝ :=
    Fin.cases (f.comp E.projection) E.le
  refine { dimension := E.dimension, equations := E.equations,
           le := le, eq := E.eq, projection := E.projection, projects := ?_ }
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hEq⟩, rfl⟩
    have h : E.projection z ∈ E.projection '' {z | (∀ i, E.le i z ≤ 0) ∧ ∀ j, E.eq j z = 0} :=
      ⟨z, ⟨fun i => hz i.succ, hEq⟩, rfl⟩
    exact ⟨by simpa only [E.projects] using h, hz 0⟩
  · rintro ⟨hy, hBound⟩
    have h : y ∈ E.projection '' {z | (∀ i, E.le i z ≤ 0) ∧ ∀ j, E.eq j z = 0} := by
      simpa only [E.projects] using hy
    obtain ⟨z, ⟨hz, hEq⟩, rfl⟩ := h
    refine ⟨z, ⟨?_, hEq⟩, rfl⟩
    intro i
    exact Fin.cases (motive := fun j => le j z ≤ 0) hBound hz i

end PEqualNP.ResolutionCover.Polytope
