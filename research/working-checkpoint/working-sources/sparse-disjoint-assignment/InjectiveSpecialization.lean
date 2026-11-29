import DisjointAffineCompression

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit Gate MaxOnly child child_lt eval)

variable {V U : Type} {s : ℕ}

private noncomputable def specializeAffineGate (σ : V → ℝ ⊕ U) {j : ℕ} : Gate V j → Gate U j
  | .input i => match σ i with
    | .inl c => .affine c (fun _ => 0) (fun _ => le_rfl)
    | .inr u => .input u
  | .affine bias a nn => .affine bias a nn
  | .nonlinear f mono l r => .nonlinear f mono l r

/-- Fix some raw coordinates to real constants and rename the others. -/
noncomputable def specializeAffine (C : Circuit V s) (σ : V → ℝ ⊕ U) : Circuit U s where
  gates g := specializeAffineGate σ (C.gates g)
  output := C.output

private theorem specializeAffine_gate (C : Circuit V s) (σ : V → ℝ ⊕ U) (g : Fin s) :
    (specializeAffine C σ).gates g = specializeAffineGate σ (C.gates g) := rfl

@[simp] theorem specializeAffine_output (C : Circuit V s) (σ : V → ℝ ⊕ U) :
    (specializeAffine C σ).output = C.output := rfl

theorem specializeAffine_eval (C : Circuit V s) (σ : V → ℝ ⊕ U) (w : U → ℝ) (g : Fin s) :
    eval (specializeAffine C σ) w g = eval C (fun i => (σ i).elim id w) g := by
  conv_lhs => rw [eval]
  conv_rhs => rw [eval]
  cases gate : C.gates g with
  | input i =>
    cases wire : σ i <;> simp [specializeAffine_gate, specializeAffineGate, gate, wire]
  | affine bias a nn =>
    simp only [specializeAffine_gate, specializeAffineGate, gate]
    apply congrArg (fun z : ℝ => bias + z)
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun z : ℝ => a j * z) (specializeAffine_eval C σ w (child g j))
  | nonlinear f mono l r =>
    simp only [specializeAffine_gate, specializeAffineGate, gate]
    rw [specializeAffine_eval C σ w (child g l), specializeAffine_eval C σ w (child g r)]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem specializeAffine_maxOnly (C : Circuit V s) (σ : V → ℝ ⊕ U) (maxOnly : MaxOnly C) :
    MaxOnly (specializeAffine C σ) := by
  intro g f mono l r gate z
  cases source : C.gates g with
  | input i =>
    cases wire : σ i <;> simp [specializeAffine_gate, specializeAffineGate, source, wire] at gate
  | affine bias a nn => simp [specializeAffine_gate, specializeAffineGate, source] at gate
  | nonlinear f₀ mono₀ l₀ r₀ =>
    have shape : (Gate.nonlinear (V := U) f₀ mono₀ l₀ r₀) = .nonlinear f mono l r := by
      simpa only [specializeAffine_gate, specializeAffineGate, source] using gate
    have functionEq := (Gate.nonlinear.inj shape).1
    simpa only [functionEq] using maxOnly g f₀ mono₀ l₀ r₀ source z

theorem specializeAffine_nonlinearGates (C : Circuit V s) (σ : V → ℝ ⊕ U) :
    (specializeAffine C σ).nonlinearGates = C.nonlinearGates := by
  ext g
  simp only [Circuit.mem_nonlinearGates, Circuit.isNonlinear]
  cases gate : C.gates g with
  | input i =>
    cases wire : σ i <;> simp [specializeAffine_gate, specializeAffineGate, gate, wire]
  | affine bias a nn => simp [specializeAffine_gate, specializeAffineGate, gate]
  | nonlinear f mono l r => simp [specializeAffine_gate, specializeAffineGate, gate]

theorem specializeAffine_rawSupport (C : Circuit V s) (σ : V → ℝ ⊕ U) (g : Fin s) :
    rawVariableSupport (specializeAffine C σ) g = {u | ∃ v ∈ rawVariableSupport C g, σ v = .inr u} := by
  ext u
  conv_lhs => rw [rawVariableSupport]
  conv_rhs => rw [rawVariableSupport]
  cases gate : C.gates g with
  | input i =>
    cases wire : σ i <;> simp [specializeAffine_gate, specializeAffineGate, gate, wire, eq_comm]
  | affine bias a nn =>
    simp only [specializeAffine_gate, specializeAffineGate, gate, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, active, member⟩
      rw [specializeAffine_rawSupport C σ (child g j)] at member
      obtain ⟨v, hit, wire⟩ := member
      exact ⟨v, ⟨j, active, hit⟩, wire⟩
    · rintro ⟨v, ⟨j, active, hit⟩, wire⟩
      refine ⟨j, active, ?_⟩
      rw [specializeAffine_rawSupport C σ (child g j)]
      exact ⟨v, hit, wire⟩
  | nonlinear f mono l r =>
    simp only [specializeAffine_gate, specializeAffineGate, gate, Set.mem_ofPred_eq, Set.mem_union]
    rw [specializeAffine_rawSupport C σ (child g l), specializeAffine_rawSupport C σ (child g r)]
    constructor
    · rintro (⟨v, hit, wire⟩ | ⟨v, hit, wire⟩)
      · exact ⟨v, Or.inl hit, wire⟩
      · exact ⟨v, Or.inr hit, wire⟩
    · rintro ⟨v, hit | hit, wire⟩
      · exact Or.inl ⟨v, hit, wire⟩
      · exact Or.inr ⟨v, hit, wire⟩
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Distinct variable wires remain distinct, so disjoint affine supports survive. -/
theorem specializeAffine_disjoint (C : Circuit V s) (σ : V → ℝ ⊕ U) (disjoint : RawAffineDisjoint C)
    (injective : ∀ v v' u, σ v = .inr u → σ v' = .inr u → v = v') :
    RawAffineDisjoint (specializeAffine C σ) := by
  intro g bias a nn gate i j different ai aj
  cases source : C.gates g with
  | input v =>
    cases wire : σ v with
    | inl c =>
      have shape : (Gate.affine (V := U) c (fun _ : Fin g.val => 0) (fun _ => le_rfl)) =
          .affine bias a nn := by
        simpa only [specializeAffine_gate, specializeAffineGate, source, wire] using gate
      have zero := (Gate.affine.inj shape).2
      rw [← zero] at ai
      exact (lt_irrefl _ ai).elim
    | inr u => simp [specializeAffine_gate, specializeAffineGate, source, wire] at gate
  | affine b a₀ nn₀ =>
    have shape : (Gate.affine (V := U) b a₀ nn₀) = .affine bias a nn := by
      simpa only [specializeAffine_gate, specializeAffineGate, source] using gate
    obtain ⟨rfl, rfl⟩ := Gate.affine.inj shape
    have apart := Set.disjoint_left.mp (disjoint g b a₀ nn₀ source i j different ai aj)
    rw [specializeAffine_rawSupport C σ (child g i), specializeAffine_rawSupport C σ (child g j)]
    refine Set.disjoint_left.mpr ?_
    intro u left right
    obtain ⟨v, hit, wire⟩ := left
    obtain ⟨v', hit', wire'⟩ := right
    have same := injective v v' u wire wire'
    exact apart hit (same.symm ▸ hit')
  | nonlinear f mono l r => simp [specializeAffine_gate, specializeAffineGate, source] at gate

end PEqualNP.ResolutionCover.Assignment
