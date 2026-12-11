import Mathlib
import PEqualNP.ProofComplexity.Helpers.Resolution

namespace PhaseMemoryProjection

open PEqualNP.ProofComplexity

def PhaseImage {R V : Type} (decode : (R → Bool) → (V → Bool))
    (memory : Set (Clause R)) (phase : V → Bool) : Prop :=
  ∃ raw, decode raw = phase ∧ Satisfies raw memory

theorem download {R V : Type} {decode : (R → Bool) → (V → Bool)}
    {memory : Set (Clause R)} {rawAxiom : Clause R} {baseAxiom : Clause V}
    (expands : ∀ raw, ClauseSat (decode raw) baseAxiom → ClauseSat raw rawAxiom)
    {phase : V → Bool} (old : PhaseImage decode memory phase)
    (baseSat : ClauseSat phase baseAxiom) :
    PhaseImage decode (insert rawAxiom memory) phase := by
  obtain ⟨raw, hphase, sat⟩ := old
  refine ⟨raw, hphase, fun clause mem => ?_⟩
  rcases Set.mem_insert_iff.mp mem with rfl | previous
  · exact expands raw (hphase.symm ▸ baseSat)
  · exact sat clause previous

theorem shrink_memory {R V : Type} {decode : (R → Bool) → (V → Bool)}
    {memory smaller : Set (Clause R)} (subset : smaller ⊆ memory)
    {phase : V → Bool} (old : PhaseImage decode memory phase) :
    PhaseImage decode smaller phase := by
  obtain ⟨raw, hphase, sat⟩ := old
  exact ⟨raw, hphase, fun clause mem => sat clause (subset mem)⟩

theorem resolution_preserves {R V : Type} [DecidableEq R]
    {decode : (R → Bool) → (V → Bool)} {memory : Set (Clause R)}
    {left right result : Clause R} (hl : left ∈ memory) (hr : right ∈ memory)
    (resolves : IsResolvent left right result) (phase : V → Bool) :
    PhaseImage decode (insert result memory) phase ↔ PhaseImage decode memory phase := by
  constructor
  · exact shrink_memory (Set.subset_insert _ _)
  · rintro ⟨raw, hphase, sat⟩
    refine ⟨raw, hphase, fun clause mem => ?_⟩
    rcases Set.mem_insert_iff.mp mem with rfl | previous
    · exact Helpers.resolvent_sound raw resolves (sat left hl) (sat right hr)
    · exact sat clause previous

def DependsOn {V : Type} (predicate : (V → Bool) → Prop) (scope : Set V) : Prop :=
  ∀ p q, (∀ v ∈ scope, p v = q v) → (predicate p ↔ predicate q)

/-- A premise clause mentioning a variable outside the two stored scopes is redundant. -/
theorem forget_untracked_axiom {V : Type} {P Q : (V → Bool) → Prop} {scope : Set V}
    {axiomClause : Clause V} (oldScope : DependsOn P scope) (newScope : DependsOn Q scope)
    (step : ∀ p, P p → ClauseSat p axiomClause → Q p)
    {literal : Literal V} (appears : literal ∈ axiomClause) (outside : literal.1 ∉ scope)
    {phase : V → Bool} (old : P phase) : Q phase := by
  classical
  let updated := Function.update phase literal.1 literal.2
  have agree : ∀ v ∈ scope, phase v = updated v := by
    intro v hv
    have different : v ≠ literal.1 := fun h => outside (h ▸ hv)
    exact (Function.update_of_ne different literal.2 phase).symm
  have axiomSat : ClauseSat updated axiomClause :=
    ⟨literal, appears, by simp [updated]⟩
  exact (newScope phase updated agree).mpr
    (step updated ((oldScope phase updated agree).mp old) axiomSat)

def pairedPhase {V : Type} (raw : (V × Bool) → Bool) (v : V) : Bool :=
  Bool.xor (raw (v, false)) (raw (v, true))

def rephase {V : Type} (raw : (V × Bool) → Bool) (phase : V → Bool) : (V × Bool) → Bool
  | (v, false) => raw (v, false)
  | (v, true) => Bool.xor (raw (v, false)) (phase v)

theorem rephase_realizes {V : Type} (raw : (V × Bool) → Bool) (phase : V → Bool) :
    pairedPhase (rephase raw phase) = phase := by
  funext v
  cases h : raw (v, false) <;> cases hp : phase v <;> simp [pairedPhase, rephase, h, hp]

theorem rephase_keeps_pair {V : Type} (raw : (V × Bool) → Bool) (phase : V → Bool)
    {v : V} (agree : pairedPhase raw v = phase v) (side : Bool) :
    rephase raw phase (v, side) = raw (v, side) := by
  cases side
  · rfl
  · cases h : raw (v, false) <;> cases hx : raw (v, true) <;>
      cases hp : phase v <;> simp_all [pairedPhase, rephase]

/-- Identical phases on the participating blocks preserve the existence of a lift. -/
theorem image_depends_on_pairs {V : Type} {memory : Set (Clause (V × Bool))}
    {scope : Set V}
    (covered : ∀ clause ∈ memory, ∀ literal ∈ clause, literal.1.1 ∈ scope) :
    DependsOn (PhaseImage pairedPhase memory) scope := by
  have oneWay (p q : V → Bool) (agree : ∀ v ∈ scope, p v = q v)
      (model : PhaseImage pairedPhase memory p) : PhaseImage pairedPhase memory q := by
    obtain ⟨raw, phaseEq, sat⟩ := model
    refine ⟨rephase raw q, rephase_realizes raw q, fun clause inMemory => ?_⟩
    obtain ⟨literal, appears, trueRaw⟩ := sat clause inMemory
    have h := agree literal.1.1 (covered clause inMemory literal appears)
    rw [← phaseEq] at h
    rcases literal with ⟨⟨v, side⟩, sign⟩
    exact ⟨((v, side), sign), appears, (rephase_keeps_pair raw q h side).trans trueRaw⟩
  intro p q agree
  exact ⟨oneWay p q agree, oneWay q p (fun v hv => (agree v hv).symm)⟩

end PhaseMemoryProjection

#print axioms PhaseMemoryProjection.download
#print axioms PhaseMemoryProjection.resolution_preserves
#print axioms PhaseMemoryProjection.forget_untracked_axiom
#print axioms PhaseMemoryProjection.image_depends_on_pairs
