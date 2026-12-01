import ParityLayerCut
import ResolutionInterpolationTape

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.ProofComplexity (Clause Satisfies)
open PEqualNP.ProofComplexity.PathInterpolation

variable {V : Type} [DecidableEq V] {n s : ℕ}
variable {f : (Fin n → Bool) → Bool} {blocks : ℕ → Set (Clause V)}
variable {ports : Fin (n+1) → (Fin n ↪ V)}

/-- The formula blocks meet only on layer inputs. Each parity edge has
an extension satisfying its transition block with those inputs. -/
structure ParityLayerEncoding (f : (Fin n → Bool) → Bool)
    (blocks : ℕ → Set (Clause V)) (ports : Fin (n+1) → (Fin n ↪ V)) : Prop where
  emptyAfter : ∀ k, n ≤ k → blocks k = ∅
  scope : ∀ j, occurs (prefixClauses blocks j.val) ∩ occurs (suffixClauses blocks j.val) ⊆ Set.range (ports j)
  extendsEdge : ∀ ⦃X Y⦄, ParityStep f X Y → ∃ a : V → Bool,
    Satisfies a (blocks (cubeLayer X).val) ∧
    (∀ i, a (ports (cubeLayer X) i) = X i) ∧
    (∀ i, a (ports (cubeLayer Y) i) = Y i)

noncomputable def layerAssignment (wire : Fin n ↪ V) (X : Fin n → Bool) (v : V) : Bool := by
  classical
  exact if present : ∃ i, wire i = v then X (Classical.choose present) else false

theorem layerAssignment_at_port (wire : Fin n ↪ V) (X : Fin n → Bool) (i : Fin n) :
    layerAssignment wire X (wire i) = X i := by
  classical
  have present : ∃ j, wire j = wire i := ⟨i,rfl⟩
  unfold layerAssignment
  rw [dite_eq_left present]
  exact congrArg X (wire.injective (Classical.choose_spec present))

/-- Read the end of one interpolation tape on each layer. -/
noncomputable def resolutionLabelLayers (D : Tape blocks s) (out : Fin s)
    (ports : Fin (n+1) → (Fin n ↪ V)) (j : Fin (n+1)) (X : Fin n → Bool) : Bool := by
  classical
  exact decide (D.labelAt j.val (layerAssignment (ports j) X) out)

theorem resolutionLabelLayers_spec (encoded : ParityLayerEncoding f blocks ports)
    (D : Tape blocks s) (out : Fin s) (empty : D.trace.clause out = ∅) :
    let I := resolutionLabelLayers D out ports
    I 0 (fun _ => false) = true ∧
      I (Fin.last n) (fun _ => true) = false ∧
      ∀ ⦃X Y⦄, ParityStep f X Y → I (cubeLayer X) X ≤ I (cubeLayer Y) Y := by
  classical
  dsimp only
  constructor
  · exact decide_eq_true (D.labelAt_zero _ _)
  constructor
  · apply decide_eq_false
    have finished : suffixClauses blocks n = ∅ := by
      ext C
      constructor
      · rintro ⟨k,after,mem⟩
        rw [encoded.emptyAfter k after] at mem
        exact mem
      · exact False.elim
    exact D.not_labelAt_of_suffix_empty n finished _ _
  · intro X Y edge
    obtain ⟨assign,checks,left,right⟩ := encoded.extendsEdge edge
    have agrees (j : Fin (n+1)) (Z : Fin n → Bool)
        (values : ∀ i, assign (ports j i) = Z i) :
        ∀ v ∈ occurs (prefixClauses blocks j.val) ∩ occurs (suffixClauses blocks j.val),
          layerAssignment (ports j) Z v = assign v := by
      intro v shared
      obtain ⟨i,rfl⟩ := encoded.scope j shared
      rw [layerAssignment_at_port,values]
    have liftLeft := D.labelAt_congrOn (cubeLayer X).val (agrees _ X left) out
    have liftRight := D.labelAt_congrOn (cubeLayer Y).val (agrees _ Y right) out
    have next : (cubeLayer Y).val = (cubeLayer X).val+1 := edge.2.1
    apply Bool.le_iff_imp.mpr
    intro previous
    have accepted := liftLeft.mp (of_decide_eq_true previous)
    have follows := D.adjacent_output empty (cubeLayer X).val assign checks accepted
    rw [← next] at follows
    exact decide_eq_true (liftRight.mpr follows)

theorem criticalCut_of_resolutionTape (encoded : ParityLayerEncoding f blocks ports)
    (D : Tape blocks s) (out : Fin s) (empty : D.trace.clause out = ∅) :
    CriticalCut f (parityLayerCut (resolutionLabelLayers D out ports)) := by
  obtain ⟨start,finish,step⟩ := resolutionLabelLayers_spec encoded D out empty
  exact parityLayerCut_valid _ start finish (fun _ _ edge => step edge)

end PEqualNP.ResolutionCover.SliceComparator
