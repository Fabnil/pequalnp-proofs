import ResolutionLabelCut
import BoundedGateTape

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.ProofComplexity (Clause ClauseSat)
open PEqualNP.ProofComplexity.PathInterpolation
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open scoped Classical

variable {V : Type} [DecidableEq V] {n L w g K t : ℕ}
variable {f : (Fin n → Bool) → Bool} {blocks : ℕ → Set (Clause V)}
variable {ports : Fin (n+1) → (Fin n ↪ V)}

private theorem cb_layerAssignment_read {k : ℕ} (wire : Fin n ↪ V) (v : V) :
    Cb (Fin n ⊕ Fin k) 1 (fun X => layerAssignment wire (X ∘ Sum.inl) v) := by
  classical
  by_cases present : ∃ i, wire i = v
  · exact ((Cb.var (Sum.inl (Classical.choose present) : Fin n ⊕ Fin k)).mono (by omega)).congr
      (fun X => by simp [layerAssignment,present])
  · exact (Cb.const false).congr (fun X => by simp [layerAssignment,present])

private theorem cb_projectionOfLayer {k : ℕ} (wire : Fin n ↪ V) (C : Clause V)
    (bound : C.card ≤ w) :
    Cb (Fin n ⊕ Fin k) (3*w+1) (fun X => decide (ClauseSat (layerAssignment wire (X ∘ Sum.inl)) C)) := by
  classical
  let test (l : ↥C) (X : (Fin n ⊕ Fin k) → Bool) :=
    decide (layerAssignment wire (X ∘ Sum.inl) l.val.1 = l.val.2)
  have each (l : ↥C) : Cb (Fin n ⊕ Fin k) 2 (test l) := by
    have read := cb_layerAssignment_read (k:=k) wire l.val.1
    cases sign : l.val.2
    · exact (read.not).congr (fun X => by simp [test,sign])
    · exact (read.mono (by decide : (1 : ℕ) ≤ 2)).congr (fun X => by simp [test,sign])
  have joined := Cb.bigOr each
  rw [Fintype.card_coe] at joined
  apply (joined.mono (by omega)).congr
  intro X
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hit
    obtain ⟨l,seen⟩ := of_decide_eq_true hit
    exact decide_eq_true ⟨l.val,l.property,of_decide_eq_true seen⟩
  · intro hit
    obtain ⟨l,mem,value⟩ := of_decide_eq_true hit
    exact decide_eq_true ⟨⟨l,mem⟩,decide_eq_true value⟩

/-- Bounded-width input clauses give linear-size label circuits. Derived
clauses may be wide and their two parents are shared wires. -/
theorem cb_resolutionLabelLayers (D : Tape blocks L) (out : Fin L)
    (width : ∀ k C, C ∈ blocks k → C.card ≤ w) (j : Fin (n+1)) :
    Cb (Fin n) (L*(3*w+1)) (resolutionLabelLayers D out ports j) := by
  classical
  let labels (X : Fin n → Bool) (l : Fin L) :=
    decide (D.labelAt j.val (layerAssignment (ports j) X) l)
  have compiled : Cmp (Fin n) (Fin L) (L*(3*w+1)) labels := by
    apply cmp_of_gateTape
    intro l
    cases gate : D.gateAt j.val l with
    | truth =>
      refine ⟨fun _ => true,(Cb.const true).mono (by omega),fun X => ?_⟩
      symm
      apply decide_eq_true
      exact (D.labelAt_eq_def j.val _ l).mpr (by rw [gate]; trivial)
    | projection C =>
      have bound := D.projection_card_le_of_block_width width gate
      refine ⟨fun X => decide (ClauseSat (layerAssignment (ports j) (X ∘ Sum.inl)) C),
        cb_projectionOfLayer (ports j) C bound,fun X => ?_⟩
      change decide (ClauseSat (layerAssignment (ports j) X) C) = labels X l
      apply Bool.eq_iff_iff.mpr
      simp only [labels,decide_eq_true_eq]
      rw [D.labelAt_eq_def,gate]
    | join useOr a b =>
      let readA := Cb.var (Sum.inr a : Fin n ⊕ Fin l.val)
      let readB := Cb.var (Sum.inr b : Fin n ⊕ Fin l.val)
      cases useOr
      · refine ⟨fun X => X (.inr a) && X (.inr b),(readA.and readB).mono (by omega),fun X => ?_⟩
        apply Bool.eq_iff_iff.mpr
        simp only [Sum.elim_inr,Bool.and_eq_true,labels,decide_eq_true_eq,D.labelAt_eq_def j.val _ l,gate]
        rfl
      · refine ⟨fun X => X (.inr a) || X (.inr b),(readA.or readB).mono (by omega),fun X => ?_⟩
        apply Bool.eq_iff_iff.mpr
        simp only [Sum.elim_inr,Bool.or_eq_true,labels,decide_eq_true_eq,D.labelAt_eq_def j.val _ l,gate]
        rfl
  have built : Cb (Fin n) (L*(3*w+1)+0) (fun X => labels X out) :=
    Cb.comp (F:=labels) compiled (Cb.var out)
  apply (built.mono (by omega)).congr
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [labels,resolutionLabelLayers,decide_eq_true_eq]

/-- At the critical arity, a refutation of bounded-width layered parity
constraints gives calibrated gate lists with the explicit circuit budget. -/
theorem promisedThirdTriple_of_resolutionTape (positive : 0 < K) (limit : K+1 ≤ 2^t)
    (shape : n+1 = 6*K) (bottom : f (fun _ => false) = true)
    (source : Cb (Fin n) g f) (encoded : ParityLayerEncoding f blocks ports)
    (D : Tape blocks L) (out : Fin L) (empty : D.trace.clause out = ∅)
    (width : ∀ k C, C ∈ blocks k → C.card ≤ w) :
    PromisedThirdTriple (fun _ => True) f
      (criticalCutThirdBudget n K g (parityLayerCutBudget n (L*(3*w+1)))) t := by
  obtain ⟨start,finish,step⟩ := resolutionLabelLayers_spec encoded D out empty
  exact promisedThirdTriple_of_parityLayerCircuits positive limit shape bottom source
    (resolutionLabelLayers D out ports) start finish (fun _ _ edge => step edge)
    (cb_resolutionLabelLayers D out width)

end PEqualNP.ResolutionCover.SliceComparator
