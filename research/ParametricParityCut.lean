import ParametricParityTape

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.ProofComplexity (Clause)
open PEqualNP.ProofComplexity.PathInterpolation
open PEqualNP.Outside.L_lib_823 (Cb Cmp cmp_counter cnt)
open scoped Classical

variable {V : Type} [DecidableEq V] {n L w K t g : ℕ} {blocks : ℕ → Set (Clause V)}
variable {f : (Fin n → Bool) → Bool} {ports : Fin (n+1) → (Fin n ↪ V)}

def weightStockBudget (n : ℕ) : ℕ := (n+1)*((n+1)*6)+(n+1)*((n+1)*2+1)

private theorem cnt_eq_weight (X : Fin n → Bool) : cnt X n = hammingWeight X := by
  unfold cnt hammingWeight
  congr 1
  ext i
  simp

/-- Compute the threshold stock once from the last row of a shared counter. -/
theorem cmp_weightStock (n : ℕ) : Cmp (Fin n) (Fin (n+1)) (weightStockBudget n)
    (fun X j => decide (hammingWeight X ≤ j.val)) := by
  let Input := Fin (n+1) × Fin (n+1)
  let select (Y : Input → Bool) (j : Fin (n+1)) : Bool :=
    decide (∃ i : Fin (n+1), i ≤ j ∧ Y (Fin.last n,i) = true)
  have each (j : Fin (n+1)) : Cb Input ((n+1)*2+1) (fun Y => select Y j) := by
    let term (i : Fin (n+1)) (Y : Input → Bool) : Bool :=
      if i ≤ j then Y (Fin.last n,i) else false
    have tests (i : Fin (n+1)) : Cb Input 1 (term i) := by
      by_cases selected : i ≤ j
      · exact ((Cb.var (Fin.last n,i)).mono (by decide : (0 : ℕ) ≤ 1)).congr
          (fun _ => by simp [term,selected])
      · exact (Cb.const false).congr (fun _ => by simp [term,selected])
    have built := Cb.bigOr tests
    rw [Fintype.card_fin] at built
    apply built.congr
    intro Y
    apply Bool.eq_iff_iff.mpr
    simp only [select,decide_eq_true_eq]
    apply exists_congr
    intro i
    by_cases selected : i ≤ j <;> simp [term,selected]
  have gateStock := Cmp.ofBits each
  rw [Fintype.card_fin] at gateStock
  apply ((cmp_counter n n).comp gateStock).congr
  intro X j
  apply Bool.eq_iff_iff.mpr
  simp only [select,decide_eq_true_eq,Fin.val_last,cnt_eq_weight]
  constructor
  · rintro ⟨i,within,eq⟩
    change i.val ≤ j.val at within
    simpa only [eq] using within
  · intro accept
    exact ⟨cubeLayer X,accept,rfl⟩

def parametricParityCutBudget (n L w : ℕ) : ℕ := weightStockBudget n+L*(5*w+7)

/-- A single parametric tape computes the cut at the input's Hamming weight.
Different layers can use distinct variable names for each common coordinate. -/
theorem cb_parametricParityCut (encoded : ParityLayerEncoding f blocks ports)
    (D : Tape blocks L) (out : Fin L) (wires : V → Bool ⊕ Fin n)
    (coherent : ∀ j i, wires (ports j i) = .inr i)
    (width : ∀ k C, C ∈ blocks k → C.card ≤ w) :
    Cb (Fin n) (parametricParityCutBudget n L w)
      (parityLayerCut (resolutionLabelLayers D out ports)) := by
  obtain ⟨run,fits,correct⟩ := cmp_parametricResolutionTape D wires width
  have built := Cb.comp (cmp_weightStock n).keep (Cb.comp fits (Cb.var out))
  rw [Nat.add_zero] at built
  apply built.congr
  intro X
  change run (cutStock X (cubeLayer X)) out = parityLayerCut (resolutionLabelLayers D out ports) X
  rw [correct]
  apply Bool.eq_iff_iff.mpr
  simp only [parityLayerCut,resolutionLabelLayers,decide_eq_true_eq]
  apply D.labelAt_congrOn
  intro v shared
  obtain ⟨i,rfl⟩ := encoded.scope (cubeLayer X) shared
  rw [layerAssignment_at_port]
  simp [readTapeAssignment,coherent]

theorem promisedThirdTriple_of_parametricResolutionTape (positive : 0 < K) (limit : K+1 ≤ 2^t)
    (shape : n+1 = 6*K) (bottom : f (fun _ => false) = true) (source : Cb (Fin n) g f)
    (encoded : ParityLayerEncoding f blocks ports) (D : Tape blocks L) (out : Fin L)
    (empty : D.trace.clause out = ∅) (wires : V → Bool ⊕ Fin n)
    (coherent : ∀ j i, wires (ports j i) = .inr i)
    (width : ∀ k C, C ∈ blocks k → C.card ≤ w) :
    PromisedThirdTriple (fun _ => True) f
      (criticalCutThirdBudget n K g (parametricParityCutBudget n L w)) t :=
  promisedThirdTriple_of_criticalCut positive limit shape bottom
    (criticalCut_of_resolutionTape encoded D out empty) source
    (cb_parametricParityCut encoded D out wires coherent width)

end PEqualNP.ResolutionCover.SliceComparator
