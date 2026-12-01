import LayeredIntervalCut
import VerifierPairBounds
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.ResolutionCover.SliceComparator.LayeredCutGraph

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {m L : ℕ}

abbrev intervalWitnessWidth (m L : ℕ) : ℕ := (L+1)*m

abbrev IntervalInput (m L : ℕ) := Fin m ⊕ Fin (intervalWitnessWidth m L)

def tapePort (anchor j : Fin (L+1)) (k : Fin m) : IntervalInput m L :=
  if j = anchor then .inl k else .inr (finProdFinEquiv (j,k))

/-- The public state replaces the tape entry at its named layer. -/
def anchoredTape (anchor : Fin (L+1)) (X : IntervalInput m L → Bool)
    (j : Fin (L+1)) (k : Fin m) : Bool :=
  X (tapePort anchor j k)

@[simp] theorem anchoredTape_anchor (i : Fin (L+1)) (X : IntervalInput m L → Bool) :
    anchoredTape i X i = X ∘ Sum.inl := by
  funext k
  simp [anchoredTape,tapePort,Function.comp_apply]

private def tapeWitness (path : Fin (L+1) → LayeredWord m)
    (j : Fin (intervalWitnessWidth m L)) : Bool :=
  let ij := finProdFinEquiv.symm j
  path ij.1 ij.2

private theorem anchoredTape_restore {anchor : Fin (L+1)}
    {path : Fin (L+1) → LayeredWord m} {x : LayeredWord m} (fixed : path anchor = x) :
    anchoredTape anchor (Sum.elim x (tapeWitness path)) = path := by
  funext j k
  by_cases equal : j = anchor
  · subst j
    simp [anchoredTape,tapePort,fixed]
  · simp [anchoredTape,tapePort,tapeWitness,equal]

variable (G : LayeredCutGraph m L)

/-- One endpoint test and all edges in the indicated interval, with the
other endpoint at the anchored public state. -/
noncomputable def intervalVerifier (lo hi anchor tested : Fin (L+1))
    (p : LayeredWord m → Bool) : FiniteVerifier m (intervalWitnessWidth m L) :=
  fun x w => by
    classical
    let tape := anchoredTape anchor (Sum.elim x w)
    exact p (tape tested) && decide (G.IntervalEdges lo hi tape)

theorem exists_intervalVerifier_iff {lo hi anchor tested : Fin (L+1)}
    {p : LayeredWord m → Bool} {x : LayeredWord m} :
    (∃ w, G.intervalVerifier lo hi anchor tested p x w = true) ↔
      ∃ path, path anchor = x ∧ p (path tested) = true ∧ G.IntervalEdges lo hi path := by
  constructor
  · rintro ⟨w, valid⟩
    simp only [intervalVerifier,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact ⟨anchoredTape anchor (Sum.elim x w), by ext k; simp, valid⟩
  · rintro ⟨path, fixed, test, edges⟩
    refine ⟨tapeWitness path, ?_⟩
    simp only [intervalVerifier,anchoredTape_restore fixed,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨test,edges⟩

theorem intervalVerifier_left_iff {lo mid : Fin (L+1)}
    {a : LayeredWord m → Bool} {x : LayeredWord m} :
    (∃ w, G.intervalVerifier lo mid mid lo a x w = true) ↔ G.IntervalReaches lo mid a x := by
  rw [G.exists_intervalVerifier_iff]
  simp only [IntervalReaches,and_left_comm]

theorem intervalVerifier_right_iff {mid hi : Fin (L+1)}
    {b : LayeredWord m → Bool} {x : LayeredWord m} :
    (∃ w, G.intervalVerifier mid hi mid hi b x w = true) ↔ G.IntervalReachesFinish mid hi b x :=
  G.exists_intervalVerifier_iff

def intervalVerifierGateBudget (L e g : ℕ) : ℕ := g+L*(e+2)+2

/-- Checking the endpoint and the interval costs one copy of each edge
circuit. Fixing the public state at the anchor adds only wiring. -/
theorem cb_intervalVerifier (lo hi anchor tested : Fin (L+1)) {e g : ℕ}
    {p : LayeredWord m → Bool} (compiled : Cb (Fin m) g p)
    (edges : ∀ j : Fin L, Cb (Fin m ⊕ Fin m) e
      (fun X => G.edge j (X ∘ Sum.inl) (X ∘ Sum.inr))) :
    Cb (IntervalInput m L) (intervalVerifierGateBudget L e g)
      (verifierCircuit (G.intervalVerifier lo hi anchor tested p)) := by
  let test (j : Fin L) (X : IntervalInput m L → Bool) : Bool :=
    if lo.val ≤ j.val ∧ j.val < hi.val then
      G.edge j (anchoredTape anchor X j.castSucc) (anchoredTape anchor X j.succ)
    else true
  have cb_test (j : Fin L) : Cb (IntervalInput m L) (e+1) (test j) := by
    by_cases inside : lo.val ≤ j.val ∧ j.val < hi.val
    · let map : (Fin m ⊕ Fin m) → IntervalInput m L :=
        Sum.elim (tapePort anchor j.castSucc) (tapePort anchor j.succ)
      have selected : Cb (IntervalInput m L) e (fun X =>
          G.edge j (anchoredTape anchor X j.castSucc) (anchoredTape anchor X j.succ)) :=
        Cmp.sel map (edges j)
      exact (selected.mono (Nat.le_succ e)).congr (fun _ => (ite_eq_left inside).symm)
    · simpa only [test,ite_eq_right inside] using
        ((Cb.const (ι:=IntervalInput m L) true).mono (by omega : 1 ≤ e+1))
  have cb_end : Cb (IntervalInput m L) g (fun X => p (anchoredTape anchor X tested)) :=
    Cmp.sel (tapePort anchor tested) compiled
  have joined := Cb.bigAnd cb_test
  rw [Fintype.card_fin] at joined
  apply ((cb_end.and joined).mono (by
    unfold intervalVerifierGateBudget
    rw [show e+1+1 = e+2 by omega]
    omega)).congr
  intro X
  have split : Sum.elim (X ∘ Sum.inl) (X ∘ Sum.inr) = X := by
    funext j
    cases j <;> rfl
  apply Bool.eq_iff_iff.mpr
  simp only [verifierCircuit,intervalVerifier,split,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro checked
    refine ⟨checked.1, ?_⟩
    intro j low high
    simpa [test,low,high] using checked.2 j
  · intro checked
    refine ⟨checked.1, ?_⟩
    intro j
    by_cases inside : lo.val ≤ j.val ∧ j.val < hi.val
    · simpa [test,inside] using checked.2 j inside.1 inside.2
    · simp only [test,ite_eq_right inside]

def intervalPairBudget (m L e g : ℕ) : ℕ :=
  m+intervalWitnessWidth m L+intervalWitnessWidth m L+
    intervalVerifierGateBudget L e g+intervalVerifierGateBudget L e g

/-- An oracle for disjoint verifier pairs supplies a safe middle label. -/
theorem intervalSeparator_of_verifierBudget (bound : ℕ → ℕ)
    (separate : HasVerifierSeparatorBudget bound) {lo mid hi : Fin (L+1)}
    {p q : LayeredWord m → Bool} {e g : ℕ}
    (left : lo.val ≤ mid.val) (right : mid.val ≤ hi.val)
    (safe : ¬ G.HasIntervalPath lo hi p q)
    (first : Cb (Fin m) g p) (last : Cb (Fin m) g q)
    (edges : ∀ j : Fin L, Cb (Fin m ⊕ Fin m) e
      (fun X => G.edge j (X ∘ Sum.inl) (X ∘ Sum.inr))) :
    ∃ s, (∀ x, G.IntervalReaches lo mid p x → s x = true) ∧
      (∀ x, G.IntervalReachesFinish mid hi q x → s x = false) ∧
      Cb (Fin m) (bound (intervalPairBudget m L e g)) s := by
  have disjoint : VerifiersDisjoint (G.intervalVerifier lo mid mid lo p)
      (G.intervalVerifier mid hi mid hi q) := by
    intro x a b yes no
    exact G.intervalPaths_disjoint left right safe x
      ⟨G.intervalVerifier_left_iff.mp ⟨a,yes⟩,G.intervalVerifier_right_iff.mp ⟨b,no⟩⟩
  obtain ⟨s,labels,compiled⟩ := separate (G.cb_intervalVerifier lo mid mid lo first edges)
    (G.cb_intervalVerifier mid hi mid hi last edges) disjoint
  refine ⟨s,?_,?_,compiled⟩
  · intro x reach
    obtain ⟨a,checked⟩ := G.intervalVerifier_left_iff.mpr reach
    exact labels.1 x a checked
  · intro x reach
    obtain ⟨b,checked⟩ := G.intervalVerifier_right_iff.mpr reach
    exact labels.2 x b checked

end PEqualNP.ResolutionCover.SliceComparator.LayeredCutGraph
