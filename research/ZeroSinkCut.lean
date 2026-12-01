import VerifierPairBounds

namespace PEqualNP.ResolutionCover.SliceComparator.ZeroSinkCut

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {N s g : ℕ}

abbrev zeroWord : LayeredWord N := fun _ => false

/-- The first edge certifies the middle word. The second edge tests
whether that very word is zero. -/
def graph (V : FiniteVerifier N N) : LayeredCutGraph N 2 where
  start := fun _ => true
  finish := fun _ => true
  edge i X Y := if i = 0 then V Y X else decide (X = zeroWord)

variable (V : FiniteVerifier N N)

@[simp] theorem edge_zero (X Y : LayeredWord N) : (graph V).edge 0 X Y = V Y X := by
  simp [graph]

theorem edge_one_true_iff (Y Z : LayeredWord N) :
    (graph V).edge 1 Y Z = true ↔ Y = zeroWord := by
  simp [graph, show (1 : Fin 2) ≠ 0 by decide]

theorem safe_iff : ¬ (graph V).HasFullPath ↔ ∀ X, V zeroWord X = false := by
  constructor
  · intro safe X
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    let path : Fin 3 → LayeredWord N := ![X, zeroWord, zeroWord]
    refine safe ⟨path,⟨rfl,rfl,?_⟩⟩
    intro i
    fin_cases i
    · exact (edge_zero V X zeroWord).trans accepted
    · exact (edge_one_true_iff V zeroWord zeroWord).mpr rfl
  · rintro noZero ⟨path,valid⟩
    have zero := (edge_one_true_iff V _ _).mp (valid.edges 1)
    change path 1 = zeroWord at zero
    have accept := (edge_zero V _ _).symm.trans (valid.edges 0)
    change V (path 1) (path 0) = true at accept
    rw [zero, noZero (path 0)] at accept
    exact Bool.false_ne_true accept

def Separates (S : LayeredWord N → Bool) : Prop :=
  S zeroWord = false ∧ ∀ Y X, V Y X = true → S Y = true

def cutOfSeparator (S : LayeredWord N → Bool) (i : Fin 3) : LayeredWord N → Bool :=
  match i.val with
  | 0 => fun _ => true
  | 1 => S
  | _ => fun _ => false

theorem cutOfSeparator_valid {S : LayeredWord N → Bool} (separates : Separates V S) :
    LayeredGraphCut (graph V) (cutOfSeparator S) := by
  constructor
  · intros
    rfl
  · intros
    rfl
  · intro i X Y passed
    fin_cases i
    · apply Bool.le_iff_imp.mpr
      intro _
      exact separates.2 Y X ((edge_zero V X Y).symm.trans passed)
    · have zero := (edge_one_true_iff V X Y).mp passed
      change S X ≤ false
      rw [zero, separates.1]

theorem middle_separates {c : Fin 3 → LayeredWord N → Bool} (cut : LayeredGraphCut (graph V) c) :
    Separates V (c 1) := by
  constructor
  · apply Bool.eq_false_of_not_eq_true
    intro accepted
    have passed := (edge_one_true_iff V zeroWord zeroWord).mpr rfl
    have reaches := (Bool.le_iff_imp.mp (cut.step 1 passed)) accepted
    exact Bool.false_ne_true ((cut.rejects zeroWord rfl).symm.trans reaches)
  · intro Y X verified
    have passed := (edge_zero V X Y).trans verified
    exact (Bool.le_iff_imp.mp (cut.step 0 passed)) (cut.accepts X rfl)

theorem cb_cutOfSeparator {S : LayeredWord N → Bool} (source : Cb (Fin N) s S) (positive : 1 ≤ s)
    (i : Fin 3) : Cb (Fin N) s (cutOfSeparator S i) := by
  fin_cases i
  · exact (Cb.const true).mono positive
  · exact source
  · exact (Cb.const false).mono positive

/-- The middle layer uses exactly the input of the separator. There is
no padding or circuit cost for changing representations. -/
theorem compiledCut_iff (positive : 1 ≤ s) :
    (∃ c, LayeredGraphCut (graph V) c ∧ ∀ i, Cb (Fin N) s (c i)) ↔
      ∃ S, Cb (Fin N) s S ∧ Separates V S := by
  constructor
  · rintro ⟨c,cut,compiled⟩
    exact ⟨c 1,compiled 1,middle_separates V cut⟩
  · rintro ⟨S,compiled,separates⟩
    exact ⟨cutOfSeparator S,cutOfSeparator_valid V separates,cb_cutOfSeparator compiled positive⟩

theorem cb_graph_start : Cb (Fin N) 1 (graph V).start := Cb.const true

theorem cb_graph_finish : Cb (Fin N) 1 (graph V).finish := Cb.const true

theorem cb_edge_zero (source : Cb (Fin N ⊕ Fin N) g (verifierCircuit V)) :
    Cb (Fin N ⊕ Fin N) g (fun w => (graph V).edge 0 (w ∘ Sum.inl) (w ∘ Sum.inr)) := by
  exact Cb.congr (Cmp.sel Sum.swap source) (fun w => (edge_zero V _ _).symm)

theorem cb_edge_one :
    Cb (Fin N ⊕ Fin N) (N+2) (fun w => (graph V).edge 1 (w ∘ Sum.inl) (w ∘ Sum.inr)) := by
  have any := Cb.bigOr (ι:=Fin N ⊕ Fin N) (fun j : Fin N => Cb.var (Sum.inl j))
  rw [Fintype.card_fin] at any
  apply (any.not.mono (S':=N+2) (by omega)).congr
  intro w
  apply Bool.eq_iff_iff.mpr
  rw [edge_one_true_iff, funext_iff]
  simp [decide_eq_false_iff_not, zeroWord]

theorem cb_graph_edge (source : Cb (Fin N ⊕ Fin N) g (verifierCircuit V)) (i : Fin 2) :
    Cb (Fin N ⊕ Fin N) (max g (N+2)) (fun w => (graph V).edge i (w ∘ Sum.inl) (w ∘ Sum.inr)) := by
  fin_cases i
  · exact (cb_edge_zero V source).mono (le_max_left _ _)
  · exact (cb_edge_one V).mono (le_max_right _ _)

end PEqualNP.ResolutionCover.SliceComparator.ZeroSinkCut
