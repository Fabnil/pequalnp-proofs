import LayeredCutGraph

namespace PEqualNP.ResolutionCover.SliceComparator.LayeredImageBridge

variable {m : ℕ}

/-- A six-transition graph using two images and a bridge indexed by their
common seed type. All states at either endpoint are designated. -/
noncomputable def graph (F H : LayeredWord m → LayeredWord m) : LayeredCutGraph m 6 := by
  classical
  exact {
    start := fun _ => true
    finish := fun _ => true
    edge := fun i x y => match i.val with
      | 1 => decide (y = F x)
      | 2 => decide (x = H y)
      | 3 => decide (y = F x)
      | 4 => decide (x = H y)
      | _ => true
  }

variable (F H : LayeredWord m → LayeredWord m)

theorem reaches_F (u : LayeredWord m) : (graph F H).Reaches 2 (F u) := by
  have zero : (graph F H).Reaches 0 u := (graph F H).reaches_zero rfl
  have one : (graph F H).Reaches 1 u :=
    (graph F H).reaches_step (i:=0) zero rfl
  exact (graph F H).reaches_step (i:=1) one (by simp [graph])

theorem reachesFinish_H (u : LayeredWord m) : (graph F H).ReachesFinish 4 (H u) := by
  have six : (graph F H).ReachesFinish 6 u := (graph F H).reachesFinish_last rfl
  have five : (graph F H).ReachesFinish 5 u :=
    (graph F H).reachesFinish_step (i:=5) rfl six
  exact (graph F H).reachesFinish_step (i:=4) (by simp [graph]) five

theorem reaches_two_iff_image (x : LayeredWord m) :
    (graph F H).Reaches 2 x ↔ ∃ u, x = F u := by
  constructor
  · rintro ⟨path, _, here, edges⟩
    have edge := edges (1 : Fin 6) (by decide)
    have equal : path 2 = F (path 1) := by simpa [graph] using edge
    exact ⟨path 1, here.symm.trans equal⟩
  · rintro ⟨u, rfl⟩
    exact reaches_F F H u

theorem reachesFinish_four_iff_image (x : LayeredWord m) :
    (graph F H).ReachesFinish 4 x ↔ ∃ u, x = H u := by
  constructor
  · rintro ⟨path, here, _, edges⟩
    have edge := edges (4 : Fin 6) (by decide)
    have equal : path 4 = H (path 5) := by simpa [graph] using edge
    exact ⟨path 5, here.symm.trans equal⟩
  · rintro ⟨u, rfl⟩
    exact reachesFinish_H F H u

theorem not_reaches_late (separate : ∀ u v, F u ≠ H v)
    {i : Fin 7} (late : 3 ≤ i.val) {x : LayeredWord m} : ¬ (graph F H).Reaches i x := by
  rintro ⟨path, _, _, edges⟩
  have first := edges (1 : Fin 6) (by change 1 < i.val; omega)
  have second := edges (2 : Fin 6) (by change 2 < i.val; omega)
  have left : path 2 = F (path 1) := by simpa [graph] using first
  have right : path 2 = H (path 3) := by simpa [graph] using second
  exact separate (path 1) (path 3) (left.symm.trans right)

theorem not_reachesFinish_early (separate : ∀ u v, F u ≠ H v)
    {i : Fin 7} (early : i.val ≤ 3) {x : LayeredWord m} :
    ¬ (graph F H).ReachesFinish i x := by
  rintro ⟨path, _, _, edges⟩
  have first := edges (3 : Fin 6) (by change i.val ≤ 3; omega)
  have second := edges (4 : Fin 6) (by change i.val ≤ 4; omega)
  have left : path 4 = F (path 3) := by simpa [graph] using first
  have right : path 4 = H (path 5) := by simpa [graph] using second
  exact separate (path 3) (path 5) (left.symm.trans right)

theorem noFullPath_of_separated (separate : ∀ u v, F u ≠ H v) :
    ¬ (graph F H).HasFullPath := by
  rintro ⟨path, valid⟩
  exact not_reaches_late F H separate (i:=3) (by decide)
    ⟨path, valid.starts, rfl, fun j _ => valid.edges j⟩

/-- The same constant labels separate the endpoint sets for all pairs of
disjoint images. -/
def layerSeparator (i : Fin 7) (_ : LayeredWord m) : Bool := decide (i.val ≤ 2)

theorem layerSeparator_correct (separate : ∀ u v, F u ≠ H v) :
    (∀ i x, (graph F H).Reaches i x → layerSeparator i x = true) ∧
    (∀ i x, (graph F H).ReachesFinish i x → layerSeparator i x = false) := by
  constructor
  · intro i x reached
    apply decide_eq_true
    by_contra late
    exact not_reaches_late F H separate (by omega) reached
  · intro i x reached
    apply decide_eq_false
    intro early
    exact not_reachesFinish_early F H separate (by omega) reached

variable {c : Fin 7 → LayeredWord m → Bool}

theorem cut_accepts_F (cut : LayeredGraphCut (graph F H) c) (u : LayeredWord m) :
    c 2 (F u) = true := cut.accepts_reaches (reaches_F F H u)

theorem cut_rejects_H (cut : LayeredGraphCut (graph F H) c) (u : LayeredWord m) :
    c 4 (H u) = false := by
  have first : c 4 (H u) ≤ c 5 u := cut.step 4 (by simp [graph])
  have second : c 5 u ≤ c 6 u := cut.step 5 rfl
  have finish : c 6 u = false := cut.rejects u rfl
  apply Bool.eq_false_of_not_eq_true
  intro accepted
  have reachesEnd := (Bool.le_iff_imp.mp second) ((Bool.le_iff_imp.mp first) accepted)
  simp [finish] at reachesEnd

theorem cut_bridge (cut : LayeredGraphCut (graph F H) c) (u : LayeredWord m) :
    c 2 (H u) ≤ c 4 (F u) := by
  have first : c 2 (H u) ≤ c 3 u := cut.step 2 (by simp [graph])
  have second : c 3 u ≤ c 4 (F u) := cut.step 3 (by simp [graph])
  exact Bool.le_iff_imp.mpr fun accepted =>
    (Bool.le_iff_imp.mp second) ((Bool.le_iff_imp.mp first) accepted)

end PEqualNP.ResolutionCover.SliceComparator.LayeredImageBridge
