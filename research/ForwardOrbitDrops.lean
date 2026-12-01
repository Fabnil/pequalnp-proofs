import GuardedOrbitCut

namespace PEqualNP.ResolutionCover.SliceComparator.ForwardOrbitDrops

open Function

/-- Signed hypothetical orbits specify finite prefixes, blocking times,
and clear suffixes on the same queried states. -/
structure Witnesses {m L k : ℕ} (next : LayeredWord m → LayeredWord m) (root : Fin m) where
  orbit : Fin k → ℤ → LayeredWord m
  early : Fin k → Fin (L + 1)
  late : Fin k → Fin (L + 1)
  step : ∀ j u, next (orbit j u) = orbit j (u + 1)
  prefix_clear : ∀ j (u : ℤ), -((early j).val : ℤ) ≤ u → u < 0 →
    orbit j u root = false
  hit : ∀ j, ∃ t : ℕ, t < L - (early j).val ∧ orbit j t root = true
  suffix_clear : ∀ j (t : ℕ), t < L - (late j).val → orbit j t root = false

namespace Witnesses

variable {m L k : ℕ} {next : LayeredWord m → LayeredWord m} {root : Fin m}
  (w : Witnesses (L := L) (k := k) next root)

noncomputable def starts (x : LayeredWord m) : Bool := by
  classical
  exact decide (∃ j, x = w.orbit j (-((w.early j).val : ℤ)))

noncomputable def graph : LayeredCutGraph m L :=
  GuardedOrbitCut.graph next (fun x => !(x root)) w.starts (fun _ => true) L

theorem iterate_orbit (j : Fin k) (u : ℤ) (n : ℕ) :
    (next^[n]) (w.orbit j u) = w.orbit j (u + (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, w.step]
    congr 1
    omega

theorem safe : ¬ w.graph.HasFullPath := by
  rintro ⟨path, full⟩
  classical
  have startsAt : w.starts (path 0) = true := full.starts
  obtain ⟨j, startState⟩ := of_decide_eq_true startsAt
  have suffix : w.graph.ReachesFinish 0 (path 0) :=
    ⟨path, rfl, full.finishes, fun q _ => full.edges q⟩
  have canFinish := (GuardedOrbitCut.suffix_iff_canFinish next (fun x => !(x root))
    w.starts (fun _ => true) 0 (path 0)).mp suffix
  obtain ⟨t, within, blocked⟩ := w.hit j
  have withinHorizon : (w.early j).val + t < L - (0 : Fin (L + 1)).val := by
    simp
    omega
  have survives := canFinish.2 _ withinHorizon
  rw [startState, w.iterate_orbit] at survives
  simp [blocked] at survives

theorem reaches_early (j : Fin k) : w.graph.Reaches (w.early j) (w.orbit j 0) := by
  let path (q : Fin (L + 1)) := w.orbit j ((q.val : ℤ) - ((w.early j).val : ℤ))
  refine ⟨path, ?_, by simp [path], ?_⟩
  · classical
    apply decide_eq_true
    refine ⟨j, ?_⟩
    simp [path]
  · intro edge precedes
    apply (GuardedOrbitCut.edge_iff next (fun x => !(x root))
      w.starts (fun _ => true) edge _ _).mpr
    constructor
    · change (!(w.orbit j ((edge.val : ℤ) - ((w.early j).val : ℤ)) root)) = true
      rw [w.prefix_clear j _ (by omega) (by omega)]
      rfl
    · change next (w.orbit j ((edge.val : ℤ) - ((w.early j).val : ℤ))) =
        w.orbit j ((↑(edge.val + 1) : ℤ) - ((w.early j).val : ℤ))
      rw [w.step]
      congr 1
      omega

theorem reaches_finish_late (j : Fin k) :
    w.graph.ReachesFinish (w.late j) (w.orbit j 0) := by
  apply (GuardedOrbitCut.suffix_iff_canFinish next (fun x => !(x root))
    w.starts (fun _ => true) (w.late j) (w.orbit j 0)).mpr
  refine ⟨rfl, ?_⟩
  intro t within
  rw [w.iterate_orbit]
  simp [w.suffix_clear j t within]

/-- Each orbit witness forces an actual drop in every legal cut, while the
certificate's missing edges make the whole graph safe. -/
theorem forced_labels (j : Fin k) {label : Fin (L + 1) → LayeredWord m → Bool}
    (cut : LayeredGraphCut w.graph label) :
    label (w.early j) (w.orbit j 0) = true ∧ label (w.late j) (w.orbit j 0) = false :=
  ⟨cut.accepts_reaches (w.reaches_early j), cut.rejects_reachesFinish (w.reaches_finish_late j)⟩

end Witnesses

end PEqualNP.ResolutionCover.SliceComparator.ForwardOrbitDrops
