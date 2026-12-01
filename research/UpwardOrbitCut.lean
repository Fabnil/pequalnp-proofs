import GuardedOrbitCut
import CutWitnessSearch

namespace PEqualNP.ResolutionCover.SliceComparator.UpwardOrbitCut

open Function

variable {m L n : ℕ}

/-- Label all states above an anchor's hypothetical orbit up to its
designated deleted edge. -/
noncomputable def coneCut (next : LayeredWord m → LayeredWord m)
    (anchor : Fin n → LayeredWord m) (deadline : Fin n → Fin L)
    (i : Fin (L + 1)) (x : LayeredWord m) : Bool := by
  classical
  exact decide (∃ j, i.val ≤ (deadline j).val ∧ (next^[i.val]) (anchor j) ≤ x)

theorem coneCut_valid (next : LayeredWord m → LayeredWord m)
    (allowed A : LayeredWord m → Bool)
    (nextMono : Monotone next) (allowedAnti : Antitone allowed)
    (anchor : Fin n → LayeredWord m) (deadline : Fin n → Fin L)
    (covers : ∀ x, A x = true → ∃ j, anchor j ≤ x)
    (blocked : ∀ j, allowed ((next^[(deadline j).val]) (anchor j)) = false) :
    LayeredGraphCut (GuardedOrbitCut.graph next allowed A (fun _ => true) L)
      (coneCut next anchor deadline) := by
  classical
  constructor
  · intro x starts
    obtain ⟨j, dominates⟩ := covers x starts
    apply decide_eq_true
    exact ⟨j, Nat.zero_le _, dominates⟩
  · intro x _
    apply decide_eq_false
    rintro ⟨j, before, _⟩
    exact Nat.not_le_of_lt (deadline j).isLt before
  · intro i x y edge
    apply Bool.le_iff_imp.mpr
    intro value
    obtain ⟨j, before, dominates⟩ := of_decide_eq_true value
    change i.val ≤ (deadline j).val at before
    obtain ⟨legal, transition⟩ :=
      (GuardedOrbitCut.edge_iff next allowed A (fun _ => true) i x y).mp edge
    by_cases last : i.val = (deadline j).val
    · have comparison := allowedAnti dominates
      change allowed x ≤ allowed ((next^[i.val]) (anchor j)) at comparison
      rw [last, blocked] at comparison
      have impossible := Bool.le_iff_imp.mp comparison legal
      contradiction
    · apply decide_eq_true
      refine ⟨j, by change i.val + 1 ≤ (deadline j).val; omega, ?_⟩
      change (next^[i.val + 1]) (anchor j) ≤ y
      rw [iterate_succ_apply', ← transition]
      exact nextMono dominates

/-- Safety supplies a deletion deadline for each actual start. -/
theorem deadline_of_safety (next : LayeredWord m → LayeredWord m)
    (allowed A : LayeredWord m → Bool) (a : LayeredWord m) (starts : A a = true)
    (safe : ¬ (GuardedOrbitCut.graph next allowed A (fun _ => true) L).HasFullPath) :
    ∃ j : Fin L, allowed ((next^[j.val]) a) = false := by
  by_contra! no
  apply safe
  let G := GuardedOrbitCut.graph next allowed A (fun _ => true) L
  apply G.fullPath_of_reaches_both (G.reaches_zero (x := a) starts)
  apply (GuardedOrbitCut.suffix_iff_canFinish next allowed A (fun _ => true) 0 a).mpr
  refine ⟨rfl, fun j before => ?_⟩
  have jlt : j < L := by simpa using before
  have nonfalse : allowed ((next^[j]) a) ≠ false := no ⟨j, jlt⟩
  cases value : allowed ((next^[j]) a) with
  | false => exact (nonfalse value).elim
  | true => rfl

/-- Beyond the valid horizon the padded label is zero, as at the final layer
of any coherent cut in the all-finish graph. -/
def orbitLabel (next : LayeredWord m → LayeredWord m)
    (c : Fin (L + 1) → LayeredWord m → Bool) (a : LayeredWord m) (t : ℕ) : Bool :=
  if inside : t ≤ L then c ⟨t, Nat.lt_succ_of_le inside⟩ ((next^[t]) a) else false

private theorem deleted_of_drop (next : LayeredWord m → LayeredWord m)
    (allowed A : LayeredWord m → Bool) {c : Fin (L + 1) → LayeredWord m → Bool}
    (cut : LayeredGraphCut (GuardedOrbitCut.graph next allowed A (fun _ => true) L) c)
    (a : LayeredWord m) {t : ℕ} (before : t < L)
    (left : orbitLabel next c a t = true)
    (right : orbitLabel next c a (t + 1) = false) :
    allowed ((next^[t]) a) = false := by
  cases legal : allowed ((next^[t]) a) with
  | false => rfl
  | true =>
    let i : Fin L := ⟨t, before⟩
    have edge := (GuardedOrbitCut.edge_iff next allowed A (fun _ => true)
      i ((next^[t]) a) ((next^[t+1]) a)).mpr ⟨legal, (iterate_succ_apply' next t a).symm⟩
    have transfer := cut.step i edge
    have nextInside : t + 1 ≤ L := by omega
    have leftIndex : (⟨t, Nat.lt_succ_of_le before.le⟩ : Fin (L + 1)) = i.castSucc :=
      Fin.ext rfl
    have rightIndex : (⟨t + 1, Nat.lt_succ_of_le nextInside⟩ : Fin (L + 1)) = i.succ :=
      Fin.ext rfl
    have accepts : c i.castSucc ((next^[t]) a) = true := by
      simpa only [orbitLabel, dite_eq_left before.le, leftIndex] using left
    have rejects : c i.succ ((next^[t+1]) a) = false := by
      simpa only [orbitLabel, dite_eq_left nextInside, rightIndex] using right
    have impossible := Bool.le_iff_imp.mp transfer accepts
    rw [rejects] at impossible
    contradiction

def deletionOffset (p : ℕ) (next : LayeredWord m → LayeredWord m)
    (c : Fin (L + 1) → LayeredWord m → Bool) (a : LayeredWord m) : ℕ :=
  CutWitnessSearch.value (CutWitnessSearch.descend false true
    (fun w : CutWitnessSearch.Word p => orbitLabel next c a (CutWitnessSearch.value w)))

/-- Bisection of a coherent cut along the hypothetical orbit returns an
actual deleted edge, even if the labels beyond the first deletion oscillate. -/
theorem deletionOffset_correct (p : ℕ) (next : LayeredWord m → LayeredWord m)
    (allowed A : LayeredWord m → Bool) {c : Fin (L + 1) → LayeredWord m → Bool}
    (cut : LayeredGraphCut (GuardedOrbitCut.graph next allowed A (fun _ => true) L) c)
    (a : LayeredWord m) (starts : A a = true) (length : L ≤ 2 ^ p) :
    deletionOffset p next c a < L ∧ allowed ((next^[deletionOffset p next c a]) a) = false := by
  have initial : orbitLabel next c a 0 = true := by
    have atZero : (⟨0, Nat.lt_succ_of_le (Nat.zero_le L)⟩ : Fin (L + 1)) = 0 :=
      Fin.ext rfl
    simpa only [orbitLabel, dite_eq_left (Nat.zero_le L), iterate_zero_apply, atZero]
      using cut.accepts a starts
  have atLast : orbitLabel next c a L = false := by
    have atEnd : (⟨L, Nat.lt_succ_of_le (le_refl L)⟩ : Fin (L + 1)) = Fin.last L :=
      Fin.ext rfl
    simpa only [orbitLabel, dite_eq_left (le_refl L), atEnd] using
      cut.rejects ((next^[L]) a) rfl
  have after : orbitLabel next c a (2 ^ p) = false := by
    by_cases equal : 2 ^ p = L
    · rw [equal, atLast]
    · simp only [orbitLabel, dite_eq_right (show ¬ 2 ^ p ≤ L by omega)]
  have dropped := CutWitnessSearch.descend_adjacent_drop p (orbitLabel next c a) initial after
  change orbitLabel next c a (deletionOffset p next c a) = true ∧
    orbitLabel next c a (deletionOffset p next c a + 1) = false at dropped
  have before : deletionOffset p next c a < L := by
    by_contra! outside
    by_cases equal : deletionOffset p next c a = L
    · rw [equal, atLast] at dropped
      exact Bool.false_ne_true dropped.1
    · have beyond : ¬ deletionOffset p next c a ≤ L := by omega
      simp only [orbitLabel, dite_eq_right beyond, Bool.false_eq_true, false_and] at dropped
  exact ⟨before, deleted_of_drop next allowed A cut a before dropped.1 dropped.2⟩

end PEqualNP.ResolutionCover.SliceComparator.UpwardOrbitCut
