import GuardedOrbitCut
import Mathlib.Data.Finset.Union

namespace PEqualNP.ResolutionCover.SliceComparator.GuardedPeriodicCut

open Function

variable {m L : ℕ}

abbrev Dependencies (m : ℕ) := Fin m → Finset (Fin m)

def conjunction (S : Finset (Fin m)) (x : LayeredWord m) : Bool :=
  decide (∀ j ∈ S, x j = true)

theorem conjunction_true_iff (S : Finset (Fin m)) (x : LayeredWord m) :
    conjunction S x = true ↔ ∀ j ∈ S, x j = true :=
  decide_eq_true_iff

def update (deps : Dependencies m) (x : LayeredWord m) : LayeredWord m :=
  fun a => conjunction (deps a) x

/-- The support after exactly t dependency edges. -/
def supportAfter (deps : Dependencies m) : ℕ → Fin m → Finset (Fin m)
  | 0, a => {a}
  | t + 1, a => (deps a).biUnion (supportAfter deps t)

theorem iterate_eq_conjunction (deps : Dependencies m) (x : LayeredWord m)
    (t : ℕ) (a : Fin m) :
    ((update deps)^[t]) x a = conjunction (supportAfter deps t a) x := by
  induction t generalizing a with
  | zero => simp [supportAfter, conjunction]
  | succ t ih =>
    rw [iterate_succ_apply']
    change conjunction (deps a) ((update deps)^[t] x) =
      conjunction ((deps a).biUnion (supportAfter deps t)) x
    apply Bool.eq_iff_iff.mpr
    simp only [ih, conjunction_true_iff, Finset.mem_biUnion]
    constructor
    · rintro holds j ⟨b, hb, hj⟩
      exact holds b hb j hj
    · intro holds b hb j hj
      exact holds j ⟨b, hb, hj⟩

def reverseLabel (deps : Dependencies m) (root : Fin m) (remaining : ℕ)
    (x : LayeredWord m) : Bool :=
  decide (∃ t < remaining, conjunction (supportAfter deps t root) x = true)

theorem reverseLabel_mono (deps : Dependencies m) (root : Fin m)
    {r s : ℕ} (time : r ≤ s) {x y : LayeredWord m} (state : x ≤ y) :
    reverseLabel deps root r x ≤ reverseLabel deps root s y := by
  apply Bool.le_iff_imp.mpr
  intro marked
  obtain ⟨t, before, yes⟩ := of_decide_eq_true marked
  apply decide_eq_true
  refine ⟨t, lt_of_lt_of_le before time, (conjunction_true_iff _ _).mpr ?_⟩
  intro a ha
  exact Bool.le_iff_imp.mp (state a) ((conjunction_true_iff _ _).mp yes a ha)

theorem backwardCut_eq_reverseLabel (deps : Dependencies m) (root : Fin m)
    (A : LayeredWord m → Bool) (i : Fin (L + 1)) (x : LayeredWord m) :
    backwardCut (GuardedOrbitCut.graph (update deps) (fun w => !(w root)) A
      (fun _ => true) L) i x = reverseLabel deps root (L - i.val) x := by
  classical
  unfold backwardCut reverseLabel
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [GuardedOrbitCut.suffix_iff_canFinish]
  simp [GuardedOrbitCut.CanFinish, iterate_eq_conjunction, not_forall]

/-- The reverse label is the greatest cut whenever the guarded graph is safe. -/
theorem cut_le_reverseLabel (deps : Dependencies m) (root : Fin m)
    (A : LayeredWord m → Bool) {c : Fin (L + 1) → LayeredWord m → Bool}
    (cut : LayeredGraphCut
      (GuardedOrbitCut.graph (update deps) (fun w => !(w root)) A (fun _ => true) L) c)
    (i : Fin (L + 1)) (x : LayeredWord m) :
    c i x ≤ reverseLabel deps root (L - i.val) x := by
  classical
  rw [← backwardCut_eq_reverseLabel deps root A]
  apply Bool.le_iff_imp.mpr
  intro yes
  apply decide_eq_true
  intro suffix
  have no := cut.rejects_reachesFinish suffix
  rw [no] at yes
  contradiction

private theorem first_period_contains_hit (signal : ℕ → Bool) {B p : ℕ} (nonzero : 0 < p)
    (period : ∀ t, B ≤ t → signal (t + p) = signal t)
    (t : ℕ) (hit : signal t = true) :
    ∃ j ≤ t, j < B + p ∧ signal j = true := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases early : t < B + p
    · exact ⟨t, le_rfl, early, hit⟩
    · let prev := t - p
      have next : prev + p = t := by dsimp [prev]; omega
      have since : B ≤ prev := by dsimp [prev]; omega
      have before : prev < t := by omega
      have still : signal prev = true := by rwa [← period prev since, next]
      obtain ⟨j, lePrev, bound, value⟩ := ih prev before still
      exact ⟨j, lePrev.trans before.le, bound, value⟩

/-- After one full period beyond the transient, every possible guard hit has
an earlier occurrence. This is a list of conjunctive tests with time thresholds. -/
theorem backwardCut_eq_bounded_rows (deps : Dependencies m) (root : Fin m)
    (A : LayeredWord m → Bool) {B p : ℕ} (nonzero : 0 < p)
    (period : ∀ t, B ≤ t → supportAfter deps (t + p) root = supportAfter deps t root)
    (i : Fin (L + 1)) (x : LayeredWord m) :
    backwardCut (GuardedOrbitCut.graph (update deps) (fun w => !(w root)) A
      (fun _ => true) L) i x =
      decide (∃ t < min L (B + p), t < L - i.val ∧
        conjunction (supportAfter deps t root) x = true) := by
  rw [backwardCut_eq_reverseLabel deps root A]
  unfold reverseLabel
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨t, inside, hit⟩
    let signal (j : ℕ) := conjunction (supportAfter deps j root) x
    have repeated (j : ℕ) (later : B ≤ j) : signal (j + p) = signal j := by
      simp only [signal, period j later]
    obtain ⟨j, le, bound, yes⟩ := first_period_contains_hit signal nonzero repeated t hit
    refine ⟨j, lt_min ?_ bound, lt_of_le_of_lt le inside, yes⟩
    exact lt_of_le_of_lt le (lt_of_lt_of_le inside (Nat.sub_le _ _))
  · rintro ⟨t, _, inside, yes⟩
    exact ⟨t, inside, yes⟩

def mask (S : Finset (Fin m)) : LayeredWord m := fun j => decide (j ∈ S)

def minimalTrue (f : LayeredWord m → Bool) (x : LayeredWord m) : Prop :=
  f x = true ∧ ∀ y, y ≤ x → f y = true → y = x

def positiveDnf {d : ℕ} (rows : Fin d → Finset (Fin m)) (x : LayeredWord m) : Bool :=
  decide (∃ t, conjunction (rows t) x = true)

theorem minimalTrue_is_row {d : ℕ} (rows : Fin d → Finset (Fin m)) {x : LayeredWord m}
    (minimal : minimalTrue (positiveDnf rows) x) : ∃ t, mask (rows t) = x := by
  obtain ⟨t, yes⟩ := of_decide_eq_true minimal.1
  refine ⟨t, minimal.2 _ ?_ ?_⟩
  · intro j
    apply Bool.le_iff_imp.mpr
    exact fun marked => (conjunction_true_iff _ _).mp yes j (of_decide_eq_true marked)
  · apply decide_eq_true
    refine ⟨t, (conjunction_true_iff _ _).mpr ?_⟩
    exact fun j hj => decide_eq_true hj

open scoped Classical in
theorem card_minimalTrue_le_rows {d : ℕ} (rows : Fin d → Finset (Fin m)) :
    (Finset.univ.filter (minimalTrue (positiveDnf rows))).card ≤ d := by
  classical
  have sub : Finset.univ.filter (minimalTrue (positiveDnf rows)) ⊆
      Finset.univ.image (mask ∘ rows) := by
    intro x hx
    obtain ⟨t, ht⟩ := minimalTrue_is_row rows (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (Finset.card_fin d))

end PEqualNP.ResolutionCover.SliceComparator.GuardedPeriodicCut
