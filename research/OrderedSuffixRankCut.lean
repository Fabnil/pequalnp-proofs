import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedSuffixRankCut

variable {X : Type}

def run (steps : List (X → X)) (q : X) : X :=
  steps.foldl (fun state step => step state) q

@[simp] theorem run_append (left right : List (X → X)) (q : X) :
    run (left ++ right) q = run right (run left q) := by
  simp [run, List.foldl_append]

def interval (steps : List (X → X)) (a t : ℕ) (q : X) : X :=
  run ((steps.drop a).take (t - a)) q

@[simp] theorem interval_self (steps : List (X → X)) (a : ℕ) (q : X) :
    interval steps a a q = q := by simp [interval, run]

theorem interval_next {steps : List (X → X)} {a t : ℕ} (le : a ≤ t)
    (bound : t < steps.length) (q : X) :
    interval steps a (t + 1) q = (steps[t]'bound) (interval steps a t q) := by
  have tailBound : t - a < (steps.drop a).length := by
    simp only [List.length_drop]
    omega
  have succIndex : t + 1 - a = (t - a) + 1 := by omega
  have dropIndex : a + (t - a) = t := by omega
  simp [interval, succIndex, List.take_succ_eq_append_getElem tailBound, run,
    List.foldl_append, dropIndex]

variable [DecidableEq X] [Fintype X]

def suffixImage (steps : List (X → X)) (a : ℕ) : Finset X :=
  Finset.univ.image (run (steps.drop a))

def terminalImage (steps : List (X → X)) (starts : Finset X) : Finset X :=
  starts.image (run steps)

theorem terminalImage_subset_suffixImage (steps : List (X → X)) (starts : Finset X)
    (a : ℕ) : terminalImage steps starts ⊆ suffixImage steps a := by
  intro y member
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp member
  apply Finset.mem_image.mpr
  refine ⟨run (steps.take a) q, Finset.mem_univ _, ?_⟩
  rw [← run_append, List.take_append_drop]
  exact hq

/-- A small suffix image is exhausted by terminal states reached from starts. -/
theorem suffixImage_eq_terminalImage {steps : List (X → X)} {starts : Finset X}
    {a r : ℕ} (enough : r ≤ (terminalImage steps starts).card)
    (small : (suffixImage steps a).card ≤ r) :
    suffixImage steps a = terminalImage steps starts :=
  (Finset.eq_of_subset_of_card_le (terminalImage_subset_suffixImage steps starts a)
    (small.trans enough)).symm

theorem suffix_rank_large_of_forbidden {steps : List (X → X)} {starts forbidden : Finset X}
    {a r : ℕ} (enough : r ≤ (terminalImage steps starts).card)
    (safe : Disjoint (terminalImage steps starts) forbidden)
    (hits : ∃ q, run (steps.drop a) q ∈ forbidden) : r < (suffixImage steps a).card := by
  by_contra! small
  obtain ⟨q, hq⟩ := hits
  have member : run (steps.drop a) q ∈ suffixImage steps a :=
    Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  rw [suffixImage_eq_terminalImage enough small] at member
  exact (Finset.disjoint_left.mp safe) member hq

def suffixCut (steps : List (X → X)) (a t : ℕ) : Finset X :=
  if t ≤ a then Finset.univ else Finset.univ.image (interval steps a t)

structure IsCut (steps : List (X → X)) (starts forbidden : Finset X)
    (cut : ℕ → Finset X) : Prop where
  accepts : starts ⊆ cut 0
  rejects : Disjoint (cut steps.length) forbidden
  step : ∀ (t : ℕ) (bound : t < steps.length) {q : X},
    q ∈ cut t → (steps[t]'bound) q ∈ cut (t + 1)

/-- Accept all states up to a small suffix, then accept its prefix image. -/
theorem suffixCut_valid {steps : List (X → X)} {starts forbidden : Finset X} {a r : ℕ}
    (bound : a < steps.length)
    (enough : r ≤ (terminalImage steps starts).card)
    (small : (suffixImage steps a).card ≤ r)
    (safe : Disjoint (terminalImage steps starts) forbidden) :
    IsCut steps starts forbidden (suffixCut steps a) := by
  constructor
  · simp [suffixCut]
  · rw [suffixCut, ite_eq_right (Nat.not_le_of_lt bound)]
    have final : interval steps a steps.length = run (steps.drop a) := by
      funext q
      simp only [interval, ← List.length_drop, List.take_length]
    rw [final]
    change Disjoint (suffixImage steps a) forbidden
    rwa [suffixImage_eq_terminalImage enough small]
  · intro t tBound q allowed
    by_cases before : t + 1 ≤ a
    · simp [suffixCut, before]
    · rw [suffixCut, ite_eq_right before]
      have le : a ≤ t := by omega
      have prior : q ∈ (Finset.univ : Finset X).image (interval steps a t) := by
        by_cases same : a = t
        · subst t
          exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, interval_self steps a q⟩
        · simpa [suffixCut, show ¬ t ≤ a by omega] using allowed
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp prior
      exact Finset.mem_image.mpr
        ⟨z, Finset.mem_univ _, by rw [interval_next le tBound, hz]⟩

/-- Every prefix of the remaining suffix meets the same lower rank promise. -/
theorem interval_rank_ge_suffix_rank (steps : List (X → X)) (a t : ℕ) :
    (suffixImage steps a).card ≤ ((Finset.univ : Finset X).image (interval steps a t)).card := by
  let post := (steps.drop a).drop (t - a)
  have factor : run (steps.drop a) = run post ∘ interval steps a t := by
    funext q
    change run (steps.drop a) q =
      run ((steps.drop a).drop (t - a)) (run ((steps.drop a).take (t - a)) q)
    rw [← run_append, List.take_append_drop]
  unfold suffixImage
  rw [factor, ← Finset.image_image]
  exact Finset.card_image_le

theorem suffixImage_mono (steps : List (X → X)) {a t : ℕ} (bound : a ≤ t) :
    suffixImage steps a ⊆ suffixImage steps t := by
  intro y member
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp member
  have dropEq : (steps.drop a).drop (t - a) = steps.drop t := by
    rw [List.drop_drop]
    congr 1
    omega
  apply Finset.mem_image.mpr
  refine ⟨interval steps a t q, Finset.mem_univ _, ?_⟩
  rw [← dropEq, interval, ← run_append, List.take_append_drop]
  exact hq

end PEqualNP.ResolutionCover.SliceComparator.OrderedSuffixRankCut
