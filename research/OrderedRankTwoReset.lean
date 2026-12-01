import Mathlib.Order.Monotone.Defs

namespace PEqualNP.ResolutionCover.OrderedRankTwoReset

universe u

variable {X : Type u}

def run (word : List (X → X)) (x : X) : X :=
  word.foldl (fun value step => step value) x

@[simp] theorem run_nil (x : X) : run ([] : List (X → X)) x = x := rfl

@[simp] theorem run_cons (f : X → X) (word : List (X → X)) (x : X) :
    run (f :: word) x = run word (f x) := rfl

@[simp] theorem run_append (first last : List (X → X)) (x : X) :
    run (first ++ last) x = run last (run first x) := by
  simp [run, List.foldl_append]

variable [LinearOrder X]

structure TwoImage (f : X → X) (lo hi : X) : Prop where
  ordered : lo < hi
  values : ∀ x, f x = lo ∨ f x = hi
  hasLo : ∃ x, f x = lo
  hasHi : ∃ x, f x = hi

theorem monotone_run (word : List (X → X)) (ordered : ∀ f ∈ word, Monotone f) :
    Monotone (run word) := by
  induction word with
  | nil => exact monotone_id
  | cons f rest ih =>
    exact (ih fun g member => ordered g (List.mem_cons_of_mem _ member)).comp
      (ordered f List.mem_cons_self)

/-- An order-preserving map between two ordered pairs transports ranks when
it does not merge the input pair. -/
theorem transport_pair {f : X → X} {lo hi nextLo nextHi : X} (mono : Monotone f)
    (ordered : lo < hi) (nextOrder : nextLo < nextHi)
    (left : f lo = nextLo ∨ f lo = nextHi)
    (right : f hi = nextLo ∨ f hi = nextHi)
    (distinct : f lo ≠ f hi) :
    f lo = nextLo ∧ f hi = nextHi := by
  have ascending := mono ordered.le
  rcases left with left | left <;> rcases right with right | right
  · exact (distinct (left.trans right.symm)).elim
  · exact ⟨left, right⟩
  · rw [left, right] at ascending
    exact (not_le_of_gt nextOrder ascending).elim
  · exact (distinct (left.trans right.symm)).elim

/-- If a product containing two reset factors still has rank at least two,
the first reset determines the ordinal and the last reset decodes it. -/
theorem two_resets {first last : X → X} {a b c d : X}
    (pre middle post : List (X → X))
    (firstImage : TwoImage first a b) (lastImage : TwoImage last c d)
    (orderedMiddle : ∀ f ∈ middle, Monotone f) (orderedLast : Monotone last)
    (keepsTwo : ∃ x y,
      run (pre ++ (first :: middle) ++ (last :: post)) x ≠
        run (pre ++ (first :: middle) ++ (last :: post)) y)
    (q : X) :
    run (pre ++ (first :: middle) ++ (last :: post)) q =
      run post (if first (run pre q) = a then c else d) := by
  let step := last ∘ run middle
  have distinct : step a ≠ step b := by
    intro equal
    obtain ⟨x, y, disagree⟩ := keepsTwo
    have same (z : X) : step (first (run pre z)) = step a := by
      rcases firstImage.values (run pre z) with low | high
      · rw [low]
      · rw [high, equal]
    apply disagree
    simp only [run_append, run_cons]
    exact congrArg (run post) ((same x).trans (same y).symm)
  obtain ⟨low, high⟩ := transport_pair
    (orderedLast.comp (monotone_run middle orderedMiddle))
    firstImage.ordered lastImage.ordered
    (lastImage.values (run middle a)) (lastImage.values (run middle b)) distinct
  simp only [run_append, run_cons]
  change run post (step (first (run pre q))) =
    run post (if first (run pre q) = a then c else d)
  rcases firstImage.values (run pre q) with left | right
  · rw [left, ite_eq_left rfl]
    exact congrArg (run post) low
  · rw [right, ite_eq_right firstImage.ordered.ne.symm]
    exact congrArg (run post) high

/-- With only one reset, apply the suffix directly to its two possible outputs. -/
theorem one_reset {reset : X → X} {a b : X} (pre post : List (X → X))
    (image : TwoImage reset a b) (q : X) :
    run (pre ++ (reset :: post)) q =
      (if reset (run pre q) = a then run post a else run post b) := by
  rcases image.values (run pre q) with left | right
  · simp [left]
  · simp [right, image.ordered.ne.symm]

end PEqualNP.ResolutionCover.OrderedRankTwoReset
