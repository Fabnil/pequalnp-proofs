import NearFischerSaturatedRank

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n : ℕ}

private def supportBits (X : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => X i = true

private def bitsOfSupport (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

private theorem bitsOfSupport_supportBits (X : Fin n → Bool) :
    bitsOfSupport (supportBits X) = X := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [bitsOfSupport, supportBits]

private theorem hammingWeight_bitsOfSupport (S : Finset (Fin n)) :
    hammingWeight (bitsOfSupport S) = S.card := by
  have support : Finset.univ.filter (fun i => bitsOfSupport S i = true) = S := by
    ext i
    simp [bitsOfSupport]
  rw [hammingWeight, support]

private theorem supportBits_mono : Monotone (supportBits (n := n)) := by
  intro X Y order i member
  have one : X i = true := (Finset.mem_filter.mp member).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Bool.le_iff_imp.mp (order i)) one⟩

private theorem bitsOfSupport_mono : Monotone (bitsOfSupport (n := n)) := by
  intro S T included i
  apply Bool.le_iff_imp.mpr
  simpa [bitsOfSupport] using (show i ∈ S → i ∈ T from fun member => included member)

private noncomputable def initialSupport (S : Finset (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun i : Fin S.card => i.val < k)).map (S.orderEmbOfFin rfl).toEmbedding

private theorem initialSupport_mono (S : Finset (Fin n)) : Monotone (initialSupport S) := by
  intro i j order
  apply Finset.map_subset_map.mpr
  intro k member
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp member).2.trans_le order⟩

private theorem initialSupport_subset (S : Finset (Fin n)) (k : ℕ) : initialSupport S k ⊆ S := by
  intro i member
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp member
  exact S.orderEmbOfFin_mem rfl j

private theorem initialSupport_card (S : Finset (Fin n)) (k : ℕ) :
    (initialSupport S k).card = min S.card k := by
  simp only [initialSupport, Finset.card_map, Fin.card_filter_val_lt]

private theorem initialSupport_eq_self (S : Finset (Fin n)) {k : ℕ} (large : S.card ≤ k) :
    initialSupport S k = S := by
  apply Finset.eq_of_subset_of_card_le (initialSupport_subset S k)
  rw [initialSupport_card, min_eq_left large]

/-- A saturated increasing chain has one word at each weight up to its endpoint. -/
def HammingSaturatedChain (X : Fin n → Bool) (C : ℕ → Fin n → Bool) : Prop :=
  Monotone C ∧ C (hammingWeight X) = X ∧ ∀ k ≤ hammingWeight X, hammingWeight (C k) = k

theorem exists_hammingSaturatedChain_through {X Y : Fin n → Bool} (included : Y ≤ X) :
    ∃ C, HammingSaturatedChain X C ∧ C (hammingWeight Y) = Y := by
  let A := supportBits Y
  let B := supportBits X
  let R := B \ A
  have inside : A ⊆ B := supportBits_mono included
  have count : R.card + A.card = B.card := Finset.card_sdiff_add_card_eq_card inside
  have union : A ∪ R = B := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_of_subset inside
  let S (k : ℕ) := initialSupport A k ∪ initialSupport R (k-A.card)
  let C (k : ℕ) := bitsOfSupport (S k)
  have aWeight : hammingWeight Y = A.card := rfl
  have bWeight : hammingWeight X = B.card := rfl
  have sMono : Monotone S := by
    intro i j order
    exact Finset.union_subset_union (initialSupport_mono A order)
      (initialSupport_mono R (Nat.sub_le_sub_right order _))
  have atMiddle : S A.card = A := by
    have empty : initialSupport R 0 = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [initialSupport_card, min_zero]
    simp [S, initialSupport_eq_self A le_rfl, empty]
  have atEnd : S B.card = B := by
    change initialSupport A B.card ∪ initialSupport R (B.card-A.card) = B
    rw [initialSupport_eq_self A (by omega), initialSupport_eq_self R (by omega), union]
  have sSize (k) (within : k ≤ B.card) : (S k).card = k := by
    have disjoint : Disjoint (initialSupport A k) (initialSupport R (k-A.card)) :=
      Finset.disjoint_left.mpr (fun _ first second =>
        (Finset.mem_sdiff.mp (initialSupport_subset R _ second)).2 (initialSupport_subset A _ first))
    change (initialSupport A k ∪ initialSupport R (k-A.card)).card = k
    rw [Finset.card_union_of_disjoint disjoint, initialSupport_card, initialSupport_card]
    omega
  refine ⟨C, ⟨bitsOfSupport_mono.comp sMono, ?_, ?_⟩, ?_⟩
  · unfold C
    rw [bWeight, atEnd]
    exact bitsOfSupport_supportBits X
  · intro k inside
    rw [hammingWeight_bitsOfSupport]
    exact sSize k inside
  · unfold C
    rw [aWeight, atMiddle]
    exact bitsOfSupport_supportBits Y

/-- Even-weight parity, with an arbitrary verifier at one weight and
a fixed accepting value at a second weight. -/
def middleParity (middle high : ℕ) (accept : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Bool :=
  if hammingWeight X = middle then accept X
  else if hammingWeight X = high then true
  else decide (hammingWeight X % 2 = 0)

def HasFullParityChain (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Prop :=
  ∃ C, HammingSaturatedChain X C ∧
    ∀ k ≤ hammingWeight X, f (C k) = decide (k % 2 = 0)

/-- Before the forced higher layer, a full parity chain exists exactly
when the endpoint contains an accepted subset at the verifier's layer. -/
theorem fullParityChain_middleParity_iff {middle high : ℕ}
    (accept : (Fin n → Bool) → Bool) (X : Fin n → Bool)
    (even : middle % 2 = 0) (reachable : middle ≤ hammingWeight X)
    (below : hammingWeight X < high) :
    HasFullParityChain (middleParity middle high accept) X ↔
      ∃ Y, Y ≤ X ∧ hammingWeight Y = middle ∧ accept Y = true := by
  constructor
  · rintro ⟨C, ⟨chainMono, last, weights⟩, parity⟩
    refine ⟨C middle, ?_, weights _ reachable, ?_⟩
    · rw [← last]
      exact chainMono reachable
    · simpa [middleParity, weights _ reachable, even] using parity _ reachable
  · rintro ⟨Y, included, atWeight, accepted⟩
    obtain ⟨C, valid, through⟩ := exists_hammingSaturatedChain_through included
    refine ⟨C, valid, ?_⟩
    intro k within
    have wt := valid.2.2 k within
    by_cases middleHere : k = middle
    · subst k
      rw [← atWeight, through]
      simp [middleParity, atWeight, even, accepted]
    · have highLater : k ≠ high := by omega
      simp [middleParity, wt, middleHere, highLater]

/-- The forced odd layer rules out a full parity chain reaching it. -/
theorem no_fullParityChain_middleParity_of_high {middle high : ℕ}
    (accept : (Fin n → Bool) → Bool) (X : Fin n → Bool)
    (distinct : middle ≠ high) (oddHigh : high % 2 = 1)
    (reachesHigh : high ≤ hammingWeight X) :
    ¬ HasFullParityChain (middleParity middle high accept) X := by
  rintro ⟨C, valid, parity⟩
  simpa [middleParity, valid.2.2 high reachesHigh, distinct.symm, oddHigh] using parity high reachesHigh

/-- Merge the two rank values at cut and cut+1. -/
def nearFischerMergedRank (f : (Fin n → Bool) → Bool) (cut : ℕ) (X : Fin n → Bool) : ℕ :=
  if cut < nearFischerRank f X then nearFischerRank f X-1 else nearFischerRank f X

theorem nearFischerMergedRank_bounds (f : (Fin n → Bool) → Bool) (cut : ℕ) (X : Fin n → Bool) :
    nearFischerRank f X-1 ≤ nearFischerMergedRank f cut X ∧
      nearFischerMergedRank f cut X ≤ nearFischerRank f X := by
  unfold nearFischerMergedRank
  split <;> omega

theorem nearFischerMergedRank_lt (f : (Fin n → Bool) → Bool) {cut M : ℕ}
    (room : cut < M) (jCap : ∀ X, nearFischerRank f X ≤ M) (X : Fin n → Bool) :
    nearFischerMergedRank f cut X < M := by
  have cap := jCap X
  unfold nearFischerMergedRank
  split <;> omega

theorem nearFischerMergedRank_mono (f : (Fin n → Bool) → Bool) (cut : ℕ) :
    Monotone (nearFischerMergedRank f cut) := by
  intro X Y order
  have rank := nearFischerRank_mono f order
  unfold nearFischerMergedRank
  split <;> split <;> omega

theorem nearFischerMergedRank_lt_of_drop (f : (Fin n → Bool) → Bool) (cut : ℕ)
    (upperTrue : ∀ X, nearFischerRank f X = cut+1 → f X = true)
    {X Y : Fin n → Bool} (order : X ≤ Y) (one : f X = true) (zero : f Y = false) :
    nearFischerMergedRank f cut X < nearFischerMergedRank f cut Y := by
  have rises := nearFischerRank_lt_of_drop f order one zero
  have notUpper : nearFischerRank f Y ≠ cut+1 := by
    intro rank
    simpa [zero] using upperTrue Y rank
  unfold nearFischerMergedRank
  split <;> split <;> omega

/-- With a forced odd layer at 2*cut+1, the next weight rank is
entirely accepting and merging it into cut preserves rises on drops. -/
theorem middleParity_eq_true_of_nextRank {middle cut : ℕ}
    (accept : (Fin n → Bool) → Bool) (before : middle < 2*cut+1)
    (bottom : middleParity middle (2*cut+1) accept (fun _ => false) = true)
    (X : Fin n → Bool)
    (atRank : nearFischerRank (middleParity middle (2*cut+1) accept) X = cut+1) :
    middleParity middle (2*cut+1) accept X = true := by
  let f := middleParity middle (2*cut+1) accept
  change f X = true
  cases val : f X
  · change nearFischerRank f X = cut+1 at atRank
    have offset : nearFischerOffset f = 1 := congrArg Bool.toNat bottom
    have value : (f X).toNat = 0 := congrArg Bool.toNat val
    rw [nearFischerRank, offset, value, Nat.sub_zero] at atRank
    have choices : hammingWeight X = 2*cut+1 ∨ hammingWeight X = 2*cut+2 := by omega
    rcases choices with oddWeight | evenWeight
    · have high : f X = true := by simp [f, middleParity, oddWeight, before.ne']
      exact Bool.noConfusion (val.symm.trans high)
    · have different : 2*cut+2 ≠ middle := by omega
      have even : (2*cut+2) % 2 = 0 := by omega
      have yes : f X = true := by simp [f, middleParity, evenWeight, different, even]
      exact Bool.noConfusion (val.symm.trans yes)
  · rfl

end PEqualNP.ResolutionCover.SliceComparator
