import Std

namespace PEqualNP.Research.TwoOrderLeading

def compatible {n : Nat} (forced : Fin n → Option Bool) (word : Fin n → Bool) : Prop :=
  ∀ i b, forced i = some b → word i = b

/-- An allowed leading one can be realized exactly when its bit can be one
and no earlier bit is forced to be one. -/
theorem can_choose_leading {n : Nat} (forced : Fin n → Option Bool) (allowed : Fin n → Prop) :
    (∃ word : Fin n → Bool, compatible forced word ∧
      ∃ j, allowed j ∧ word j = true ∧ ∀ i < j, word i = false) ↔
    ∃ j, allowed j ∧ forced j ≠ some false ∧ ∀ i < j, forced i ≠ some true := by
  classical
  constructor
  · rintro ⟨word, hCompatible, j, hj, one, earlier⟩
    refine ⟨j, hj, ?_, ?_⟩
    · intro forcedZero
      have zero := hCompatible j false forcedZero
      rw [zero] at one
      contradiction
    · intro i hi forcedOne
      have zero := earlier i hi
      rw [hCompatible i true forcedOne] at zero
      contradiction
  · rintro ⟨j, hj, canOne, canZero⟩
    let word : Fin n → Bool := fun i => if i = j then true else (forced i).getD false
    refine ⟨word, ?_, j, hj, by simp [word], ?_⟩
    · intro i b h
      by_cases same : i = j
      · subst i
        cases b
        · exact (canOne h).elim
        · simp [word]
      · simp [word, same, h]
    · intro i hi
      have different : i ≠ j := by
        intro same
        subst i
        exact Nat.lt_irrefl _ hi
      have permitted := canZero i hi
      cases h : forced i with
      | none => simp [word, different, h]
      | some b =>
        cases b
        · simp [word, different, h]
        · exact (permitted h).elim

/-- The first true bit, in the supplied indexing order, is at i. -/
def leading {n : Nat} (word : Fin n → Bool) (i : Fin n) : Prop :=
  word i = true ∧ ∀ k < i, word k = false

/-- Coordinates forced on x XOR r by fixing the first true bit of x. -/
def translatedForced {n : Nat} (r : Fin n → Bool) (i p : Fin n) : Option Bool :=
  if p < i then some (r p) else if p = i then some (!r p) else none

private theorem xor_same (b : Bool) : Bool.xor b b = false := by
  cases b <;> rfl

private theorem xor_negated_same (b : Bool) : Bool.xor (!b) b = true := by
  cases b <;> rfl

private theorem xor_cancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

/-- With the alpha leading coordinate fixed, the beta-reindexed translate
is precisely a word compatible with the corresponding forced coordinates. -/
theorem translate_leading_iff_compatible {n : Nat}
    (atBeta betaRank : Fin n → Fin n)
    (rank_at : ∀ k, betaRank (atBeta k) = k)
    (at_rank : ∀ p, atBeta (betaRank p) = p)
    (r y : Fin n → Bool) (i : Fin n) :
    (∃ x : Fin n → Bool, leading x i ∧
      ∀ k, Bool.xor (x (atBeta k)) (r (atBeta k)) = y k) ↔
    compatible (fun k => translatedForced r i (atBeta k)) y := by
  constructor
  · rintro ⟨x, hx, hy⟩ k b hb
    change translatedForced r i (atBeta k) = some b at hb
    rw [← hy k]
    by_cases before : atBeta k < i
    · have forcedBit : r (atBeta k) = b := by
        simpa [translatedForced, before] using hb
      rw [hx.2 (atBeta k) before, ← forcedBit]
      cases r (atBeta k) <;> rfl
    · by_cases same : atBeta k = i
      · have forcedBit : (!r (atBeta k)) = b := by
          simpa [translatedForced, before, same] using hb
        have one : x (atBeta k) = true := by
          simpa [same] using hx.1
        rw [one, ← forcedBit]
        cases r (atBeta k) <;> rfl
      · simp [translatedForced, before, same] at hb
  · intro hy
    let x : Fin n → Bool := fun p => Bool.xor (y (betaRank p)) (r p)
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · have hb : translatedForced r i (atBeta (betaRank i)) = some (!r i) := by
        simp [translatedForced, at_rank i]
      have eq := hy (betaRank i) (!r i) hb
      change Bool.xor (y (betaRank i)) (r i) = true
      rw [eq, xor_negated_same]
    · intro p before
      have hb : translatedForced r i (atBeta (betaRank p)) = some (r p) := by
        simp [translatedForced, at_rank p, before]
      have eq := hy (betaRank p) (r p) hb
      change Bool.xor (y (betaRank p)) (r p) = false
      rw [eq, xor_same]
    · intro k
      change Bool.xor (Bool.xor (y (betaRank (atBeta k))) (r (atBeta k)))
        (r (atBeta k)) = y k
      rw [rank_at k, xor_cancel]

/-- Exact compatibility of the two leading-coordinate sets under translation.
Alpha uses the raw order. Beta is any permutation of the raw coordinates. -/
theorem two_order_leading_iff {n : Nat}
    (atBeta betaRank : Fin n → Fin n)
    (rank_at : ∀ k, betaRank (atBeta k) = k)
    (at_rank : ∀ p, atBeta (betaRank p) = p)
    (r : Fin n → Bool) (C D : Fin n → Prop) :
    (∃ x : Fin n → Bool,
      (∃ i, C i ∧ leading x i) ∧
      (∃ j, D j ∧ leading (fun k => Bool.xor (x (atBeta k)) (r (atBeta k))) j)) ↔
    (∃ i, C i ∧ ∃ j, D j ∧
      translatedForced r i (atBeta j) ≠ some false ∧
        ∀ k < j, translatedForced r i (atBeta k) ≠ some true) := by
  constructor
  · rintro ⟨x, ⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩
    let y : Fin n → Bool := fun k => Bool.xor (x (atBeta k)) (r (atBeta k))
    have hCompatible :=
      (translate_leading_iff_compatible atBeta betaRank rank_at at_rank r y i).mp
        ⟨x, hx, fun _ => rfl⟩
    have hCandidate := (can_choose_leading (fun k => translatedForced r i (atBeta k)) D).mp
      ⟨y, hCompatible, j, hj, hy.1, hy.2⟩
    exact ⟨i, hi, hCandidate⟩
  · rintro ⟨i, hi, hCandidate⟩
    obtain ⟨y, hCompatible, j, hj, one, earlier⟩ :=
      (can_choose_leading (fun k => translatedForced r i (atBeta k)) D).mpr hCandidate
    obtain ⟨x, hx, eq⟩ :=
      (translate_leading_iff_compatible atBeta betaRank rank_at at_rank r y i).mpr
        hCompatible
    refine ⟨x, ⟨i, hi, hx⟩, j, hj, ?_, ?_⟩
    · simpa only [eq j] using one
    · intro k before
      simpa only [eq k] using earlier k before

/-- After the first forced one, no coordinate can lead. Before it exactly the
free coordinates can lead. -/
theorem leading_word_iff_before_first_forced_one {n : Nat}
    (forced : Fin n → Option Bool) (D : Fin n → Prop) (first : Fin n)
    (one : forced first = some true)
    (earliest : ∀ k < first, forced k ≠ some true) :
    (∃ y : Fin n → Bool, compatible forced y ∧ ∃ j, D j ∧ leading y j) ↔
    D first ∨ ∃ j < first, D j ∧ forced j = none := by
  have equivalent :
      (∃ y : Fin n → Bool, compatible forced y ∧ ∃ j, D j ∧ leading y j) ↔
        ∃ j, D j ∧ forced j ≠ some false ∧ ∀ k < j, forced k ≠ some true := by
    exact can_choose_leading forced D
  rw [equivalent]
  constructor
  · rintro ⟨j, hD, canBeOne, canBeZero⟩
    have order : j < first ∨ j = first ∨ first < j := by omega
    rcases order with earlier | same | later
    · right
      refine ⟨j, earlier, hD, ?_⟩
      cases h : forced j with
      | none => rfl
      | some b =>
        cases b
        · exact (canBeOne h).elim
        · exact (earliest j earlier h).elim
    · exact Or.inl (same ▸ hD)
    · exact (canBeZero first later one).elim
  · rintro (hD | ⟨j, earlier, hD, free⟩)
    · exact ⟨first, hD, by simp [one], earliest⟩
    · exact ⟨j, hD, by simp [free], fun k before => earliest k (by omega)⟩

/-- Without a forced one, precisely the free coordinates can lead. -/
theorem leading_word_iff_no_forced_one {n : Nat}
    (forced : Fin n → Option Bool) (D : Fin n → Prop)
    (none : ∀ k, forced k ≠ some true) :
    (∃ y : Fin n → Bool, compatible forced y ∧ ∃ j, D j ∧ leading y j) ↔
    ∃ j, D j ∧ forced j = Option.none := by
  have equivalent :
      (∃ y : Fin n → Bool, compatible forced y ∧ ∃ j, D j ∧ leading y j) ↔
        ∃ j, D j ∧ forced j ≠ some false ∧ ∀ k < j, forced k ≠ some true := by
    exact can_choose_leading forced D
  rw [equivalent]
  constructor
  · rintro ⟨j, hD, canBeOne, _⟩
    refine ⟨j, hD, ?_⟩
    cases h : forced j with
    | none => rfl
    | some b =>
      cases b
      · exact (canBeOne h).elim
      · exact (none j h).elim
  · rintro ⟨j, hD, free⟩
    exact ⟨j, hD, by simp [free], fun k _ => none k⟩

/-- Obstruction for one alpha stratum: its first forced beta one is
disallowed, and every earlier free beta coordinate is disallowed. -/
theorem fixed_alpha_avoids_beta_iff {n : Nat}
    (atBeta betaRank : Fin n → Fin n)
    (rank_at : ∀ k, betaRank (atBeta k) = k)
    (at_rank : ∀ p, atBeta (betaRank p) = p)
    (r : Fin n → Bool) (D : Fin n → Prop) (i first : Fin n)
    (one : translatedForced r i (atBeta first) = some true)
    (earliest : ∀ k < first, translatedForced r i (atBeta k) ≠ some true) :
    (¬ ∃ x : Fin n → Bool, leading x i ∧
      ∃ j, D j ∧ leading (fun k => Bool.xor (x (atBeta k)) (r (atBeta k))) j) ↔
    ¬ D first ∧ ∀ j < first, translatedForced r i (atBeta j) = none → ¬ D j := by
  have equivalent :
      (∃ x : Fin n → Bool, leading x i ∧
        ∃ j, D j ∧ leading (fun k => Bool.xor (x (atBeta k)) (r (atBeta k))) j) ↔
      (∃ y : Fin n → Bool, compatible (fun k => translatedForced r i (atBeta k)) y ∧
        ∃ j, D j ∧ leading y j) := by
    constructor
    · rintro ⟨x, hx, j, hD, hy⟩
      let y : Fin n → Bool := fun k => Bool.xor (x (atBeta k)) (r (atBeta k))
      have hCompatible :=
        (translate_leading_iff_compatible atBeta betaRank rank_at at_rank r y i).mp
          ⟨x, hx, fun _ => rfl⟩
      exact ⟨y, hCompatible, j, hD, hy⟩
    · rintro ⟨y, hy, j, hD, oneY, earlierY⟩
      obtain ⟨x, hx, eq⟩ :=
        (translate_leading_iff_compatible atBeta betaRank rank_at at_rank r y i).mpr hy
      refine ⟨x, hx, j, hD, ?_, ?_⟩
      · simpa only [eq j] using oneY
      · intro k before
        simpa only [eq k] using earlierY k before
  rw [equivalent, leading_word_iff_before_first_forced_one
    (fun k => translatedForced r i (atBeta k)) D first one earliest]
  constructor
  · intro h
    refine ⟨fun hD => h (Or.inl hD), ?_⟩
    intro j before free hD
    exact h (Or.inr ⟨j, before, hD, free⟩)
  · rintro ⟨notD, earlier⟩ (hD | ⟨j, before, hD, free⟩)
    · exact notD hD
    · exact earlier j before free hD

#print axioms two_order_leading_iff
#print axioms leading_word_iff_before_first_forced_one
#print axioms leading_word_iff_no_forced_one
#print axioms fixed_alpha_avoids_beta_iff

end PEqualNP.Research.TwoOrderLeading
