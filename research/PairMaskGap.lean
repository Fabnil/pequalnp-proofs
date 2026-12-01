import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.PairMaskGap

open PEqualNP.Outside.L_lib_823 (Cb)

abbrev Mask (m q : ℕ) := (Fin m × Fin q) → Bool

variable {m q k ell : ℕ}

def baselineWord (i : Fin m) : Mask m q := fun p => decide (p.1 = i)

def challengeWord (J : Finset (Fin m)) (excluded : Fin m → Finset (Fin q)) : Mask m q :=
  fun p => decide (p.1 ∈ J ∧ p.2 ∉ excluded p.1)

/-- The support determines the output whenever two inputs agree on its coordinates. -/
def ReadsOnly (F : Mask m q → Bool) (S : Finset (Fin m × Fin q)) : Prop :=
  ∀ X Y, (∀ p ∈ S, X p = Y p) → F X = F Y

def groupReads (S : Finset (Fin m × Fin q)) (i : Fin m) : Finset (Fin q) :=
  Finset.univ.filter (fun a => (i, a) ∈ S)

@[simp] theorem mem_groupReads (S : Finset (Fin m × Fin q)) (i : Fin m) (a : Fin q) :
    a ∈ groupReads S i ↔ (i, a) ∈ S := by
  simp [groupReads]

theorem card_eq_sum_card_groupReads (S : Finset (Fin m × Fin q)) :
    S.card = ∑ i, (groupReads S i).card := by
  calc
    S.card = (Finset.univ.filter (fun p => p ∈ S)).card := by simp
    _ = _ := by simp only [groupReads, Finset.card_filter, Fintype.sum_prod_type]

private theorem groupReads_nonempty_of_baselines {F : Mask m q → Bool}
    {S : Finset (Fin m × Fin q)} (reads : ReadsOnly F S)
    (rejectsZero : F (fun _ => false) = false)
    (acceptsBaseline : ∀ i, F (baselineWord i) = true) (i : Fin m) :
    (groupReads S i).Nonempty := by
  by_contra absent
  have same (p : Fin m × Fin q) (used : p ∈ S) : baselineWord i p = false := by
    apply decide_eq_false
    intro equal
    rcases p with ⟨j, a⟩
    change j = i at equal
    subst j
    exact absent ⟨a, (mem_groupReads S i a).mpr used⟩
  have equal := reads (baselineWord i) (fun _ => false) same
  rw [acceptsBaseline i, rejectsZero] at equal
  contradiction

/-- Rejecting zero and accepting each baseline force a read in every group. -/
theorem support_card_ge_of_baselines {F : Mask m q → Bool} {S : Finset (Fin m × Fin q)}
    (reads : ReadsOnly F S) (rejectsZero : F (fun _ => false) = false)
    (acceptsBaseline : ∀ i, F (baselineWord i) = true) : m ≤ S.card := by
  rw [card_eq_sum_card_groupReads]
  calc
    m = ∑ _ : Fin m, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.succ_le_of_lt
      (Finset.card_pos.mpr (groupReads_nonempty_of_baselines reads rejectsZero acceptsBaseline i))

private theorem sum_group_threshold (J : Finset (Fin m)) (ell : ℕ) :
    (∑ i : Fin m, (1 + if i ∈ J then ell else 0)) = m + ell * J.card := by
  have same : (Finset.univ.filter (fun i => i ∈ J)) = J := by
    ext i
    simp
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, same]
  simp [Nat.mul_comm]

/-- Rejecting zero and accepting every large challenge forces many read coordinates. -/
theorem support_card_ge_of_all_challenges {F : Mask m q → Bool} {S : Finset (Fin m × Fin q)}
    (k ell : ℕ) (range : k ≤ m) (reads : ReadsOnly F S)
    (rejectsZero : F (fun _ => false) = false)
    (acceptsBaseline : ∀ i, F (baselineWord i) = true)
    (acceptsChallenge : ∀ J excluded, k ≤ J.card → (∀ i ∈ J, (excluded i).card ≤ ell) →
      F (challengeWord J excluded) = true) :
    m + ell * (m - k + 1) ≤ S.card := by
  have covered := groupReads_nonempty_of_baselines reads rejectsZero acceptsBaseline
  let small := Finset.univ.filter (fun i : Fin m => (groupReads S i).card ≤ ell)
  have few : small.card < k := by
    by_contra tooMany
    have enough : k ≤ small.card := Nat.le_of_not_gt tooMany
    have eligible : ∀ i ∈ small, (groupReads S i).card ≤ ell :=
      fun i inside => (Finset.mem_filter.mp inside).2
    have same (p : Fin m × Fin q) (used : p ∈ S) :
        challengeWord small (groupReads S) p = false := by
      rcases p with ⟨i, a⟩
      apply decide_eq_false
      rintro ⟨_, outside⟩
      exact outside ((mem_groupReads S i a).mpr used)
    have equal := reads (challengeWord small (groupReads S)) (fun _ => false) same
    rw [acceptsChallenge small (groupReads S) enough eligible, rejectsZero] at equal
    contradiction
  let large := Finset.univ \ small
  have many : m - k + 1 ≤ large.card := by
    have remaining : large.card = m - small.card := by
      simp [large, Finset.card_sdiff_of_subset (Finset.subset_univ small)]
    omega
  have groupBound (i : Fin m) :
      1 + (if i ∈ large then ell else 0) ≤ (groupReads S i).card := by
    by_cases extra : i ∈ large
    · have scarce : i ∉ small := (Finset.mem_sdiff.mp extra).2
      have plenty : ¬ (groupReads S i).card ≤ ell := fun low =>
        scarce (Finset.mem_filter.mpr ⟨Finset.mem_univ _, low⟩)
      rw [ite_eq_left extra]
      omega
    · rw [ite_eq_right extra, Nat.add_zero]
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr (covered i))
  calc
    m + ell * (m - k + 1) ≤ m + ell * large.card :=
      Nat.add_le_add_left (Nat.mul_le_mul_left ell many) m
    _ = ∑ i, (1 + if i ∈ large then ell else 0) := (sum_group_threshold large ell).symm
    _ ≤ ∑ i, (groupReads S i).card := Finset.sum_le_sum fun i _ => groupBound i
    _ = S.card := (card_eq_sum_card_groupReads S).symm

def pins (symbols : Fin m → Finset (Fin q)) : Finset (Fin m × Fin q) :=
  Finset.univ.filter (fun p => p.2 ∈ symbols p.1)

@[simp] theorem mem_pins (symbols : Fin m → Finset (Fin q)) (i : Fin m) (a : Fin q) :
    (i, a) ∈ pins symbols ↔ a ∈ symbols i := by
  simp [pins]

theorem pins_card (symbols : Fin m → Finset (Fin q)) :
    (pins symbols).card = ∑ i, (symbols i).card := by
  have same (i : Fin m) : groupReads (pins symbols) i = symbols i := by ext a; simp
  simp only [card_eq_sum_card_groupReads (pins symbols), same]

def pinOr (S : Finset (Fin m × Fin q)) (X : Mask m q) : Bool :=
  decide (∃ p ∈ S, X p = true)

theorem pinOr_rejectsZero (S : Finset (Fin m × Fin q)) : pinOr S (fun _ => false) = false := by
  simp [pinOr]

theorem pinOr_pins_accepts_baseline (symbols : Fin m → Finset (Fin q))
    (nonempty : ∀ i, (symbols i).Nonempty) (i : Fin m) :
    pinOr (pins symbols) (baselineWord i) = true := by
  obtain ⟨a, chosen⟩ := nonempty i
  exact decide_eq_true ⟨(i, a), (mem_pins symbols i a).mpr chosen, by simp [baselineWord]⟩

theorem pinOr_pins_challenge_iff (symbols excluded : Fin m → Finset (Fin q)) (J : Finset (Fin m)) :
    pinOr (pins symbols) (challengeWord J excluded) = true ↔
      ∃ i ∈ J, ∃ a ∈ symbols i, a ∉ excluded i := by
  simp only [pinOr, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, a⟩, used, on⟩
    obtain ⟨inside, outside⟩ := of_decide_eq_true on
    exact ⟨i, inside, a, (mem_pins symbols i a).mp used, outside⟩
  · rintro ⟨i, inside, a, chosen, outside⟩
    exact ⟨(i, a), (mem_pins symbols i a).mpr chosen, decide_eq_true ⟨inside, outside⟩⟩

/-- A nonempty OR uses one fan-in-two gate per additional wire. -/
theorem cb_pinOr {S : Finset (Fin m × Fin q)} (nonempty : S.Nonempty) :
    Cb (Fin m × Fin q) (S.card - 1) (pinOr S) := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty nonempty).elim
  | @insert p S fresh ih =>
    by_cases prior : S.Nonempty
    · have count : 0 + (S.card - 1) + 1 ≤ (insert p S).card - 1 := by
        rw [Finset.card_insert_of_notMem fresh]
        have positive := Finset.card_pos.mpr prior
        omega
      apply (((Cb.var p).or (ih prior)).mono count).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, pinOr, decide_eq_true_eq, Finset.mem_insert]
      constructor
      · rintro (selected | ⟨u, used, on⟩)
        · exact ⟨p, Or.inl rfl, selected⟩
        · exact ⟨u, Or.inr used, on⟩
      · rintro ⟨u, rfl | used, on⟩
        · exact Or.inl on
        · exact Or.inr ⟨u, used, on⟩
    · have empty := Finset.not_nonempty_iff_eq_empty.mp prior
      subst S
      apply ((Cb.var p).mono (Nat.zero_le _)).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      simp [pinOr]

theorem cb_pinOr_pins (positive : 0 < m) (symbols : Fin m → Finset (Fin q))
    (covered : ∀ i, (symbols i).Nonempty) :
    Cb (Fin m × Fin q) ((∑ i, (symbols i).card) - 1) (pinOr (pins symbols)) := by
  let i : Fin m := ⟨0, positive⟩
  obtain ⟨a, chosen⟩ := covered i
  have nonempty : (pins symbols).Nonempty := ⟨(i, a), (mem_pins symbols i a).mpr chosen⟩
  simpa only [pins_card] using cb_pinOr nonempty

theorem cb_codeword_or (positive : 0 < m) (word : Fin m → Fin q) :
    Cb (Fin m × Fin q) (m - 1) (pinOr (pins fun i => {word i})) := by
  simpa using cb_pinOr_pins positive (fun i => {word i}) (fun i => ⟨word i, by simp⟩)

theorem codeword_or_challenge_iff (word : Fin m → Fin q)
    (excluded : Fin m → Finset (Fin q)) (J : Finset (Fin m)) :
    pinOr (pins fun i => {word i}) (challengeWord J excluded) = true ↔
      ∃ i ∈ J, word i ∉ excluded i := by
  simp [pinOr_pins_challenge_iff]

/-- With a large enough alphabet, an explicit OR attains the challenge support bound. -/
theorem exists_all_challenges_pinOr (k ell : ℕ) (kPos : 0 < k) (range : k ≤ m)
    (alphabet : ell + 1 ≤ q) :
    ∃ S : Finset (Fin m × Fin q), S.card = m + ell * (m - k + 1) ∧
      Cb (Fin m × Fin q) (m + ell * (m - k + 1) - 1) (pinOr S) ∧
      pinOr S (fun _ => false) = false ∧
      (∀ i, pinOr S (baselineWord i) = true) ∧
      ∀ J excluded, k ≤ J.card → (∀ i ∈ J, (excluded i).card ≤ ell) →
        pinOr S (challengeWord J excluded) = true := by
  obtain ⟨thick, _, thickCount⟩ := Finset.exists_subset_card_eq
    (show m - k + 1 ≤ (Finset.univ : Finset (Fin m)).card by simp; omega)
  obtain ⟨selected, _, selectedCount⟩ := Finset.exists_subset_card_eq
    (show ell + 1 ≤ (Finset.univ : Finset (Fin q)).card by simpa using alphabet)
  let first : Fin q := ⟨0, by omega⟩
  let symbols (i : Fin m) : Finset (Fin q) := if i ∈ thick then selected else {first}
  have more (i : Fin m) (inThick : i ∈ thick) : (symbols i).card = ell + 1 := by
    simp [symbols, inThick, selectedCount]
  have covered (i : Fin m) : (symbols i).Nonempty := by
    by_cases inThick : i ∈ thick
    · exact Finset.card_pos.mp (by rw [more i inThick]; omega)
    · exact ⟨first, by simp [symbols, inThick]⟩
  have count : (∑ i, (symbols i).card) = m + ell * (m - k + 1) := by
    calc
      _ = ∑ i, (1 + if i ∈ thick then ell else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases inThick : i ∈ thick
        · simp [more i inThick, inThick, Nat.add_comm]
        · simp [symbols, inThick]
      _ = _ := by rw [sum_group_threshold, thickCount]
  have positive : 0 < m := kPos.trans_le range
  refine ⟨pins symbols, (pins_card symbols).trans count, ?_,
    pinOr_rejectsZero _, pinOr_pins_accepts_baseline symbols covered, ?_⟩
  · simpa only [count] using cb_pinOr_pins positive symbols covered
  · intro J excluded large fits
    apply (pinOr_pins_challenge_iff _ _ _).mpr
    have overlap : ∃ i ∈ J, i ∈ thick := by
      by_contra absent
      have apart : Disjoint J thick := Finset.disjoint_left.mpr fun i inside inThick =>
        absent ⟨i, inside, inThick⟩
      have room : (J ∪ thick).card ≤ m := by simpa using Finset.card_le_univ (J ∪ thick)
      rw [Finset.card_union_of_disjoint apart, thickCount] at room
      omega
    obtain ⟨i, inside, inThick⟩ := overlap
    refine ⟨i, inside, ?_⟩
    by_contra absent
    have sub : symbols i ⊆ excluded i := by
      intro a pinned
      by_contra outside
      exact absent ⟨a, pinned, outside⟩
    have le := Finset.card_le_card sub
    rw [more i inThick] at le
    have atMost := fits i inside
    omega

end PEqualNP.ResolutionCover.SliceComparator.PairMaskGap
