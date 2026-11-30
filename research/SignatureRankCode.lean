import NotTranscript

namespace PEqualNP.ResolutionCover.SliceComparator.NotTranscript

/-- Read the first transcript entry as the most significant bit. -/
def transcriptRank : List Bool → ℕ
  | [] => 0
  | b :: bits => b.toNat * 2^bits.length + transcriptRank bits

theorem transcriptRank_lt (bits : List Bool) : transcriptRank bits < 2^bits.length := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    simp only [transcriptRank, List.length_cons, pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega

/-- Leading zeros are retained, so every value below 2^r has an r-bit code. -/
def transcriptCode : ℕ → ℕ → List Bool
  | 0, _ => []
  | r+1, i =>
    if 2^r ≤ i then true :: transcriptCode r (i-2^r) else false :: transcriptCode r i

@[simp] theorem transcriptCode_length (r i : ℕ) : (transcriptCode r i).length = r := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    unfold transcriptCode
    split <;> simp [ih]

theorem transcriptRank_code (r i : ℕ) (room : i < 2^r) : transcriptRank (transcriptCode r i) = i := by
  induction r generalizing i with
  | zero =>
    change 0 = i
    simp at room
    omega
  | succ r ih =>
    rw [pow_succ] at room
    unfold transcriptCode
    split <;> rename_i high
    · simp only [transcriptRank, transcriptCode_length]
      rw [ih _ (by omega)]
      change 1*2^r + (i-2^r) = i
      omega
    · simp only [transcriptRank, transcriptCode_length]
      rw [ih _ (by omega)]
      simp [Bool.toNat]

theorem transcriptRank_surjective (r i : ℕ) (room : i < 2^r) :
    ∃ bits : List Bool, bits.length = r ∧ transcriptRank bits = i :=
  ⟨transcriptCode r i, transcriptCode_length r i, transcriptRank_code r i room⟩

theorem transcriptRank_cons_lt_iff {a b : Bool} {as bs : List Bool} (same : as.length = bs.length) :
    transcriptRank (a :: as) < transcriptRank (b :: bs) ↔
      (a = false ∧ b = true) ∨ (a = b ∧ transcriptRank as < transcriptRank bs) := by
  have left := transcriptRank_lt as
  have right := transcriptRank_lt bs
  rw [same] at left
  cases a <;> cases b <;> simp [transcriptRank, Bool.toNat, same] <;> omega

theorem transcriptRank_cons_eq_iff {a b : Bool} {as bs : List Bool} (same : as.length = bs.length) :
    transcriptRank (a :: as) = transcriptRank (b :: bs) ↔ a = b ∧ transcriptRank as = transcriptRank bs := by
  have left := transcriptRank_lt as
  have right := transcriptRank_lt bs
  rw [same] at left
  cases a <;> cases b <;> simp [transcriptRank, Bool.toNat, same] <;> omega

theorem transcriptRank_eq_iff_of_length {as bs : List Bool} (same : as.length = bs.length) :
    transcriptRank as = transcriptRank bs ↔ as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at same
    | cons b bs =>
      have rest : as.length = bs.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using same
      rw [transcriptRank_cons_eq_iff rest, ih rest, List.cons.injEq]

theorem transcriptCode_rank (bits : List Bool) : transcriptCode bits.length (transcriptRank bits) = bits :=
  (transcriptRank_eq_iff_of_length (transcriptCode_length _ _)).mp
    (transcriptRank_code _ _ (transcriptRank_lt bits))

private theorem transcriptRank_not_sum (bits : List Bool) :
    transcriptRank (bits.map Bool.not) + transcriptRank bits + 1 = 2^bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    simp only [List.map_cons, transcriptRank, List.length_map, List.length_cons, pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega

theorem transcriptRank_complement (bits : List Bool) :
    transcriptRank (bits.map Bool.not) = 2^bits.length-1-transcriptRank bits := by
  have sum := transcriptRank_not_sum bits
  omega

/-- The monotone comparison fold detects strict lexicographic dominance
of the probes or returns the tie bit on equal transcripts. -/
theorem compareTranscript_eq_of_length {pattern probes : List Bool}
    (same : pattern.length = probes.length) (tail : Bool) :
    compareTranscript probes pattern tail =
      (decide (transcriptRank pattern < transcriptRank probes) ||
        (decide (transcriptRank pattern = transcriptRank probes) && tail)) := by
  induction pattern generalizing probes with
  | nil => cases probes <;> simp_all [compareTranscript, transcriptRank]
  | cons b pattern ih =>
    cases probes with
    | nil => simp at same
    | cons p probes =>
      have rest : pattern.length = probes.length := by
        simpa only [List.length_cons, Nat.add_right_cancel_iff] using same
      simp only [compareTranscript, ih rest, transcriptRank_cons_lt_iff rest, transcriptRank_cons_eq_iff rest]
      cases b <;> cases p <;> simp

end PEqualNP.ResolutionCover.SliceComparator.NotTranscript
