import Mathlib

namespace PEqualNP.Research.ThresholdPeakSchedule

def signedPair (value : ℤ) : List ℤ :=
  if value = -1 then [-1, -1] else if value = 0 then [1, -1] else [1, 1]

def slotScan (terms : List ℤ) : List ℤ := terms.flatMap signedPair

def base (terms : List ℤ) : List ℤ := List.replicate (2 * terms.length) 1 ++ slotScan terms

def forward (terms : List ℤ) : List ℤ :=
  base terms ++ List.replicate (2 * terms.length + 1) 1

def excursion (terms : List ℤ) : List ℤ :=
  forward terms ++ (forward terms).reverse.map Neg.neg

def height (word : List ℤ) (layer : ℕ) : ℤ := (word.take layer).sum

private theorem pair_length (value : ℤ) : (signedPair value).length = 2 := by
  by_cases hn : value = -1
  · simp [signedPair, hn]
  · by_cases hz : value = 0 <;> simp [signedPair, hn, hz]

private theorem pair_unit {value step : ℤ} (h : step ∈ signedPair value) :
    -1 ≤ step ∧ step ≤ 1 := by
  unfold signedPair at h
  split at h
  · simp at h
    omega
  · split at h <;> simp at h <;> omega

private theorem pair_sum {value : ℤ} (h : -1 ≤ value ∧ value ≤ 1) :
    (signedPair value).sum = 2 * value := by
  by_cases hn : value = -1
  · simp [signedPair, hn]
  · by_cases hz : value = 0
    · simp [signedPair, hz]
    · have hp : value = 1 := by omega
      simp [signedPair, hp]

private theorem scan_length (terms : List ℤ) : (slotScan terms).length = 2 * terms.length := by
  induction terms with
  | nil => rfl
  | cons value tail ih =>
      change ((signedPair value) ++ slotScan tail).length = 2 * (tail.length + 1)
      simp only [List.length_append, pair_length, ih]
      omega

private theorem scan_unit (terms : List ℤ) :
    ∀ step ∈ slotScan terms, -1 ≤ step ∧ step ≤ 1 := by
  intro step hs
  obtain ⟨value, _, hstep⟩ := List.mem_flatMap.mp hs
  exact pair_unit hstep

private theorem scan_sum (terms : List ℤ)
    (h : ∀ value ∈ terms, -1 ≤ value ∧ value ≤ 1) :
    (slotScan terms).sum = 2 * terms.sum := by
  induction terms with
  | nil => simp [slotScan]
  | cons value tail ih =>
      change (signedPair value ++ slotScan tail).sum = 2 * (value + tail.sum)
      rw [List.sum_append, pair_sum (h value (by simp)), ih]
      · omega
      · exact fun x hx => h x (by simp [hx])

private theorem sum_bounds (word : List ℤ) (h : ∀ s ∈ word, -1 ≤ s ∧ s ≤ 1) :
    -(word.length : ℤ) ≤ word.sum ∧ word.sum ≤ word.length := by
  induction word with
  | nil => simp
  | cons step tail ih =>
      have hs := h step (by simp)
      have ht := ih (fun x hx => h x (by simp [hx]))
      simp only [List.sum_cons, List.length_cons, Int.natCast_succ]
      omega

private theorem base_length (terms : List ℤ) : (base terms).length = 4 * terms.length := by
  simp [base, scan_length]
  omega

private theorem base_height_bounds (terms : List ℤ) (j : ℕ) :
    0 ≤ height (base terms) j ∧ height (base terms) j ≤ 4 * (terms.length : ℤ) := by
  rw [height, base, List.take_append]
  simp only [List.take_replicate, List.length_replicate, List.sum_append, List.sum_replicate]
  have hs := sum_bounds ((slotScan terms).take (j - 2 * terms.length))
    (fun x hx => scan_unit terms x (List.mem_of_mem_take hx))
  have hlen : ((slotScan terms).take (j - 2 * terms.length)).length ≤ 2 * terms.length := by
    rw [List.length_take, scan_length]
    exact min_le_right ..
  by_cases h : j ≤ 2 * terms.length
  · simp [min_eq_left h, Nat.sub_eq_zero_of_le h]
    omega
  · rw [min_eq_right (by omega : 2 * terms.length ≤ j)]
    norm_num
    omega

theorem forward_endpoint (terms : List ℤ)
    (h : ∀ value ∈ terms, -1 ≤ value ∧ value ≤ 1) :
    (forward terms).sum = 4 * (terms.length : ℤ) + 1 + 2 * terms.sum := by
  simp [forward, base, scan_sum terms h]
  omega

theorem forward_height_bounds (terms : List ℤ) (j : ℕ) :
    0 ≤ height (forward terms) j ∧ height (forward terms) j ≤ 6 * (terms.length : ℤ) + 1 := by
  by_cases hj : j ≤ (base terms).length
  · rw [height, forward, List.take_append_of_le_length hj]
    have hb := base_height_bounds terms j
    simpa only [height] using And.intro hb.1 (hb.2.trans (by omega))
  · have hb := base_height_bounds terms (base terms).length
    simp only [height, List.take_length] at hb
    have ht : 0 ≤ ((min (j - (base terms).length) (2 * terms.length + 1) : ℕ) : ℤ) :=
      Int.natCast_nonneg _
    have hmax := min_le_right (j - (base terms).length) (2 * terms.length + 1)
    have hfull : (base terms).take j = base terms := List.take_of_length_le (by omega)
    rw [height, forward, List.take_append, hfull]
    simp only [List.take_replicate, List.sum_append, List.sum_replicate]
    norm_num
    omega

theorem forward_reaches_threshold_iff (terms : List ℤ)
    (h : ∀ value ∈ terms, -1 ≤ value ∧ value ≤ 1) :
    (∃ j ≤ (forward terms).length, 4 * (terms.length : ℤ) + 2 ≤ height (forward terms) j)
      ↔ 0 < terms.sum := by
  constructor
  · rintro ⟨j, _, hj⟩
    by_cases hbase : j ≤ (base terms).length
    · rw [height, forward, List.take_append_of_le_length hbase] at hj
      have hb := (base_height_bounds terms j).2
      rw [height] at hb
      omega
    · have hfull : (base terms).take j = base terms := List.take_of_length_le (by omega)
      have hmax := min_le_right (j - (base terms).length) (2 * terms.length + 1)
      rw [height, forward, List.take_append, hfull] at hj
      simp only [List.take_replicate, List.sum_append, List.sum_replicate] at hj
      have hend := forward_endpoint terms h
      simp only [forward, List.sum_append, List.sum_replicate] at hend
      norm_num at hj hend
      omega
  · intro hp
    use (forward terms).length, le_rfl
    rw [height, List.take_length, forward_endpoint terms h]
    omega

private theorem sum_map_neg (word : List ℤ) : (word.map Neg.neg).sum = -word.sum := by
  induction word with
  | nil => simp
  | cons step tail ih => simp [ih, add_comm]

theorem excursion_returns (terms : List ℤ) : (excursion terms).sum = 0 := by
  simp [excursion, sum_map_neg]

theorem excursion_mirror_height (terms : List ℤ) (j : ℕ) :
    height (excursion terms) ((forward terms).length + j) =
      height (forward terms) ((forward terms).length - j) := by
  set word := forward terms
  have hfull : word.take (word.length + j) = word := List.take_of_length_le (by omega)
  change height (word ++ word.reverse.map Neg.neg) (word.length + j) =
    height word (word.length - j)
  rw [height, List.take_append, hfull, Nat.add_sub_cancel_left, ← List.map_take,
    List.take_reverse, List.sum_append, sum_map_neg, List.sum_reverse, height]
  have hsum := congrArg List.sum (List.take_append_drop (word.length - j) word)
  rw [List.sum_append] at hsum
  omega

theorem excursion_length (terms : List ℤ) : (excursion terms).length = 12 * terms.length + 2 := by
  simp [excursion, forward, base_length]
  omega

theorem excursion_height_bounds (terms : List ℤ) (j : ℕ) :
    0 ≤ height (excursion terms) j ∧ height (excursion terms) j ≤ 6 * (terms.length : ℤ) + 1 := by
  by_cases hj : j ≤ (forward terms).length
  · simpa [height, excursion, List.take_append_of_le_length hj] using forward_height_bounds terms j
  · have hlen : j = (forward terms).length + (j - (forward terms).length) := by omega
    rw [hlen, excursion_mirror_height]
    exact forward_height_bounds terms _

theorem excursion_reaches_threshold_iff (terms : List ℤ)
    (h : ∀ value ∈ terms, -1 ≤ value ∧ value ≤ 1) :
    (∃ j ≤ (excursion terms).length, 4 * (terms.length : ℤ) + 2 ≤ height (excursion terms) j)
      ↔ 0 < terms.sum := by
  rw [← forward_reaches_threshold_iff terms h]
  constructor
  · rintro ⟨j, _, hj⟩
    by_cases hbase : j ≤ (forward terms).length
    · refine ⟨j, hbase, ?_⟩
      simpa [height, excursion, List.take_append_of_le_length hbase] using hj
    · have hlen : j = (forward terms).length + (j - (forward terms).length) := by omega
      rw [hlen, excursion_mirror_height] at hj
      exact ⟨_, Nat.sub_le .., hj⟩
  · rintro ⟨j, hbase, hj⟩
    refine ⟨j, hbase.trans ?_, ?_⟩
    · simp [excursion]
    · simpa [height, excursion, List.take_append_of_le_length hbase] using hj

end PEqualNP.Research.ThresholdPeakSchedule

#print axioms PEqualNP.Research.ThresholdPeakSchedule.forward_reaches_threshold_iff
#print axioms PEqualNP.Research.ThresholdPeakSchedule.forward_height_bounds
#print axioms PEqualNP.Research.ThresholdPeakSchedule.excursion_returns
#print axioms PEqualNP.Research.ThresholdPeakSchedule.excursion_mirror_height
#print axioms PEqualNP.Research.ThresholdPeakSchedule.excursion_height_bounds
#print axioms PEqualNP.Research.ThresholdPeakSchedule.excursion_reaches_threshold_iff
