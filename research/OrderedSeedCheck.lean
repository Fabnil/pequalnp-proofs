import OrderedGuardedReplay

namespace PEqualNP.ResolutionCover.OrderedSeedCheck

open OrderedBinaryReplay (State a b)
open OrderedGrayGuards (Slots slot slot_nondecreasing)
open OrderedGuardedReplay
open OrderedReplayProbe (IsCut label_of_probe_paths)

private theorem play_monotone (steps : Slots) {x y : State} (ordered : x ≤ y) :
    play steps x ≤ play steps y := by
  induction steps generalizing x y with
  | nil => exact ordered
  | cons step tail ih => exact ih (slot_nondecreasing step x y ordered)

private theorem memory_of_le_one {q : State} (bound : q ≤ 1) :
    ∃ bit : Bool, q = memory bit := by
  by_cases zero : q = 0
  · exact ⟨false, zero⟩
  · refine ⟨true, Fin.ext ?_⟩
    have nonzero : q.val ≠ 0 := fun equal => zero (Fin.ext equal)
    change q.val ≤ 1 at bound
    change q.val = 1
    omega

private theorem ideal_front_bound : ∀ marked bit : Bool,
    play (frontRow (idealRow ⟨marked, [], []⟩)) (memory bit) ≤ 1 := by
  decide

private theorem frontRow_preserves_low (row : Row) (sound : Sound row)
    {q : State} (bound : q ≤ 1) : play (frontRow row) q ≤ 1 := by
  obtain ⟨bit, rfl⟩ := memory_of_le_one bound
  have shifted := slot_nondecreasing (some true) _ _
    (slot_nondecreasing (some false) _ _ (sound.1 (memory bit)))
  have dominated : play (frontRow row) (memory bit) ≤
      play (frontRow (idealRow row)) (memory bit) := by
    simp only [frontRow, play_append]
    change play row.down (b (a (play row.up (memory bit)))) ≤
      play (idealRow row).down (b (a (play (idealRow row).up (memory bit))))
    exact Nat.le_trans (sound.2 _) (play_monotone (idealRow row).down shifted)
  exact Nat.le_trans dominated (ideal_front_bound row.marked bit)

theorem sound_front_preserves_low (rows : List Row)
    (sound : ∀ row ∈ rows, Sound row) {q : State} (bound : q ≤ 1) :
    play (front rows) q ≤ 1 := by
  induction rows generalizing q with
  | nil => exact bound
  | cons row tail ih =>
    change play (frontRow row ++ front tail) q ≤ 1
    rw [play_append]
    exact ih (fun r hr => sound r (List.mem_cons_of_mem _ hr))
      (frontRow_preserves_low row (sound row (by simp)) bound)

/-- An exact suffix with an empty row writes one even after sound inexact rows. -/
theorem exact_tail_writes_one (early tail : List Row)
    (sound : ∀ row ∈ early, Sound row) (exactly : ∀ row ∈ tail, Exact row)
    (empty : hasEmpty tail = true) {q : State} (bound : q ≤ 1) :
    play (front (early ++ tail)) q = 1 := by
  have low := sound_front_preserves_low early sound bound
  obtain ⟨bit, eq⟩ := memory_of_le_one low
  simp only [front, List.flatMap_append]
  change play (front early ++ front tail) q = 1
  rw [play_append, eq, exact_front tail exactly, empty]
  cases bit <;> rfl

/-- The midpoint has forced label one even when the initial rows are inexact. -/
theorem exact_tail_probe (lead suffix : Slots) (early tail : List Row)
    (prior : play lead 0 = 0) (sound : ∀ row ∈ early, Sound row)
    (exactly : ∀ row ∈ tail, Exact row) (empty : hasEmpty tail = true)
    {cut : Nat → State → Bool}
    (valid : IsCut (((lead ++ front (early ++ tail)) ++
      (back (early ++ tail) ++ (finish ++ suffix))).map slot) cut) :
    cut (lead.length + (front (early ++ tail)).length) 1 = true := by
  have protocol : IsCut
      ((lead ++ front (early ++ tail)).map slot ++
        (back (early ++ tail) ++ (finish ++ suffix)).map slot) cut := by
    simpa only [List.map_append] using valid
  have positive : true = true → play (lead ++ front (early ++ tail)) 0 = 1 := by
    intro _
    rw [play_append, prior]
    exact exact_tail_writes_one early tail sound exactly empty (by decide)
  simpa only [List.length_map, List.length_append] using
    label_of_probe_paths protocol 1 true positive (fun impossible => by cases impossible)

/-- With decreasing priorities, exactness at and below a failing priority
suffices to force the label. Higher-priority rows need only be sound. -/
theorem descending_priority_probe (lead suffix : Slots) (tagged : List (Nat × Row))
    (prior : play lead 0 = 0)
    (descending : tagged.Pairwise fun earlier later => later.1 ≤ earlier.1)
    (sound : ∀ item ∈ tagged, Sound item.2)
    (chosen : Nat × Row) (present : chosen ∈ tagged) (empty : chosen.2.marked = false)
    (exactly : ∀ item ∈ tagged, item.1 ≤ chosen.1 → Exact item.2)
    {cut : Nat → State → Bool}
    (valid : IsCut (((lead ++ front (tagged.map Prod.snd)) ++
      (back (tagged.map Prod.snd) ++ (finish ++ suffix))).map slot) cut) :
    cut (lead.length + (front (tagged.map Prod.snd)).length) 1 = true := by
  obtain ⟨early, tail, rfl⟩ := List.append_of_mem present
  have later : ∀ item ∈ tail, item.1 ≤ chosen.1 :=
    (List.pairwise_cons.mp (List.pairwise_append.mp descending).2.1).1
  have factor : (early ++ chosen :: tail).map Prod.snd =
      early.map Prod.snd ++ (chosen :: tail).map Prod.snd := List.map_append
  rw [factor] at valid ⊢
  apply exact_tail_probe lead suffix (early.map Prod.snd) ((chosen :: tail).map Prod.snd) prior
    ?_ ?_ ?_ valid
  · intro row contains
    obtain ⟨item, itemPresent, rfl⟩ := List.mem_map.mp contains
    exact sound item (List.mem_append_left _ itemPresent)
  · intro row contains
    obtain ⟨item, itemPresent, rfl⟩ := List.mem_map.mp contains
    apply exactly item (List.mem_append_right _ itemPresent)
    rcases List.mem_cons.mp itemPresent with rfl | rest
    · exact Nat.le_refl _
    · exact later item rest
  · simp [hasEmpty, empty]

end PEqualNP.ResolutionCover.OrderedSeedCheck
