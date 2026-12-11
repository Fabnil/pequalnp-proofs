import Mathlib

namespace NoncrossingChordOrbit

open Function

/-- Endpoints strictly inside a chord have their mates strictly inside that chord. -/
def PreservesChordIntervals {n : ℕ} (mate : Fin n → Fin n) : Prop :=
  ∀ i k, i.val < k.val → k.val < (mate i).val →
    i.val < (mate k).val ∧ (mate k).val < (mate i).val

/-- Leaving an interval strictly between a pair of endpoints is exactly a crossing. -/
theorem preserves_intervals_iff_no_crossing {n : ℕ} (mate : Fin n → Fin n)
    (hinv : Function.Involutive mate) : PreservesChordIntervals mate ↔
      ¬ ∃ i k, i.val < k.val ∧ k.val < (mate i).val ∧ (mate i).val < (mate k).val := by
  constructor
  · intro hnc
    rintro ⟨i, k, hik, hkm, hcross⟩
    exact (not_lt_of_ge (le_of_lt (hnc i k hik hkm).2)) hcross
  · intro hnc i k hik hkm
    have hleft : (mate k).val ≠ i.val := by
      intro he
      have hk : k = mate i := calc
        k = mate (mate k) := (hinv k).symm
        _ = mate i := congrArg mate (Fin.ext he)
      exact (ne_of_lt hkm) (congrArg Fin.val hk)
    have hright : (mate k).val ≠ (mate i).val := by
      intro he
      exact (ne_of_gt hik) (congrArg Fin.val (hinv.injective (Fin.ext he)))
    constructor
    · by_contra h
      apply hnc
      refine ⟨mate k, i, ?_, ?_, ?_⟩
      · omega
      · rw [hinv k]
        exact hik
      · rw [hinv k]
        exact hkm
    · by_contra h
      exact hnc ⟨i, k, hik, hkm, by omega⟩

/-- The shortest forward chord of a noncrossing perfect pairing is adjacent. -/
theorem adjacent_mate {n : ℕ} (hn : 0 < n) (mate : Fin n → Fin n)
    (hinv : Function.Involutive mate) (hfree : ∀ i, mate i ≠ i)
    (hnc : PreservesChordIntervals mate) :
    ∃ i : Fin n, (mate i).val = i.val + 1 := by
  let P (length : ℕ) := ∃ i : Fin n, i.val < (mate i).val ∧ (mate i).val - i.val = length
  let zero : Fin n := ⟨0, hn⟩
  have hz : zero.val < (mate zero).val := by
    by_contra h
    apply hfree zero
    apply Fin.ext
    change ¬ (0 < (mate zero).val) at h
    change (mate zero).val = 0
    omega
  have hex : ∃ length, P length := ⟨(mate zero).val - zero.val, zero, hz, rfl⟩
  obtain ⟨i, hforward, hlength⟩ := Nat.find_spec hex
  refine ⟨i, ?_⟩
  by_contra hnonadjacent
  have hmid : i.val + 1 < (mate i).val := by omega
  let j : Fin n := ⟨i.val + 1, lt_trans hmid (mate i).isLt⟩
  have hij : i.val < j.val := Nat.lt_succ_self i.val
  have hjmatei : j.val < (mate i).val := hmid
  obtain ⟨him, hmmi⟩ := hnc i j hij hjmatei
  by_cases hj : j.val < (mate j).val
  · have hsmall : Nat.find hex ≤ (mate j).val - j.val :=
      Nat.find_min' hex (show P ((mate j).val - j.val) from ⟨j, hj, rfl⟩)
    omega
  · have hne : (mate j).val ≠ j.val := fun h => hfree j (Fin.ext h)
    have hmj : (mate j).val < j.val := by omega
    have hforward' : (mate j).val < (mate (mate j)).val := by rw [hinv j]; exact hmj
    have hsmall : Nat.find hex ≤ (mate (mate j)).val - (mate j).val :=
      Nat.find_min' hex (show P ((mate (mate j)).val - (mate j).val) from
        ⟨mate j, hforward', rfl⟩)
    rw [hinv j] at hsmall
    omega

def cyclicSuccessor {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, hn⟩

/-- Following a chord and then taking the next endpoint has a fixed point for a
noncrossing pairing. The fixed point is distinct from the other endpoint of its chord. -/
theorem successor_after_mate_has_fixed_point {n : ℕ} (hn : 0 < n) (mate : Fin n → Fin n)
    (hinv : Function.Involutive mate) (hfree : ∀ i, mate i ≠ i)
    (hnc : PreservesChordIntervals mate) :
    ∃ j : Fin n, (cyclicSuccessor hn ∘ mate) j = j ∧ mate j ≠ j := by
  obtain ⟨i, hi⟩ := adjacent_mate hn mate hinv hfree hnc
  refine ⟨mate i, ?_, hfree (mate i)⟩
  change cyclicSuccessor hn (mate (mate i)) = mate i
  rw [hinv i]
  have hlt : i.val + 1 < n := hi ▸ (mate i).isLt
  apply Fin.ext
  simp [cyclicSuccessor, hlt, hi]

theorem not_single_orbit {n : ℕ} (hn : 0 < n) (mate : Fin n → Fin n)
    (hinv : Function.Involutive mate) (hfree : ∀ i, mate i ≠ i)
    (hnc : PreservesChordIntervals mate) :
    ∃ i j, ∀ k : ℕ, (cyclicSuccessor hn ∘ mate)^[k] i ≠ j := by
  obtain ⟨i, hi, hne⟩ := successor_after_mate_has_fixed_point hn mate hinv hfree hnc
  refine ⟨i, mate i, fun k => ?_⟩
  rw [Function.iterate_fixed hi]
  exact Ne.symm hne

def crossingMate (i : Fin 4) : Fin 4 := ⟨(i.val + 2) % 4, Nat.mod_lt _ (by decide)⟩

/-- For four cyclically ordered endpoints, the two crossing chords give one orbit. -/
theorem crossing_pair_orbit :
    List.ofFn (fun k : Fin 4 => ((cyclicSuccessor (by decide) ∘ crossingMate)^[k.val]) 0) =
      ([0, 3, 2, 1] : List (Fin 4)) := by
  decide

end NoncrossingChordOrbit
