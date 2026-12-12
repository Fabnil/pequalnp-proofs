import WideCubicCarry

namespace PEqualNP.Research.WideCubicRank

open PEqualNP.Research.WideCubicCarry

def packedWork (half : ℕ) (s : Frame) : ℕ :=
  4*half*s.word + 2*half*s.pending.toNat + s.tailBits

theorem step_tail_fit (half : ℕ) (s : Frame) (h : s.tailBits < 2*half) :
    (s.step half).tailBits < 2*half := by
  have hp : 0 < half := by omega
  cases hs : s.pending <;> cases ha : wordDigit s.word <;>
    simp [Frame.step, tail, hs, ha] <;> omega

theorem sweep_tail_fit (half n : ℕ) (s : Frame) (h : s.tailBits < 2*half) :
    (s.sweep half n).tailBits < 2*half := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_tail_fit half (s.sweep half n) ih

theorem step_tail_zero_of_pending (half : ℕ) (s : Frame)
    (h : (s.step half).pending = true) : (s.step half).tailBits = 0 := by
  cases hs : s.pending <;> cases ha : wordDigit s.word <;>
    simp [Frame.step, carry, tail, hs, ha] at h ⊢

theorem division_of_bit_pair (m x d z : ℕ) (hm : 0 < m) (hz : z < m) :
    (m*(2*x+d)+z)/(2*m) = x+d/2 := by
  have hdecomp : d = 2*(d/2)+d%2 := by omega
  have hd : d%2 ≤ 1 := by omega
  have hdm : m*(d%2) ≤ m := by
    simpa using Nat.mul_le_mul_left m hd
  have heq : m*(2*x+d)+z = (x+d/2)*(2*m) + (m*(d%2)+z) := by
    calc
      m*(2*x+d)+z = m*(2*x+(2*(d/2)+d%2))+z := by
        exact congrArg (fun n : ℕ => m*(2*x+n)+z) hdecomp
      _ = _ := by ring
  rw [heq]
  apply division_frame _ _ _ (by omega)
  · omega
  · calc
      (x+d/2)*(2*m) + (m*(d%2)+z) < (x+d/2)*(2*m)+2*m := by omega
      _ = _ := by ring

theorem terminal_middle_exact (half k u t : ℕ) (top delta : Bool)
    (hm : 2*half = 2^k) (hu : u < 2*half) (ht : t < 2*half) :
    let seed : Frame := ⟨4*half+2*u+top.toNat, delta, t⟩
    let out := seed.sweep half (k+1)
    packedWork half out = 4*half+u+(top.toNat+delta.toNat)/2 := by
  let m := 2*half
  let s : Frame := ⟨4*half+2*u+top.toNat, delta, t⟩
  let out := s.sweep half (k+1)
  let w := u + (top.toNat+delta.toNat)/2
  have hpow : 2^(k+1) = 2*m := by rw [pow_succ, ← hm]; dsimp [m]; omega
  have hm' : 0 < m := by dsimp [m]; omega
  have htop : top.toNat ≤ 1 := by cases top <;> decide
  have hdelta : delta.toNat ≤ 1 := by cases delta <;> decide
  have hWord : out.word = 1 := by
    dsimp [out]
    rw [Frame.sweep_word, hpow]
    apply division_frame _ _ _ (by omega)
    · simp [s, m]; omega
    · simp [s, m]; omega
  have hValue : out.value half = m+w := by
    dsimp [out]
    rw [Frame.sweep_value, hpow]
    change (m*(4*half+2*u+top.toNat+delta.toNat)
      +(if delta then 0 else t))/(2*m) = m+w
    rw [show 4*half+2*u+top.toNat+delta.toNat =
      2*(m+u)+(top.toNat+delta.toNat) by dsimp [m]; omega]
    rw [division_of_bit_pair _ _ _ _ hm' (by split <;> assumption)]
    dsimp [w]
    omega
  change packedWork half out = _
  cases hb : out.pending
  · simp [Frame.value, potential, hWord, hb, m] at hValue
    simp [packedWork, hWord, hb, w] at *
    omega
  · have ht0 : out.tailBits = 0 := by
      apply step_tail_zero_of_pending half (s.sweep half k)
      exact hb
    simp [Frame.value, potential, hWord, hb, m] at hValue
    simp [packedWork, hWord, hb, ht0, w] at *
    omega

theorem idle_middle_prebridge (half k u t : ℕ)
    (hm : 2*half = 2^k) (hu : u < 2*half) (ht : t < 2*half) :
    let seed : Frame := ⟨4*half+2*u+1, false, t⟩
    let out := seed.sweep half k
    out.pending = false ∧
      out.word = (if u < half then 2 else 3) ∧
      out.tailBits/2 = (if u < half then u else u-half) := by
  let m := 2*half
  let s : Frame := ⟨4*half+2*u+1, false, t⟩
  let out := s.sweep half k
  have hm' : 0 < m := by dsimp [m]; omega
  have hW : out.word = (if u < half then 2 else 3) := by
    dsimp [out]
    rw [Frame.sweep_word, ← hm]
    split <;> (apply division_frame _ _ _ hm' <;> simp [s, m] <;> omega)
  have hVal : out.value half = 4*half+2*u+1 := by
    dsimp [out]
    rw [Frame.sweep_value, ← hm]
    change (m*(4*half+2*u+1)+t)/m = _
    apply division_frame _ _ _ hm'
    · rw [Nat.mul_comm (4*half+2*u+1)]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (4*half+2*u+1)]
      dsimp [m]
      omega
  change out.pending = false ∧ out.word = _ ∧ _
  have hB : out.pending = false := by
    cases hb : out.pending
    · rfl
    · by_cases hbnd : u < half <;>
        simp [Frame.value, potential, hW, hb, hbnd] at hVal <;> omega
  refine ⟨hB, hW, ?_⟩
  by_cases hbnd : u < half
  · have huWord : out.word = 2 := hW.trans (ite_eq_left hbnd)
    have hEq : 2*half*2 + out.tailBits = 4*half+2*u+1 := by
      simpa only [Frame.value, potential, huWord, hB, Bool.toNat_false, Nat.add_zero,
        Bool.false_eq_true, ite_false] using hVal
    rw [ite_eq_left hbnd, show out.tailBits = 2*u+1 by omega]
    omega
  · have huWord : out.word = 3 := hW.trans (ite_eq_right hbnd)
    have hEq : 2*half*3 + out.tailBits = 4*half+2*u+1 := by
      simpa only [Frame.value, potential, huWord, hB, Bool.toNat_false, Nat.add_zero,
        Bool.false_eq_true, ite_false] using hVal
    rw [ite_eq_right hbnd, show out.tailBits = 2*(u-half)+1 by omega]
    omega

theorem lower_output (M X z : ℕ) (hM : 0 < M) (hz : z < 2*M) :
    (2*M*X+z)/(4*M) = X/2 := by
  have heq : 2*M*X+z = X/2*(4*M) + (2*M*(X%2)+z) := by
    calc
      2*M*X+z = 2*M*(2*(X/2)+X%2)+z := by
        exact congrArg (fun x : ℕ => 2*M*x+z) (by omega)
      _ = _ := by ring
  have hm : 2*M*(X%2) ≤ 2*M := by simpa using Nat.mul_le_mul_left (2*M) (show X%2 ≤ 1 by omega)
  rw [heq]
  apply division_frame _ _ _ (by omega)
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

theorem upper_after_two_subtractions (M v : ℕ) (hM : 0 < M)
    (hlo : 6*M ≤ v) (hhi : v < 8*M) :
    2 ≤ (v-2*M-2*M)/M ∧ (v-2*M-2*M)/M ≤ 3 := by
  constructor
  · exact (Nat.le_div_iff_mul_le hM).2 (by omega)
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).2 (by omega))

theorem rank_of_three_tracks {α : Type} [DecidableEq α] (lo mid hi : α)
    (hLH : lo ≠ hi) (hLM : lo ≠ mid) :
    ({lo, mid, hi} : Finset α).card = if mid = hi then 2 else 3 := by
  by_cases h : mid = hi
  · simp [h, hLH]
  · simp [h, hLH, hLM]

end PEqualNP.Research.WideCubicRank

#print axioms PEqualNP.Research.WideCubicRank.terminal_middle_exact
#print axioms PEqualNP.Research.WideCubicRank.idle_middle_prebridge
#print axioms PEqualNP.Research.WideCubicRank.lower_output
#print axioms PEqualNP.Research.WideCubicRank.upper_after_two_subtractions
#print axioms PEqualNP.Research.WideCubicRank.rank_of_three_tracks
