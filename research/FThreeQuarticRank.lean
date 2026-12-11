import Mathlib

namespace PEqualNP.Research.FThreeQuarticRank

def upperRight (m v : ℕ) : ℕ := if 2*m ≤ v then v-m else v/2

def pairPrep (quarter x : ℕ) : ℕ :=
  if 3*quarter ≤ x then 4*quarter-1 else 2*quarter

theorem pairPrep_monotone (quarter : ℕ) : Monotone (pairPrep quarter) := by
  intro a b hab
  unfold pairPrep
  split_ifs <;> omega

theorem pairPrep_fixes_both (quarter : ℕ) (hp : 0 < quarter) :
    pairPrep quarter (2*quarter) = 2*quarter ∧
      pairPrep quarter (4*quarter-1) = 4*quarter-1 := by
  have hleft : ¬ 3*quarter ≤ 2*quarter := by omega
  have hright : 3*quarter ≤ 4*quarter-1 := by omega
  simp [pairPrep, hleft, hright]

theorem prep_classifier (base v tail cut : ℕ) (ht : tail < base) :
    base*cut ≤ base*v+tail ↔ cut ≤ v := by
  constructor
  · intro h
    by_contra! hvc
    have hh := Nat.mul_le_mul_left base (show v+1 ≤ cut by omega)
    simp only [Nat.mul_add, mul_one] at hh
    omega
  · intro h
    exact le_trans (Nat.mul_le_mul_left base h) (Nat.le_add_right _ _)

theorem prep_mask (quarter tail : ℕ) (ht : tail < quarter) (a b : Bool) :
    3*quarter ≤ (2*a.toNat+b.toNat)*quarter+tail ↔ (a && b) = true := by
  cases a <;> cases b <;> simp <;> omega

theorem divide_frame (v scale digit : ℕ) (hs : 0 < scale)
    (lo : digit*scale ≤ v) (hi : v < (digit+1)*scale) : v/scale = digit := by
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hs).2 hi)
  · exact (Nat.le_div_iff_mul_le hs).2 lo

theorem seed_upper (m : ℕ) (hm : 0 < m) :
    upperRight m (2*m) = m ∧ m/m = 1 := by
  constructor
  · simp [upperRight]
    omega
  · exact Nat.div_self hm

theorem after_double_subtraction (scale z : ℕ) (hs : 0 < scale) (hz : z < scale) :
    upperRight (2*scale) (upperRight (2*scale) (6*scale+z)) = 2*scale+z ∧
      (2*scale+z)/scale = 2 := by
  constructor
  · unfold upperRight
    split_ifs <;> omega
  · exact divide_frame _ _ _ hs (by omega) (by omega)

theorem saturated_right_frame (scale : ℕ) (hs : 0 < scale) :
    upperRight (2*scale) (upperRight (2*scale) (8*scale-1)) = 4*scale-1 ∧
      (4*scale-1)/scale = 3 := by
  constructor
  · unfold upperRight
    split_ifs <;> omega
  · exact divide_frame _ _ _ hs (by omega) (by omega)

def earlyPositive (half : ℕ) (a b : Bool) (tail : ℕ) : Bool × ℕ :=
  (a && b, half * (a ^^ b).toNat + (if b then 0 else tail/2))

def latePositive (half : ℕ) (a b : Bool) (tail : ℕ) : Bool × ℕ :=
  (a || b, half * (!(a ^^ b)).toNat + (if b then 0 else tail/2))

def topOnes (half : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => half + topOnes half n / 2

theorem topOnes_eq (half n q : ℕ) (h : 2*half = q*2^n) :
    topOnes half n = 2*half-q := by
  induction n generalizing q with
  | zero => simp_all [topOnes]
  | succ n ih =>
    have hprev : 2*half = (2*q)*2^n := by rw [h, pow_succ]; ring
    have hq : q ≤ half := by
      have hn : 1 ≤ (2 : ℕ)^n := Nat.succ_le_of_lt (pow_pos (by decide) _)
      have hle := Nat.mul_le_mul_left (2*q) hn
      rw [Nat.mul_one, ← hprev] at hle
      omega
    rw [topOnes, ih (2*q) hprev]
    omega

theorem positive_seed_bridge (half n q : ℕ) (h : 2*half = q*2^n) :
    latePositive half true false (topOnes half n) = (true, (2*half-q)/2) := by
  simp [latePositive, topOnes_eq half n q h]

theorem positive_overflow_bridge (half t : ℕ) :
    earlyPositive half true true t = (true, 0) ∧
      latePositive half false true t = (true, 0) ∧
      latePositive half true true 0 = (true, half) := by
  simp [earlyPositive, latePositive]

def sweptWork (ceiling x : ℕ) (rails : List Bool) : ℕ :=
  rails.foldl (fun old bit => min (2*old+bit.toNat) ceiling) x

theorem sweptWork_lower (ceiling x : ℕ) (rails : List Bool) :
    min (2 ^ rails.length * x) ceiling ≤ sweptWork ceiling x rails := by
  induction rails generalizing x with
  | nil => simp [sweptWork]
  | cons bit rails ih =>
    change min (2 ^ (rails.length + 1) * x) ceiling ≤
      sweptWork ceiling (min (2*x+bit.toNat) ceiling) rails
    apply le_trans _ (ih _)
    rw [pow_succ, Nat.mul_assoc]
    by_cases h : 2*x+bit.toNat ≤ ceiling
    · rw [min_eq_left h]
      exact min_le_min (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) le_rfl
    · have hceiling : ceiling ≤ 2*x+bit.toNat := by omega
      rw [min_eq_right hceiling]
      have hp : 1 ≤ (2 : ℕ)^rails.length := Nat.succ_le_of_lt (pow_pos (by decide) _)
      have hb := Nat.mul_le_mul_right ceiling hp
      rw [Nat.one_mul] at hb
      exact le_trans (min_le_right _ _) (le_min hb le_rfl)

theorem sweep_reaches_saturation (half x : ℕ) (rails : List Bool) (hh : 0 < half)
    (h : half ≤ 2 ^ rails.length * x) : half ≤ sweptWork (2*half-1) x rails := by
  exact le_trans (le_min h (by omega)) (sweptWork_lower _ _ _)

def leftRaw (limit : ℕ) (bottom : Bool) (x : ℕ) (rails : List Bool) : ℕ × List Bool :=
  let head := rails.headD false
  (min (2*x+head.toNat) (limit-1),
    (if limit ≤ 2*x then List.replicate (rails.length-1) true else rails.drop 1) ++ [bottom])

theorem saturation_merges_full_state (half x : ℕ) (h : half ≤ x)
    (bottom : Bool) (rails : List Bool) :
    leftRaw (2*half) bottom x rails =
      (2*half-1, List.replicate (rails.length-1) true ++ [bottom]) := by
  have hb : 2*half ≤ 2*x := by omega
  simp [leftRaw, hb]
  omega

theorem rank_of_two_tracks {α : Type} [DecidableEq α] (a b : α) :
    ({a,b} : Finset α).card = if a = b then 1 else 2 := by
  by_cases h : a = b <;> simp [h]

end PEqualNP.Research.FThreeQuarticRank

#print axioms PEqualNP.Research.FThreeQuarticRank.pairPrep_monotone
#print axioms PEqualNP.Research.FThreeQuarticRank.pairPrep_fixes_both
#print axioms PEqualNP.Research.FThreeQuarticRank.prep_classifier
#print axioms PEqualNP.Research.FThreeQuarticRank.prep_mask
#print axioms PEqualNP.Research.FThreeQuarticRank.seed_upper
#print axioms PEqualNP.Research.FThreeQuarticRank.after_double_subtraction
#print axioms PEqualNP.Research.FThreeQuarticRank.saturated_right_frame
#print axioms PEqualNP.Research.FThreeQuarticRank.topOnes_eq
#print axioms PEqualNP.Research.FThreeQuarticRank.positive_seed_bridge
#print axioms PEqualNP.Research.FThreeQuarticRank.positive_overflow_bridge
#print axioms PEqualNP.Research.FThreeQuarticRank.sweep_reaches_saturation
#print axioms PEqualNP.Research.FThreeQuarticRank.saturation_merges_full_state
#print axioms PEqualNP.Research.FThreeQuarticRank.rank_of_two_tracks
