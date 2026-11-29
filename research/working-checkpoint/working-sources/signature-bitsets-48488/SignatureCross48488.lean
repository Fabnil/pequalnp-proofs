import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_meta_48488

def wireSig : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, row => (w.testBit row).toNat ||| (wireSig ws row <<< 1)

theorem wireSig_testBit (ws : List Nat) (row i : Nat) :
    (wireSig ws row).testBit i = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp [wireSig]
  | cons w ws ih =>
    cases i with
    | zero =>
      simp only [wireSig, Nat.testBit_or, Nat.testBit_bool_toNat, Nat.testBit_shiftLeft]
      simp
    | succ i =>
      simpa [wireSig, Nat.testBit_bool_toNat, List.getD_cons_succ] using ih i

theorem wireSig_lt (ws : List Nat) (row : Nat) : wireSig ws row < 2 ^ ws.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [wireSig_testBit, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  simp

theorem wireSig_eq_iff {ws : List Nat} {r s : Nat} :
    wireSig ws r = wireSig ws s ↔ ∀ w ∈ ws, w.testBit r = w.testBit s := by
  constructor
  · intro eq w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have bit := congrArg (fun v : Nat => v.testBit i) eq
    simpa only [wireSig_testBit, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some] using bit
  · intro agrees
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [wireSig_testBit, List.getD_eq_getElem?_getD]
    by_cases hi : i < ws.length
    · simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using
        agrees ws[i] (List.getElem_mem hi)
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)]

/-- Bit `s` records whether any of the included rows has wire signature `s`. -/
def sigOccupied (ws : List Nat) (rows : Nat) : Nat → Nat :=
  Nat.rec 0 (fun row smaller =>
    Bool.rec smaller ((1 <<< wireSig ws row) ||| smaller) (rows.testBit row))

theorem sigOccupied_testBit (ws : List Nat) (rows width s : Nat) :
    (sigOccupied ws rows width).testBit s = true ↔
      ∃ r, r < width ∧ rows.testBit r = true ∧ wireSig ws r = s := by
  induction width with
  | zero => simp [sigOccupied]
  | succ width ih =>
    have bound (r : Nat) : r < width + 1 ↔ r = width ∨ r < width := by omega
    change (Bool.rec (motive := fun _ => Nat) (sigOccupied ws rows width)
      ((1 <<< wireSig ws width) ||| sigOccupied ws rows width)
      (rows.testBit width)).testBit s = true ↔ _
    cases bit : rows.testBit width <;>
      simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_or, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, ih]
    · constructor
      · rintro ⟨r, hr, hit, eq⟩
        exact ⟨r, by omega, hit, eq⟩
      · rintro ⟨r, hr, hit, eq⟩
        rcases (bound r).mp hr with rfl | lt
        · exact Bool.noConfusion (bit.symm.trans hit)
        · exact ⟨r, lt, hit, eq⟩
    · constructor
      · rintro (eq | ⟨r, hr, hit, eq⟩)
        · exact ⟨width, Nat.lt_succ_self _, bit, eq⟩
        · exact ⟨r, by omega, hit, eq⟩
      · rintro ⟨r, hr, hit, eq⟩
        rcases (bound r).mp hr with rfl | lt
        · exact Or.inl eq
        · exact Or.inr ⟨r, lt, hit, eq⟩

theorem sigOccupied_testBit_of_bound {width rows : Nat} (fits : rows < 2 ^ width)
    (ws : List Nat) (s : Nat) : (sigOccupied ws rows width).testBit s = true ↔
      ∃ r, rows.testBit r = true ∧ wireSig ws r = s := by
  rw [sigOccupied_testBit]
  constructor
  · rintro ⟨r, _, hit, eq⟩
    exact ⟨r, hit, eq⟩
  · rintro ⟨r, hit, eq⟩
    refine ⟨r, ?_, hit, eq⟩
    by_contra below
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt below)
    exact Bool.noConfusion ((Nat.testBit_lt_two_pow (fits.trans_le pow)).symm.trans hit)

theorem sigOccupied_inter_iff {width pos neg : Nat} {ws : List Nat}
    (hp : pos < 2 ^ width) (hn : neg < 2 ^ width) :
    ((sigOccupied ws pos width) &&& (sigOccupied ws neg width)) ≠ 0 ↔
      ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = w.testBit n := by
  constructor
  · intro nz
    have bit := Nat.testBit_log2 nz
    rw [Nat.testBit_and, Bool.and_eq_true] at bit
    obtain ⟨p, posP, eqP⟩ := (sigOccupied_testBit_of_bound hp _ _).mp bit.1
    obtain ⟨n, negN, eqN⟩ := (sigOccupied_testBit_of_bound hn _ _).mp bit.2
    exact ⟨p, n, posP, negN, wireSig_eq_iff.mp (eqP.trans eqN.symm)⟩
  · rintro ⟨p, n, posP, negN, agree⟩ eq
    have bitP := (sigOccupied_testBit_of_bound hp ws (wireSig ws p)).mpr ⟨p, posP, rfl⟩
    have bitN := (sigOccupied_testBit_of_bound hn ws (wireSig ws p)).mpr
      ⟨n, negN, (wireSig_eq_iff.mpr agree).symm⟩
    have bit := congrArg (fun x : Nat => x.testBit (wireSig ws p)) eq
    simp only [Nat.testBit_and, bitP, bitN, Bool.and_self, Nat.zero_testBit] at bit
    exact Bool.noConfusion bit


def sigCross (p n offset : Nat) : Nat :=
  (p &&& (n >>> offset)) ||| (n &&& (p >>> offset))

theorem sigCross_rows {ws : List Nat} {pos neg width offset v : Nat}
    (hit : (sigCross (sigOccupied ws pos width) (sigOccupied ws neg width) offset).testBit v = true) :
    ∃ l r, wireSig ws l = v ∧ wireSig ws r = v + offset ∧
      ((pos.testBit l = true ∧ neg.testBit r = true) ∨
       (neg.testBit l = true ∧ pos.testBit r = true)) := by
  simp only [sigCross, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Bool.or_eq_true,
    Bool.and_eq_true, sigOccupied_testBit] at hit
  rcases hit with ⟨⟨l, _, hl, eqL⟩, ⟨r, _, hr, eqR⟩⟩ | ⟨⟨l, _, hl, eqL⟩, ⟨r, _, hr, eqR⟩⟩
  · exact ⟨l, r, eqL, eqR.trans (Nat.add_comm _ _), Or.inl ⟨hl, hr⟩⟩
  · exact ⟨l, r, eqL, eqR.trans (Nat.add_comm _ _), Or.inr ⟨hl, hr⟩⟩

def sigUnit (i : Nat) (bit : Bool) : Nat := Bool.rec 0 (1 <<< i) bit

private theorem sigUnit_testBit (i j : Nat) (b : Bool) :
    (sigUnit i b).testBit j = (decide (i = j) && b) := by
  cases b <;> simp [sigUnit, Nat.shiftLeft_eq, Nat.testBit_two_pow]

def sigPatternVal (a b pat : Nat) : Nat :=
  sigUnit a (pat.testBit 0) ||| sigUnit b (pat.testBit 1)

private theorem sigPatternVal_testBit (a b pat i : Nat) : (sigPatternVal a b pat).testBit i =
    ((decide (a = i) && pat.testBit 0) || (decide (b = i) && pat.testBit 1)) := by
  simp only [sigPatternVal, Nat.testBit_or, sigUnit_testBit]

def SigPattern (a b pat v : Nat) : Prop :=
  v.testBit a = pat.testBit 0 ∧ v.testBit b = pat.testBit 1

private theorem sigOr_eq_add {x y : Nat} (disjoint : x &&& y = 0) : x ||| y = x + y := by
  induction y using Nat.div2Induction generalizing x with
  | ind y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | pos
    · simp
    have modZero : (x % 2) &&& (y % 2) = 0 := by
      have h := Nat.and_mod_two_pow (a := x) (b := y) (n := 1)
      rw [disjoint] at h
      exact h.symm
    have divZero : (x / 2) &&& (y / 2) = 0 := by rw [← Nat.and_div_two, disjoint]
    have high := ih pos (x := x / 2) divZero
    have low : (x % 2) ||| (y % 2) = x % 2 + y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      simp [hx, hy] at modZero ⊢
    rw [← Nat.mod_add_div (x ||| y) 2, Nat.or_mod_two, Nat.or_div_two, high, low]
    have hx := Nat.mod_add_div x 2
    have hy := Nat.mod_add_div y 2
    omega

/-- Adding the difference between two valid patterns changes only those two wire bits. -/
theorem sigPattern_shift {a b lo hi v : Nat} (ab : a ≠ b)
    (hp : SigPattern a b lo v) (increasing : sigPatternVal a b lo ≤ sigPatternVal a b hi) :
    let next := v + (sigPatternVal a b hi - sigPatternVal a b lo)
    SigPattern a b hi next ∧ ∀ i, i ≠ a → i ≠ b → v.testBit i = next.testBit i := by
  let clear := v ^^^ sigPatternVal a b lo
  have bits (i : Nat) : clear.testBit i = if i = a ∨ i = b then false else v.testBit i := by
    by_cases ha : i = a
    · subst i
      simp [clear, Nat.testBit_xor, sigPatternVal_testBit, ab.symm, hp.1]
    · by_cases hb : i = b
      · subst i
        simp [clear, Nat.testBit_xor, sigPatternVal_testBit, ab, hp.2]
      · simp [clear, Nat.testBit_xor, sigPatternVal_testBit, ha, hb, Ne.symm ha, Ne.symm hb]
  have old : clear ||| sigPatternVal a b lo = v := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, bits, sigPatternVal_testBit]
    by_cases ha : i = a
    · subst i; simp [ab.symm, hp.1]
    · by_cases hb : i = b
      · subst i; simp [ab, hp.2]
      · simp [ha, hb, Ne.symm ha, Ne.symm hb]
  have disj (pat : Nat) : clear &&& sigPatternVal a b pat = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, bits, sigPatternVal_testBit]
    by_cases included : i = a ∨ i = b
    · simp [included]
    · obtain ⟨ha, hb⟩ := not_or.mp included
      simp [included, Ne.symm ha, Ne.symm hb]
  have sum : v + (sigPatternVal a b hi - sigPatternVal a b lo) = clear ||| sigPatternVal a b hi := by
    have orig := (sigOr_eq_add (disj lo)).symm.trans old
    rw [sigOr_eq_add (disj hi)]
    omega
  change SigPattern a b hi (v + (sigPatternVal a b hi - sigPatternVal a b lo)) ∧ _
  rw [sum]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [Nat.testBit_or, bits, sigPatternVal_testBit, ab.symm]
  · simp [Nat.testBit_or, bits, sigPatternVal_testBit, ab]
  · intro i ha hb
    simp [Nat.testBit_or, bits, sigPatternVal_testBit, ha, hb, Ne.symm ha, Ne.symm hb]

theorem sigCross_pattern_sound {ws : List Nat} {pos neg width a b lo hi guard : Nat}
    (ab : a ≠ b) (increasing : sigPatternVal a b lo ≤ sigPatternVal a b hi)
    (guard_ok : ∀ i, guard.testBit i = true → SigPattern a b lo i)
    (hit : (sigCross (sigOccupied ws pos width) (sigOccupied ws neg width)
      (sigPatternVal a b hi - sigPatternVal a b lo) &&& guard) ≠ 0) :
    ∃ l r, ((pos.testBit l = true ∧ neg.testBit r = true) ∨
            (neg.testBit l = true ∧ pos.testBit r = true)) ∧
      SigPattern a b lo (wireSig ws l) ∧ SigPattern a b hi (wireSig ws r) ∧
      ∀ i, i ≠ a → i ≠ b → (ws.getD i 0).testBit l = (ws.getD i 0).testBit r := by
  have bit := Nat.testBit_log2 hit
  rw [Nat.testBit_and, Bool.and_eq_true] at bit
  obtain ⟨l, r, eqL, eqR, side⟩ := sigCross_rows bit.1
  have hp := guard_ok _ bit.2
  obtain ⟨hq, same⟩ := sigPattern_shift ab hp increasing
  refine ⟨l, r, side, eqL ▸ hp, eqR ▸ hq, ?_⟩
  intro i ha hb
  rw [← wireSig_testBit ws l, ← wireSig_testBit ws r, eqL, eqR]
  exact same i ha hb


/-- Low runs of length `2^i`, duplicated at successively larger steps. -/
def sigZeroStripe (i : Nat) : Nat → Nat :=
  Nat.rec ((1 <<< (1 <<< i)) - 1) (fun k prev =>
    prev ||| (prev <<< (1 <<< (i + 1 + k))))

theorem sigZeroStripe_sound {i steps v : Nat} (hit : (sigZeroStripe i steps).testBit v = true) :
    v.testBit i = false := by
  induction steps generalizing v with
  | zero =>
    change ((1 <<< (1 <<< i)) - 1).testBit v = true at hit
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at hit
    exact Nat.testBit_lt_two_pow hit
  | succ k ih =>
    change (sigZeroStripe i k ||| (sigZeroStripe i k <<< (1 <<< (i + 1 + k)))).testBit v = true at hit
    rw [Nat.testBit_or, Nat.testBit_shiftLeft] at hit
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with low | ⟨ge, high⟩
    · exact ih low
    · calc
        v.testBit i = (2^(i + 1 + k) + (v - 2^(i + 1 + k))).testBit i := by
          congr 1
          omega
        _ = (v - 2^(i + 1 + k)).testBit i := Nat.testBit_two_pow_add_gt (by omega) _
        _ = false := ih high

def sigBitGuard (width i : Nat) (on : Bool) : Nat :=
  let zeros := sigZeroStripe i (width - (i + 1))
  Bool.rec zeros (zeros <<< (1 <<< i)) on

theorem sigBitGuard_sound {width i v : Nat} {on : Bool}
    (hit : (sigBitGuard width i on).testBit v = true) : v.testBit i = on := by
  cases on
  · exact sigZeroStripe_sound hit
  · change ((sigZeroStripe i (width - (i + 1))) <<< (1 <<< i)).testBit v = true at hit
    rw [Nat.testBit_shiftLeft] at hit
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Bool.and_eq_true, decide_eq_true_eq] at hit
    calc
      v.testBit i = (2^i + (v - 2^i)).testBit i := by
        congr 1
        have ge := hit.1
        omega
      _ = !(v - 2^i).testBit i := Nat.testBit_two_pow_add_eq _ _
      _ = true := by simp [sigZeroStripe_sound hit.2]

def sigPatternGuard (width a b pat : Nat) : Nat :=
  sigBitGuard width a (pat.testBit 0) &&& sigBitGuard width b (pat.testBit 1)

theorem sigPatternGuard_sound {width a b pat v : Nat}
    (hit : (sigPatternGuard width a b pat).testBit v = true) : SigPattern a b pat v := by
  simp only [sigPatternGuard, Nat.testBit_and, Bool.and_eq_true] at hit
  exact ⟨sigBitGuard_sound hit.1, sigBitGuard_sound hit.2⟩


#print axioms PEqualNP.Outside.L_meta_48488.sigOccupied_testBit_of_bound
#print axioms PEqualNP.Outside.L_meta_48488.sigCross_pattern_sound
#print axioms PEqualNP.Outside.L_meta_48488.sigPatternGuard_sound

end PEqualNP.Outside.L_meta_48488
