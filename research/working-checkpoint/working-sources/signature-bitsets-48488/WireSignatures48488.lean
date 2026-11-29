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


end PEqualNP.Outside.L_meta_48488
