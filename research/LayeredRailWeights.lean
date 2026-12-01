import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator

/-- A single live state between two transition checks. -/
def railStateWeight (m i : ℕ) : ℕ := (2*m)*i+m

/-- At a transition check both adjacent states are live. -/
def railEdgeWeight (m i : ℕ) : ℕ := (2*m)*(i+1)

def railBankLive (m i w : ℕ) : Prop := (2*m)*i ≤ w ∧ w ≤ railEdgeWeight m i

/-- Choose the later live bank at a transition. -/
def railActiveBank (m L w : ℕ) : Fin (L+1) :=
  ⟨min L (w/(2*m)), Nat.lt_succ_of_le (min_le_left _ _)⟩

variable {m L i j w a b : ℕ}

theorem railStateWeight_form (m i : ℕ) : railStateWeight m i = (2*i+1)*m := by
  unfold railStateWeight
  ring

theorem railEdgeWeight_form (m i : ℕ) : railEdgeWeight m i = (2*i+2)*m := by
  unfold railEdgeWeight
  ring

theorem railStateWeight_zero (m : ℕ) : railStateWeight m 0 = m := by simp [railStateWeight]

theorem railEdgeWeight_eq (m i : ℕ) : railEdgeWeight m i = (2*m)*i+2*m := by
  unfold railEdgeWeight
  ring

theorem railStateWeight_mono (m : ℕ) : Monotone (railStateWeight m) := by
  intro i j before
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (2*m) before) m

theorem railStateWeight_strict (positive : 0 < m) : StrictMono (railStateWeight m) := by
  intro i j earlier
  apply Nat.add_lt_add_right
  exact Nat.mul_lt_mul_of_pos_left earlier (by omega)

theorem railStateWeight_lt_edge (positive : 0 < m) :
    railStateWeight m i < railEdgeWeight m i := by
  rw [railEdgeWeight_eq]
  unfold railStateWeight
  omega

theorem railEdgeWeight_lt_state_succ (positive : 0 < m) :
    railEdgeWeight m i < railStateWeight m (i+1) := by
  unfold railEdgeWeight railStateWeight
  omega

theorem railStateWeight_lt_next_bank (positive : 0 < m) :
    railStateWeight m L < (2*m)*(L+1) :=
  railStateWeight_lt_edge positive

theorem lt_railEdgeWeight_of_earlier (positive : 0 < m) (earlier : i < j) :
    railEdgeWeight m i < railEdgeWeight m j := by
  unfold railEdgeWeight
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem railBankLive_of_inside (lower : (2*m)*i < w) (upper : w < railEdgeWeight m i)
    (live : railBankLive m j w) : j = i := by
  rcases lt_trichotomy j i with earlier | equal | later
  · have order := Nat.mul_le_mul_left (2*m) (Nat.succ_le_of_lt earlier)
    simp only [Nat.succ_eq_add_one] at order
    unfold railBankLive railEdgeWeight at live
    omega
  · exact equal
  · have order := Nat.mul_le_mul_left (2*m) (Nat.succ_le_of_lt later)
    simp only [Nat.succ_eq_add_one] at order
    unfold railBankLive at live
    unfold railEdgeWeight at upper
    omega

theorem railBankLive_at_edge (positive : 0 < m) (live : railBankLive m j (railEdgeWeight m i)) :
    j = i ∨ j = i+1 := by
  rcases lt_trichotomy j i with earlier | equal | later
  · have bound := lt_railEdgeWeight_of_earlier positive earlier
    exact False.elim ((not_lt_of_ge live.2) bound)
  · exact Or.inl equal
  · right
    by_contra! different
    have next : i+1 < j := by omega
    have less := Nat.mul_lt_mul_of_pos_left next (show 0 < 2*m by omega)
    unfold railBankLive railEdgeWeight at live
    omega

theorem railBankLive_at_state (positive : 0 < m) (live : railBankLive m j (railStateWeight m i)) :
    j = i :=
  railBankLive_of_inside (by unfold railStateWeight; omega) (railStateWeight_lt_edge positive) live

theorem railEdgeWeight_ne_state (positive : 0 < m) : railEdgeWeight m j ≠ railStateWeight m i := by
  rw [railEdgeWeight_form,railStateWeight_form]
  intro same
  have digits := Nat.eq_of_mul_eq_mul_right positive same
  omega

/-- Between consecutive state layers only their mutual transition
weight can occur as a transition check. -/
theorem railEdgeWeight_index_of_between (positive : 0 < m)
    (lower : railStateWeight m i ≤ railEdgeWeight m j)
    (upper : railEdgeWeight m j ≤ railStateWeight m (i+1)) : j = i := by
  rcases lt_trichotomy j i with earlier | equal | later
  · have bound := Nat.mul_le_mul_left (2*m) (Nat.succ_le_of_lt earlier)
    simp only [Nat.succ_eq_add_one] at bound
    unfold railStateWeight railEdgeWeight at lower
    omega
  · exact equal
  · have bound : railEdgeWeight m (i+1) ≤ railEdgeWeight m j :=
      Nat.mul_le_mul_left (2*m) (Nat.add_le_add_right (Nat.succ_le_of_lt later) 1)
    exact False.elim ((not_lt_of_ge (bound.trans upper)) (railStateWeight_lt_edge positive))

theorem railActiveBank_val (positive : 0 < m) (ends : w ≤ railStateWeight m L) :
    (railActiveBank m L w).val = w/(2*m) := by
  have high : w < (L+1)*(2*m) := by
    rw [Nat.mul_comm (L+1)]
    exact ends.trans_lt (railStateWeight_lt_next_bank positive)
  have quotient := (Nat.div_lt_iff_lt_mul (show 0 < 2*m by omega)).mpr high
  exact min_eq_right (by omega)

theorem railActiveBank_live (positive : 0 < m) (ends : w ≤ railStateWeight m L) :
    railBankLive m (railActiveBank m L w).val w := by
  have divisor : 0 < 2*m := by omega
  rw [railActiveBank_val positive ends]
  constructor
  · simpa only [Nat.mul_comm] using Nat.div_mul_le_self w (2*m)
  · have strict := (Nat.div_lt_iff_lt_mul divisor).mp
      (Nat.lt_succ_self (w/(2*m)))
    unfold railEdgeWeight
    rw [Nat.mul_comm (2*m)]
    exact strict.le

theorem railActiveBank_at_state (positive : 0 < m) (i : Fin (L+1)) :
    railActiveBank m L (railStateWeight m i.val) = i := by
  have within : railStateWeight m i.val ≤ railStateWeight m L :=
    railStateWeight_mono m (by have := i.isLt; omega)
  apply Fin.ext
  exact railBankLive_at_state positive (railActiveBank_live positive within)

theorem railActiveBank_next (positive : 0 < m) (next : b = a+1)
    (ends : b ≤ railStateWeight m L) :
    (railActiveBank m L a).val = (railActiveBank m L b).val ∨
      b = railEdgeWeight m (railActiveBank m L a).val ∧
        (railActiveBank m L b).val = (railActiveBank m L a).val+1 := by
  have divisor : 0 < 2*m := by omega
  have aWithin : a ≤ railStateWeight m L := by omega
  rw [railActiveBank_val positive aWithin,railActiveBank_val positive ends]
  have order := Nat.div_le_div_right (c:=2*m) (show a ≤ b by omega)
  by_cases same : a/(2*m) = b/(2*m)
  · exact Or.inl same
  · right
    have up : a/(2*m)+1 ≤ b/(2*m) := by omega
    have enough : (a/(2*m)+1)*(2*m) ≤ b := (Nat.le_div_iff_mul_le divisor).mp up
    have before : a < (a/(2*m)+1)*(2*m) := (Nat.div_lt_iff_lt_mul divisor).mp (by omega)
    have equals : b = (a/(2*m)+1)*(2*m) := by omega
    refine ⟨by simpa [railEdgeWeight,Nat.mul_comm] using equals,?_⟩
    rw [equals,Nat.mul_div_cancel _ divisor]

end PEqualNP.ResolutionCover.SliceComparator
