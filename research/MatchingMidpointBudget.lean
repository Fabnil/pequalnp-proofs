import RobustMatchingMidpoints

namespace PEqualNP.ResolutionCover.MatchingStarCNF

theorem matching_edge_card_le_square (n : ℕ) : Fintype.card (Edge n) ≤ n^2 := by
  calc
    _ ≤ Fintype.card (Fin n × Fin n) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp [pow_two]

/-- The floor of the inverse-square-logarithmic error budget passes the
board-size test whenever `n` is at most `j` times the logarithm. -/
theorem matching_midpoint_log_square_floor {K n j T : ℕ} (dimension : n ≤ j*T.log2) :
    K*(2773*n^2)*(T/(K*2773*j^2*T.log2^2)) ≤ T := by
  let W := K*2773*j^2*T.log2^2
  have square : n^2 ≤ j^2*T.log2^2 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left dimension _
  have cost : K*(2773*n^2) ≤ W := by
    simpa only [W,mul_assoc] using Nat.mul_le_mul_left (K*2773) square
  calc
    _ ≤ W*(T/W) := Nat.mul_le_mul_right _ cost
    _ ≤ T := by simpa only [mul_comm] using Nat.div_mul_le_self T W

/-- A fixed polynomial circuit budget fits below the matching formulation
lower bound when the switch exponent is a small enough fraction of `n`. -/
theorem matching_midpoint_polynomial_budget_lt {n j r k c T a L : ℕ}
    (nEq : n = j*r) (rPos : 0 < r) (kPos : 0 < k) (cPos : 0 < c)
    (jLarge : (5*k+4)*c ≤ j) (Tpos : 0 < T) (logHigh : T.log2 ≤ 4*r)
    (dimension : n^2 ≤ T) (size : a ≤ T^k) (hard : 2^(n/c) ≤ L) :
    2*a+2*Fintype.card (Edge n)+3 < L := by
  have board : T ≤ 2^(5*r) := Nat.lt_log2_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have power : T^k ≤ 2^((5*k)*r) := calc
    _ ≤ (2^(5*r))^k := Nat.pow_le_pow_left board _
    _ = _ := by rw [← pow_mul]; congr 1; ring
  have base : T ≤ T^k := calc
    _ = T^1 := (pow_one T).symm
    _ ≤ _ := Nat.pow_le_pow_right Tpos kPos
  have edges : Fintype.card (Edge n) ≤ T^k :=
    (matching_edge_card_le_square n).trans (dimension.trans base)
  have one : 1 ≤ T^k := Nat.pow_pos Tpos
  have count : 2*a+2*Fintype.card (Edge n)+3 ≤ 8*T^k := by omega
  have exponent : (5*k+4)*r ≤ n/c := by
    apply (Nat.le_div_iff_mul_le cPos).mpr
    rw [nEq]
    calc
      _ = ((5*k+4)*c)*r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ jLarge
  have strict : (5*k)*r+3 < n/c := by
    rw [add_mul] at exponent
    omega
  calc
    _ ≤ 8*T^k := count
    _ ≤ 8*2^((5*k)*r) := Nat.mul_le_mul_left _ power
    _ = 2^((5*k)*r+3) := by rw [pow_add]; norm_num; ring
    _ < 2^(n/c) := Nat.pow_lt_pow_right (by decide) strict
    _ ≤ _ := hard

end PEqualNP.ResolutionCover.MatchingStarCNF
