import CorrelationBlockFormulation
import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open Polytope (correlation_block_formulation)

/-- At the inverse-log-squared scale, shifted correlation alone can
certify only a polynomial inequality bound on the switch-copy geometry. -/
theorem correlation_bound_at_log_square_error {n R T E D : ℕ} {δ L : ℝ}
    (nPos : 0 < n) (copiesPos : 0 < R) (denominatorPos : 0 < D) (two : 2≤T)
    (geometry : n*n*R ≤ T) (budget : T ≤ D*E*T.log2^2)
    (shift : (E:ℝ)/(R:ℝ) ≤ δ) (hard : CorrelationRelaxationBound n δ L) :
    L ≤ ((T+T^(D+1) : ℕ):ℝ) := by
  let ℓ := T.log2
  let m := D*ℓ
  let d := (n-1)/m
  let k := 1+d
  have TPos : 0 < T := by omega
  have logPos : 0 < ℓ := (Nat.le_log2 TPos.ne').mpr (by simpa using two)
  have mPos : 0 < m := Nat.mul_pos denominatorPos logPos
  have logLe : ℓ ≤ m := by
    simpa only [one_mul] using Nat.mul_le_mul_right ℓ (show 1 ≤ D from denominatorPos)
  have parts : (n-1)%m + m*d = n-1 := Nat.mod_add_div (n-1) m
  have enough : n ≤ k*m := by
    have rem := Nat.mod_lt (n-1) mPos
    have total : k*m = m+m*d := by dsimp only [k]; ring
    omega
  have kLe : k ≤ n := by
    have divLe : d ≤ n-1 := Nat.div_le_self _ _
    dsimp only [k]
    omega
  have quadratic : d*(D*ℓ^2) ≤ n*n := by
    by_cases short : n ≤ m
    · have floor : d=0 := Nat.div_eq_of_lt (by omega : n-1 < m)
      simp [floor]
    · have product : d*m ≤ n := (Nat.div_mul_le_self (n-1) m).trans (by omega)
      calc
        _ = (d*m)*ℓ := by dsimp only [m]; ring
        _ ≤ n*n := Nat.mul_le_mul product (logLe.trans (by omega))
  have residue : d*R ≤ E := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < D*ℓ^2)
    calc
      _ = (d*(D*ℓ^2))*R := by ring
      _ ≤ n*n*R := Nat.mul_le_mul_right R quadratic
      _ ≤ T := geometry
      _ ≤ D*E*T.log2^2 := budget
      _ = _ := by dsimp only [ℓ]; ring
  have castK : (k:ℝ)-1 = (d:ℝ) := by simp [k]
  have neededShift : (k:ℝ)-1 ≤ δ := by
    have RC : 0 < (R:ℝ) := by exact_mod_cast copiesPos
    rw [castK]
    exact ((le_div_iff₀ RC).mpr (by exact_mod_cast residue)).trans shift
  obtain ⟨P,⟨form⟩,contains,outside⟩ := correlation_block_formulation n k m enough
  have lower := hard _ P form contains (fun a x hx =>
    (neg_le_neg neededShift).trans (outside a x hx))
  have square : n*n ≤ T := calc
    _ ≤ n*n*R := by simpa only [mul_one] using Nat.mul_le_mul_left (n*n) (show 1 ≤ R from copiesPos)
    _ ≤ _ := geometry
  have nLe : n ≤ T := (by
    simpa only [mul_one] using Nat.mul_le_mul_left n (show 1 ≤ n from nPos) : n ≤ n*n).trans square
  have exponent : (2:ℕ)^m ≤ T^D := calc
    _ = (2^ℓ)^D := by dsimp only [m]; rw [Nat.mul_comm D ℓ,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le TPos.ne') D
  have cap : n*n+k*2^m ≤ T+T^(D+1) := calc
    _ ≤ T+T*T^D := Nat.add_le_add square (Nat.mul_le_mul (kLe.trans nLe) exponent)
    _ = _ := by rw [pow_succ']
  exact lower.trans (by exact_mod_cast cap)

end PEqualNP.ResolutionCover.ScaledMaxPlus
