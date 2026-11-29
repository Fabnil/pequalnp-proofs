import ResolutionWidthTripleCover

/-!
Exponential ordinary resolution length for degree-three triple exact cover.

The cubic expander proof is from L-pcx-409, and the size-to-width theorem is
from the project's ProofComplexity helpers. Those source adaptations retain
the project Apache-2.0 license.

Compile ResolutionWidthTripleCover.lean first. Add the directory containing
its olean to LEAN_PATH when checking this file with the project's toolchain.
-/
namespace PEqualNP.Outside.L_pcx_409_aux

lemma pow_mul_choose_ge (N t : ℕ) (ht : t ≤ N) :
    N ^ t ≤ t ^ t * Nat.choose N t := by
  have hfac : 0 < t.factorial := Nat.factorial_pos t
  apply Nat.le_of_mul_le_mul_right _ hfac
  have h1 : N ^ t * t.factorial = ∏ i ∈ Finset.range t, (N * (t - i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    clear ht hfac
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [← ih, Nat.factorial_succ, mul_comm]
  have hdesc : N.descFactorial t = ∏ i ∈ Finset.range t, (N - i) := by
    clear ht hfac h1
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih, mul_comm]
  have h2 : t ^ t * Nat.choose N t * t.factorial = ∏ i ∈ Finset.range t, (t * (N - i)) := by
    rw [mul_assoc, mul_comm (Nat.choose N t), ← Nat.descFactorial_eq_factorial_mul_choose,
      hdesc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [h1, h2]
  apply Finset.prod_le_prod
  intro i hi
  have hi' : i < t := Finset.mem_range.mp hi
  have hle : i ≤ t := le_of_lt hi'
  have hleN : i ≤ N := le_trans hle ht
  zify [hle, hleN]
  nlinarith

lemma factorial_mul_choose_le_pow (M r : ℕ) :
    r.factorial * Nat.choose M r ≤ M ^ r := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow M r

lemma two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hm : 1 ≤ m' + 1 := by omega
      have h1 := ih hm
      simp only [Nat.add_sub_cancel] at h1 ⊢
      rw [Nat.factorial_succ, pow_succ']
      have h2 : 2 ≤ m' + 2 := by omega
      exact Nat.mul_le_mul h2 h1

lemma succ_pow_le_three_mul_pow (r : ℕ) : (r + 1) ^ r ≤ 3 * r ^ r := by
  cases r with
  | zero => simp
  | succ m =>
    set r := m + 1
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [Nat.add_comm r 1, add_pow]
    simp only [one_pow, one_mul, Nat.cast_id]
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.sub_zero, mul_one]
    have hsum : ∑ k ∈ Finset.range r, 2 ^ r * (r ^ (r - (k + 1)) * Nat.choose r (k + 1)) ≤
        ∑ k ∈ Finset.range r, 2 ^ (r - k) * r ^ r := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k < r := Finset.mem_range.mp hk
      have hfac := two_pow_pred_le_factorial (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hfac
      have hch := factorial_mul_choose_le_pow r (k + 1)
      have hstep : 2 ^ k * Nat.choose r (k + 1) ≤ r ^ (k + 1) :=
        le_trans (Nat.mul_le_mul_right _ hfac) hch
      have hpow2 : 2 ^ r = 2 ^ (r - k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hkr)]
      have hpowr : r ^ (r - (k + 1)) * r ^ (k + 1) = r ^ r := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc 2 ^ r * (r ^ (r - (k + 1)) * Nat.choose r (k + 1))
          = 2 ^ (r - k) * (r ^ (r - (k + 1)) * (2 ^ k * Nat.choose r (k + 1))) := by
            rw [hpow2]; ring
        _ ≤ 2 ^ (r - k) * (r ^ (r - (k + 1)) * r ^ (k + 1)) := by gcongr
        _ = 2 ^ (r - k) * r ^ r := by rw [hpowr]
    have hgeo : ∑ k ∈ Finset.range r, 2 ^ (r - k) ≤ 2 * 2 ^ r := by
      clear hsum hpos
      induction r with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        have h1 : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
        omega
    calc ∑ k ∈ Finset.range r, 2 ^ r * (r ^ (r - (k + 1)) * Nat.choose r (k + 1)) +
          2 ^ r * r ^ r
        ≤ ∑ k ∈ Finset.range r, 2 ^ (r - k) * r ^ r + 2 ^ r * r ^ r := by gcongr
      _ = (∑ k ∈ Finset.range r, 2 ^ (r - k)) * r ^ r + 2 ^ r * r ^ r := by
          rw [Finset.sum_mul]
      _ ≤ (2 * 2 ^ r) * r ^ r + 2 ^ r * r ^ r := by gcongr
      _ = 2 ^ r * (3 * r ^ r) := by ring

lemma three_pow_mul_factorial_ge_pow (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  induction r with
  | zero => simp
  | succ m ih =>
    have h1 := succ_pow_le_three_mul_pow m
    calc (m + 1) ^ (m + 1) = (m + 1) * (m + 1) ^ m := by rw [pow_succ']
      _ ≤ (m + 1) * (3 * m ^ m) := Nat.mul_le_mul_left _ h1
      _ ≤ (m + 1) * (3 * (3 ^ m * m.factorial)) := by gcongr
      _ = 3 ^ (m + 1) * (m + 1).factorial := by
          rw [pow_succ', Nat.factorial_succ]; ring

lemma choose_le_choose_succ (N k : ℕ) (hk : 2 * k + 1 ≤ N) :
    Nat.choose N k ≤ Nat.choose N (k + 1) := by
  have hf1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ N by omega)
  have hf2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ N by omega)
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have heq : (k + 1) * Nat.choose N (k + 1) * (k.factorial * (N - (k + 1)).factorial) =
      (N - k) * Nat.choose N k * (k.factorial * (N - (k + 1)).factorial) := by
    calc (k + 1) * Nat.choose N (k + 1) * (k.factorial * (N - (k + 1)).factorial)
        = Nat.choose N (k + 1) * (k + 1).factorial * (N - (k + 1)).factorial := by
          rw [Nat.factorial_succ]; ring
      _ = N.factorial := hf2
      _ = Nat.choose N k * k.factorial * (N - k).factorial := hf1.symm
      _ = (N - k) * Nat.choose N k * (k.factorial * (N - (k + 1)).factorial) := by
          rw [hsub, Nat.factorial_succ, ← hsub]; ring
  have hpos : 0 < k.factorial * (N - (k + 1)).factorial := by
    exact Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (N - (k + 1)))
  have hmul : (k + 1) * Nat.choose N (k + 1) = (N - k) * Nat.choose N k :=
    Nat.eq_of_mul_eq_mul_right hpos heq
  have h1 : k + 1 ≤ N - k := by omega
  have h2 : (k + 1) * Nat.choose N k ≤ (k + 1) * Nat.choose N (k + 1) := by
    rw [hmul]; exact Nat.mul_le_mul_right _ h1
  exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos k)

lemma choose_mono_half (N t a : ℕ) (hta : t ≤ a) (ha : 2 * a ≤ N) :
    Nat.choose N t ≤ Nat.choose N a := by
  induction a with
  | zero =>
    have : t = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    by_cases htk : t ≤ k
    · exact le_trans (ih htk (by omega)) (choose_le_choose_succ N k (by omega))
    · have : t = k + 1 := by omega
      subst this; exact le_rfl

lemma choose_le_choose_of_mid (N t a : ℕ) (h1 : t ≤ a) (h2 : a + t ≤ N) :
    Nat.choose N t ≤ Nat.choose N a := by
  by_cases ha : 2 * a ≤ N
  · exact choose_mono_half N t a h1 ha
  · have hsym : Nat.choose N a = Nat.choose N (N - a) := by
      rw [Nat.choose_symm (by omega)]
    rw [hsym]
    exact choose_mono_half N t (N - a) (by omega) (by omega)

lemma key_binom_ineq (N r : ℕ) (hr : 1 ≤ r) (hN : 64 * r ≤ N) :
    2 ^ r * 4 * (r + 1) ^ 3 * Nat.choose (4 * N) r * (Nat.choose N r) ^ 2 * 2 <
      (Nat.choose N (16 * r)) ^ 2 := by
  have hrpos : 0 < r := by omega
  have hNpos : 0 < N := by omega
  have hfac3 : r ^ (3 * r) ≤ 27 ^ r * r.factorial ^ 3 := by
    have h := three_pow_mul_factorial_ge_pow r
    have h3 : (r ^ r) ^ 3 ≤ (3 ^ r * r.factorial) ^ 3 := Nat.pow_le_pow_left h 3
    calc r ^ (3 * r) = (r ^ r) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ (3 ^ r * r.factorial) ^ 3 := h3
      _ = 27 ^ r * r.factorial ^ 3 := by
          rw [mul_pow, ← pow_mul, mul_comm r 3, pow_mul]
          norm_num
  have hch1 : r.factorial * Nat.choose (4 * N) r ≤ (4 * N) ^ r :=
    factorial_mul_choose_le_pow (4 * N) r
  have hch2 : (r.factorial * Nat.choose N r) ^ 2 ≤ (N ^ r) ^ 2 :=
    Nat.pow_le_pow_left (factorial_mul_choose_le_pow N r) 2
  have htop : r ^ (3 * r) * (Nat.choose (4 * N) r * (Nat.choose N r) ^ 2) ≤
      108 ^ r * N ^ (3 * r) := by
    calc r ^ (3 * r) * (Nat.choose (4 * N) r * (Nat.choose N r) ^ 2)
        ≤ (27 ^ r * r.factorial ^ 3) * (Nat.choose (4 * N) r * (Nat.choose N r) ^ 2) :=
          Nat.mul_le_mul_right _ hfac3
      _ = 27 ^ r * ((r.factorial * Nat.choose (4 * N) r) * (r.factorial * Nat.choose N r) ^ 2) := by
          ring
      _ ≤ 27 ^ r * ((4 * N) ^ r * (N ^ r) ^ 2) := by gcongr
      _ = 108 ^ r * N ^ (3 * r) := by
          rw [mul_pow, ← pow_mul]
          have h108 : (27 : ℕ) ^ r * 4 ^ r = 108 ^ r := by rw [← mul_pow]; norm_num
          have hN3 : N ^ r * N ^ (r * 2) = N ^ (3 * r) := by rw [← pow_add]; congr 1; ring
          calc 27 ^ r * (4 ^ r * N ^ r * N ^ (r * 2))
              = (27 ^ r * 4 ^ r) * (N ^ r * N ^ (r * 2)) := by ring
            _ = 108 ^ r * N ^ (3 * r) := by rw [h108, hN3]
  have hbot1 : N ^ (16 * r) ≤ (16 * r) ^ (16 * r) * Nat.choose N (16 * r) :=
    pow_mul_choose_ge N (16 * r) (by omega)
  have hbot : N ^ (32 * r) ≤ (16 * r) ^ (32 * r) * (Nat.choose N (16 * r)) ^ 2 := by
    have h2 := Nat.pow_le_pow_left hbot1 2
    rw [mul_pow, ← pow_mul, ← pow_mul] at h2
    have e1 : 16 * r * 2 = 32 * r := by ring
    rwa [e1] at h2
  have hmulpos : 0 < r ^ (3 * r) * (16 * r) ^ (32 * r) := by positivity
  apply Nat.lt_of_mul_lt_mul_left (a := r ^ (3 * r) * (16 * r) ^ (32 * r))
  have hr1 : r + 1 ≤ 2 ^ r := by
    clear hN hfac3 hch1 hch2 htop hbot1 hbot hmulpos
    induction r with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        have h := ih (by omega)
        rw [pow_succ']
        omega
  have hr1cube : 8 * (r + 1) ^ 3 ≤ 64 ^ r := by
    have hc : (r + 1) ^ 3 ≤ (2 ^ r) ^ 3 := Nat.pow_le_pow_left hr1 3
    have h8 : 8 ≤ 8 ^ r := by
      have : 8 ^ 1 ≤ 8 ^ r := Nat.pow_le_pow_right (by omega) hr
      simpa using this
    calc 8 * (r + 1) ^ 3 ≤ 8 ^ r * (2 ^ r) ^ 3 := Nat.mul_le_mul h8 hc
      _ = 64 ^ r := by
          rw [← pow_mul, mul_comm r 3, pow_mul, ← mul_pow]
          norm_num
  have hconst : 64 * 2 * 108 * 16 ^ 32 < 64 ^ 29 := by decide
  have hconst_r : (64 * 2 * 108 * 16 ^ 32) ^ r < (64 ^ 29) ^ r :=
    Nat.pow_lt_pow_left hconst (by omega)
  have hNpow : (64 ^ 29) ^ r * r ^ (29 * r) ≤ N ^ (29 * r) := by
    calc (64 ^ 29) ^ r * r ^ (29 * r) = (64 * r) ^ (29 * r) := by
          rw [← pow_mul, mul_pow]
      _ ≤ N ^ (29 * r) := Nat.pow_le_pow_left hN (29 * r)
  have hN32 : N ^ (3 * r) * N ^ (29 * r) = N ^ (32 * r) := by
    rw [← pow_add]; congr 1; ring
  have h16split : (16 * r) ^ (32 * r) = (16 ^ 32) ^ r * (r ^ (3 * r) * r ^ (29 * r)) := by
    rw [mul_pow, ← pow_mul, ← pow_add]
    congr 1; congr 1; ring
  have hLHS : r ^ (3 * r) * (16 * r) ^ (32 * r) *
      (2 ^ r * 4 * (r + 1) ^ 3 * Nat.choose (4 * N) r * (Nat.choose N r) ^ 2 * 2) ≤
      (64 * 2 * 108 * 16 ^ 32) ^ r * (r ^ (3 * r) * r ^ (29 * r) * N ^ (3 * r)) := by
    calc r ^ (3 * r) * (16 * r) ^ (32 * r) *
          (2 ^ r * 4 * (r + 1) ^ 3 * Nat.choose (4 * N) r * (Nat.choose N r) ^ 2 * 2)
        = (8 * (r + 1) ^ 3) * 2 ^ r * (16 * r) ^ (32 * r) *
          (r ^ (3 * r) * (Nat.choose (4 * N) r * (Nat.choose N r) ^ 2)) := by ring
      _ ≤ 64 ^ r * 2 ^ r * (16 * r) ^ (32 * r) * (108 ^ r * N ^ (3 * r)) := by gcongr
      _ = (64 ^ r * 2 ^ r * 108 ^ r * (16 ^ 32) ^ r) *
          (r ^ (3 * r) * r ^ (29 * r) * N ^ (3 * r)) := by rw [h16split]; ring
      _ = (64 * 2 * 108 * 16 ^ 32) ^ r * (r ^ (3 * r) * r ^ (29 * r) * N ^ (3 * r)) := by
          simp only [mul_pow]
  have hRHS : (64 ^ 29) ^ r * (r ^ (3 * r) * r ^ (29 * r) * N ^ (3 * r)) ≤
      r ^ (3 * r) * (16 * r) ^ (32 * r) * (Nat.choose N (16 * r)) ^ 2 := by
    calc (64 ^ 29) ^ r * (r ^ (3 * r) * r ^ (29 * r) * N ^ (3 * r))
        = r ^ (3 * r) * (N ^ (3 * r) * ((64 ^ 29) ^ r * r ^ (29 * r))) := by ring
      _ ≤ r ^ (3 * r) * (N ^ (3 * r) * N ^ (29 * r)) := by gcongr
      _ = r ^ (3 * r) * N ^ (32 * r) := by rw [hN32]
      _ ≤ r ^ (3 * r) * ((16 * r) ^ (32 * r) * (Nat.choose N (16 * r)) ^ 2) :=
          Nat.mul_le_mul_left _ hbot
      _ = r ^ (3 * r) * (16 * r) ^ (32 * r) * (Nat.choose N (16 * r)) ^ 2 := by ring
  have hmid : 0 < r ^ (3 * r) * r ^ (29 * r) * N ^ (3 * r) := by positivity
  exact lt_of_le_of_lt hLHS (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hconst_r hmid) hRHS)

def railMass (N : ℕ) (y : Bool × (Bool × Fin N) → Bool) : ℕ :=
  (Finset.univ.filter (fun u : Bool × (Bool × Fin N) => y u = true)).card

def railRed (N : ℕ) (y : Bool × (Bool × Fin N) → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Bool × Fin N => y (false, i) ≠ y (true, i))).card

def railBlue (N : ℕ) [NeZero N] (y : Bool × (Bool × Fin N) → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Bool × Fin N =>
    y (false, i) ≠ y (true, (i.1, i.2 + 1)))).card

def railCross0 (N : ℕ) (y : Bool × (Bool × Fin N) → Bool) (p0 : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter (fun k : Fin N =>
    y (false, (false, k)) ≠ y (true, (true, p0 k)))).card

def railCross1 (N : ℕ) (y : Bool × (Bool × Fin N) → Bool) (p1 : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter (fun k : Fin N =>
    y (false, (true, k)) ≠ y (true, (false, p1 k)))).card

def mkCrossPerm (N : ℕ) (p0 p1 : Equiv.Perm (Fin N)) : Equiv.Perm (Bool × Fin N) where
  toFun := fun i => if i.1 then (false, p1 i.2) else (true, p0 i.2)
  invFun := fun i => if i.1 then (false, p0.symm i.2) else (true, p1.symm i.2)
  left_inv := by
    intro ⟨b, k⟩
    cases b <;> simp
  right_inv := by
    intro ⟨b, k⟩
    cases b <;> simp

lemma mkCrossPerm_fst (N : ℕ) (p0 p1 : Equiv.Perm (Fin N)) (i : Bool × Fin N) :
    (mkCrossPerm N p0 p1 i).1 = !i.1 := by
  rcases i with ⟨b, k⟩
  cases b <;> rfl

lemma card_filter_le_of_finset_sum {α : Type*} [Fintype α] [DecidableEq α] (r : ℕ) :
    (Finset.univ.filter (fun S : Finset α => S.card ≤ r)).card =
      ∑ k ∈ Finset.range (r + 1), Nat.choose (Fintype.card α) k := by
  have h : Finset.univ.filter (fun S : Finset α => S.card ≤ r) =
      (Finset.range (r + 1)).biUnion (fun k => Finset.powersetCard k (Finset.univ : Finset α)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hS; exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨k, hk, hcard⟩; omega
  rw [h, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_powersetCard, Finset.card_univ]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hi hj
    rw [Finset.mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

lemma sum_choose_le (M r : ℕ) (hr : 2 * r ≤ M) :
    ∑ k ∈ Finset.range (r + 1), Nat.choose M k ≤ (r + 1) * Nat.choose M r := by
  calc ∑ k ∈ Finset.range (r + 1), Nat.choose M k
      ≤ ∑ _k ∈ Finset.range (r + 1), Nat.choose M r := by
        apply Finset.sum_le_sum
        intro k hk
        exact choose_mono_half M k r (by have := Finset.mem_range.mp hk; omega) hr
    _ = (r + 1) * Nat.choose M r := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma bdry_inj_rail (N : ℕ) [NeZero N] (hN : 0 < N)
    (y1 y2 : Bool × (Bool × Fin N) → Bool)
    (h0 : y1 (true, (false, ⟨0, hN⟩)) = y2 (true, (false, ⟨0, hN⟩)))
    (h1 : y1 (true, (true, ⟨0, hN⟩)) = y2 (true, (true, ⟨0, hN⟩)))
    (hred : ∀ i : Bool × Fin N,
      (y1 (false, i) ≠ y1 (true, i)) ↔ (y2 (false, i) ≠ y2 (true, i)))
    (hblue : ∀ i : Bool × Fin N,
      (y1 (false, i) ≠ y1 (true, (i.1, i.2 + 1))) ↔
        (y2 (false, i) ≠ y2 (true, (i.1, i.2 + 1)))) :
    y1 = y2 := by
  have hstep : ∀ (a b c d : Bool), a = c → ((b ≠ a) ↔ (d ≠ c)) → b = d := by
    intro a b c d hac hiff
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  have hrail : ∀ (r : Bool) (k : ℕ) (hk : k < N),
      y1 (true, (r, ⟨k, hk⟩)) = y2 (true, (r, ⟨k, hk⟩)) ∧
      y1 (false, (r, ⟨k, hk⟩)) = y2 (false, (r, ⟨k, hk⟩)) := by
    intro r k
    induction k with
    | zero =>
      intro hk
      have ht : y1 (true, (r, ⟨0, hk⟩)) = y2 (true, (r, ⟨0, hk⟩)) := by
        cases r
        · exact h0
        · exact h1
      exact ⟨ht, hstep _ _ _ _ ht (hred (r, ⟨0, hk⟩))⟩
    | succ m ih =>
      intro hk
      have hm : m < N := by omega
      have hprev := ih hm
      have hsucc : (⟨m, hm⟩ : Fin N) + 1 = ⟨m + 1, hk⟩ := by
        apply Fin.ext
        have h1' : (1 : Fin N).val = 1 % N := rfl
        have hmod : (m + 1 % N) % N = m + 1 := by
          by_cases hN1 : N = 1
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt hk]
        exact hmod
      have hb := hblue (r, ⟨m, hm⟩)
      rw [hsucc] at hb
      have ht : y1 (true, (r, ⟨m + 1, hk⟩)) = y2 (true, (r, ⟨m + 1, hk⟩)) := by
        have hb' : (y1 (true, (r, ⟨m + 1, hk⟩)) ≠ y1 (false, (r, ⟨m, hm⟩))) ↔
            (y2 (true, (r, ⟨m + 1, hk⟩)) ≠ y2 (false, (r, ⟨m, hm⟩))) := by
          simpa [ne_comm] using hb
        exact hstep _ _ _ _ hprev.2 hb'
      exact ⟨ht, hstep _ _ _ _ ht (hred (r, ⟨m + 1, hk⟩))⟩
  funext ⟨side, r, k⟩
  cases side
  · exact (hrail r k.val k.isLt).2
  · exact (hrail r k.val k.isLt).1

lemma card_filter_bool_prod {α : Type*} [Fintype α] [DecidableEq α]
    (P : Bool × α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun a : α => P (false, a))).card +
      (Finset.univ.filter (fun a : α => P (true, a))).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]

lemma decide_ne_xor_iff (a b c : Bool) : (decide (a ≠ c) ≠ decide (b ≠ c)) ↔ (a ≠ b) := by
  cases a <;> cases b <;> cases c <;> decide

lemma decide_ne_xor_not_iff (a b c : Bool) : (decide (a ≠ c) ≠ decide (b ≠ !c)) ↔ (a = b) := by
  cases a <;> cases b <;> cases c <;> decide

lemma xor_eq_iff_false (a b r : Bool) :
    (decide (a ≠ false) = decide (b ≠ !r)) ↔ decide (a ≠ b) ≠ r := by
  cases a <;> cases b <;> cases r <;> decide

lemma xor_eq_iff_true (a b r : Bool) :
    (decide (a ≠ r) = decide (b ≠ true)) ↔ decide (a ≠ b) ≠ r := by
  cases a <;> cases b <;> cases r <;> decide

lemma port_step_bool (x1 x2 r y1f y2t y2f y1t : Bool) :
    (if decide (x1 ≠ x2) ≠ r then 2 else 0) ≤
    (if y1f = y2t then 1 else 0) +
    (if y2f = y1t then 1 else 0) +
    ((decide (y1f ≠ decide (x1 ≠ false))).toNat +
     (decide (y1t ≠ decide (x1 ≠ true))).toNat) +
    ((decide (y2f ≠ decide (x2 ≠ r))).toNat +
     (decide (y2t ≠ decide (x2 ≠ !r))).toNat) := by
  cases x1 <;> cases x2 <;> cases r <;> cases y1f <;> cases y2t <;> cases y2f <;> cases y1t <;> decide

lemma card_rail_bdry_le (N r : ℕ) [NeZero N] (hN : 0 < N) (hr : 2 * r ≤ 4 * N) :
    (Finset.univ.filter (fun y : Bool × (Bool × Fin N) → Bool =>
      railRed N y + railBlue N y ≤ r)).card ≤ 4 * (r + 1) * Nat.choose (4 * N) r := by
  let Edge := Bool × (Bool × Fin N)
  let mkBdry : (Bool × (Bool × Fin N) → Bool) → (Bool × Bool) × Finset Edge := fun y =>
    ((y (true, (false, ⟨0, hN⟩)), y (true, (true, ⟨0, hN⟩))),
     Finset.univ.filter (fun e : Edge =>
       if e.1 then y (false, e.2) ≠ y (true, (e.2.1, e.2.2 + 1))
       else y (false, e.2) ≠ y (true, e.2)))
  have hcardB : ∀ y, (mkBdry y).2.card = railRed N y + railBlue N y := by
    intro y
    exact card_filter_bool_prod (fun e : Edge =>
      if e.1 then y (false, e.2) ≠ y (true, (e.2.1, e.2.2 + 1))
      else y (false, e.2) ≠ y (true, e.2))
  have hinj : Function.Injective mkBdry := by
    intro y1 y2 h
    have hp : (mkBdry y1).1 = (mkBdry y2).1 := congrArg Prod.fst h
    have hs : (mkBdry y1).2 = (mkBdry y2).2 := congrArg Prod.snd h
    have h0 : y1 (true, (false, ⟨0, hN⟩)) = y2 (true, (false, ⟨0, hN⟩)) :=
      congrArg Prod.fst hp
    have h1 : y1 (true, (true, ⟨0, hN⟩)) = y2 (true, (true, ⟨0, hN⟩)) :=
      congrArg Prod.snd hp
    have hred : ∀ i, (y1 (false, i) ≠ y1 (true, i)) ↔ (y2 (false, i) ≠ y2 (true, i)) := by
      intro i
      have := Finset.ext_iff.mp hs (false, i)
      simpa [mkBdry] using this
    have hblue : ∀ i,
        (y1 (false, i) ≠ y1 (true, (i.1, i.2 + 1))) ↔
          (y2 (false, i) ≠ y2 (true, (i.1, i.2 + 1))) := by
      intro i
      have := Finset.ext_iff.mp hs (true, i)
      simpa [mkBdry] using this
    exact bdry_inj_rail N hN y1 y2 h0 h1 hred hblue
  let target : Finset ((Bool × Bool) × Finset Edge) :=
    Finset.univ ×ˢ (Finset.univ.filter (fun S : Finset Edge => S.card ≤ r))
  have hsub : (Finset.univ.filter (fun y => railRed N y + railBlue N y ≤ r)).image mkBdry ⊆
      target := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [target, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
    rw [hcardB y]
    exact hy
  have hcard1 : (Finset.univ.filter (fun y => railRed N y + railBlue N y ≤ r)).card ≤
      target.card := by
    rw [← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card hsub
  have hEdge : Fintype.card Edge = 4 * N := by
    simp [Edge, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  have htarget : target.card = 4 * ∑ k ∈ Finset.range (r + 1), Nat.choose (4 * N) k := by
    rw [Finset.card_product, Finset.card_univ, card_filter_le_of_finset_sum, hEdge]
    simp
  calc (Finset.univ.filter (fun y => railRed N y + railBlue N y ≤ r)).card
      ≤ 4 * ∑ k ∈ Finset.range (r + 1), Nat.choose (4 * N) k := by rwa [htarget] at hcard1
    _ ≤ 4 * ((r + 1) * Nat.choose (4 * N) r) :=
        Nat.mul_le_mul_left 4 (sum_choose_le (4 * N) r hr)
    _ = 4 * (r + 1) * Nat.choose (4 * N) r := by ring

lemma card_perm_image_eq (N : ℕ) (S U : Finset (Fin N)) (hSU : S.card = U.card) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin N) => S.image p = U)).card =
      S.card.factorial * (N - S.card).factorial := by
  classical
  let e1 : {p : Equiv.Perm (Fin N) // S.image p = U} ≃
      ({x : Fin N // x ∈ S} ≃ {x : Fin N // x ∈ U}) ×
      ({x : Fin N // x ∉ S} ≃ {x : Fin N // x ∉ U}) :=
    { toFun := fun ⟨p, hp⟩ =>
        (⟨fun x => ⟨p x.1, by rw [← hp]; exact Finset.mem_image_of_mem p x.2⟩,
          fun y => ⟨p.symm y.1, by
            have hy : y.1 ∈ S.image p := by rw [hp]; exact y.2
            rcases Finset.mem_image.mp hy with ⟨x, hx, hpx⟩
            have : p.symm y.1 = x := by rw [← hpx, p.symm_apply_apply]
            rwa [this]⟩,
          fun x => by ext; simp,
          fun y => by ext; simp⟩,
         ⟨fun x => ⟨p x.1, by
            intro hmem
            rw [← hp] at hmem
            rcases Finset.mem_image.mp hmem with ⟨z, hz, hpz⟩
            have : z = x.1 := p.injective hpz
            exact x.2 (this ▸ hz)⟩,
          fun y => ⟨p.symm y.1, by
            intro hmem
            have h1 : p (p.symm y.1) ∈ S.image p := Finset.mem_image_of_mem p hmem
            rw [hp, p.apply_symm_apply] at h1
            exact y.2 h1⟩,
          fun x => by ext; simp,
          fun y => by ext; simp⟩)
      invFun := fun ⟨f, g⟩ =>
        ⟨⟨fun x => if hx : x ∈ S then (f ⟨x, hx⟩).1 else (g ⟨x, hx⟩).1,
          fun y => if hy : y ∈ U then (f.symm ⟨y, hy⟩).1 else (g.symm ⟨y, hy⟩).1,
          fun x => by
            by_cases hx : x ∈ S
            · simp only [hx, ↓reduceDIte, (f ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
            · simp only [hx, ↓reduceDIte, (g ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply],
          fun y => by
            by_cases hy : y ∈ U
            · simp only [hy, ↓reduceDIte, (f.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
            · simp only [hy, ↓reduceDIte, (g.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]⟩,
         by
           ext y
           simp only [Finset.mem_image, Equiv.coe_fn_mk]
           constructor
           · rintro ⟨x, hx, rfl⟩
             simp only [hx, ↓reduceDIte, (f ⟨x, hx⟩).2]
           · intro hy
             refine ⟨(f.symm ⟨y, hy⟩).1, (f.symm ⟨y, hy⟩).2, ?_⟩
             simp only [(f.symm ⟨y, hy⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]⟩
      left_inv := fun ⟨p, hp⟩ => by
        ext x
        by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun ⟨f, g⟩ => by
        ext x
        · simp [x.2]
        · simp [x.2] }
  have hc1 : (Finset.univ.filter (fun p : Equiv.Perm (Fin N) => S.image p = U)).card =
      Fintype.card {p : Equiv.Perm (Fin N) // S.image p = U} := by
    rw [Fintype.card_subtype]
  rw [hc1, Fintype.card_congr e1, Fintype.card_prod]
  have hS : Fintype.card {x : Fin N // x ∈ S} = S.card := Fintype.card_coe S
  have hU : Fintype.card {x : Fin N // x ∈ U} = U.card := Fintype.card_coe U
  have hSc : Fintype.card {x : Fin N // x ∉ S} = N - S.card := by
    have := Fintype.card_subtype_compl (fun x : Fin N => x ∈ S)
    rw [Fintype.card_fin, hS] at this
    exact this
  have hUc : Fintype.card {x : Fin N // x ∉ U} = N - U.card := by
    have := Fintype.card_subtype_compl (fun x : Fin N => x ∈ U)
    rw [Fintype.card_fin, hU] at this
    exact this
  have he1 : Fintype.card ({x : Fin N // x ∈ S} ≃ {x : Fin N // x ∈ U}) = S.card.factorial := by
    have eS : {x : Fin N // x ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq hS
    have eU : {x : Fin N // x ∈ U} ≃ Fin S.card := Fintype.equivFinOfCardEq (hU.trans hSU.symm)
    rw [Fintype.card_congr (Equiv.equivCongr eS eU), Fintype.card_perm, Fintype.card_fin]
  have he2 : Fintype.card ({x : Fin N // x ∉ S} ≃ {x : Fin N // x ∉ U}) =
      (N - S.card).factorial := by
    have eSc : {x : Fin N // x ∉ S} ≃ Fin (N - S.card) := Fintype.equivFinOfCardEq hSc
    have eUc : {x : Fin N // x ∉ U} ≃ Fin (N - S.card) :=
      Fintype.equivFinOfCardEq (by rw [hUc, hSU])
    rw [Fintype.card_congr (Equiv.equivCongr eSc eUc), Fintype.card_perm, Fintype.card_fin]
  rw [he1, he2]

lemma card_perm_cross_le (N r : ℕ) (S T : Finset (Fin N)) (hr : 2 * r ≤ N) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin N) =>
      (Finset.univ.filter (fun k : Fin N => (k ∈ S) ≠ (p k ∈ T))).card ≤ r)).card *
      Nat.choose N S.card ≤ N.factorial * ((r + 1) * Nat.choose N r) := by
  classical
  have hdiff : ∀ p : Equiv.Perm (Fin N),
      (Finset.univ.filter (fun k : Fin N => (k ∈ S) ≠ (p k ∈ T))).card =
        (symmDiff (S.image p) T).card := by
    intro p
    have hbi : (Finset.univ.filter (fun k : Fin N => (k ∈ S) ≠ (p k ∈ T))).image p =
        symmDiff (S.image p) T := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_symmDiff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        by_cases h1 : k ∈ S
        · left
          refine ⟨⟨k, h1, rfl⟩, ?_⟩
          intro h2; exact hk (propext (iff_of_true h1 h2))
        · right
          have h2 : p k ∈ T := by
            by_contra h2; exact hk (propext (iff_of_false h1 h2))
          refine ⟨h2, ?_⟩
          rintro ⟨z, hz, hpz⟩
          exact h1 (p.injective hpz ▸ hz)
      · rintro (⟨⟨k, hk, rfl⟩, h2⟩ | ⟨h2, h1⟩)
        · exact ⟨k, fun h => h2 (by rw [← h]; exact hk), rfl⟩
        · refine ⟨p.symm y, ?_, p.apply_symm_apply y⟩
          intro h
          have : p.symm y ∈ S := by rw [h, p.apply_symm_apply]; exact h2
          exact h1 ⟨p.symm y, this, p.apply_symm_apply y⟩
    rw [← hbi, Finset.card_image_of_injective _ p.injective]
  let goodU : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun U : Finset (Fin N) => U.card = S.card ∧ (symmDiff U T).card ≤ r)
  have hpart : (Finset.univ.filter (fun p : Equiv.Perm (Fin N) =>
      (Finset.univ.filter (fun k : Fin N => (k ∈ S) ≠ (p k ∈ T))).card ≤ r)).card =
      ∑ U ∈ goodU, (Finset.univ.filter (fun p : Equiv.Perm (Fin N) => S.image p = U)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, goodU, hdiff]
      constructor
      · intro hp
        exact ⟨S.image p, ⟨Finset.card_image_of_injective S p.injective, hp⟩, rfl⟩
      · rintro ⟨U, ⟨_, hU⟩, rfl⟩
        exact hU
    · intro U1 _ U2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hne (hp1.symm.trans hp2)
  have hsum : ∑ U ∈ goodU, (Finset.univ.filter (fun p : Equiv.Perm (Fin N) => S.image p = U)).card =
      goodU.card * (S.card.factorial * (N - S.card).factorial) := by
    calc ∑ U ∈ goodU, (Finset.univ.filter (fun p : Equiv.Perm (Fin N) => S.image p = U)).card
        = ∑ _U ∈ goodU, (S.card.factorial * (N - S.card).factorial) := by
          apply Finset.sum_congr rfl
          intro U hU
          simp only [goodU, Finset.mem_filter, Finset.mem_univ, true_and] at hU
          exact card_perm_image_eq N S U hU.1.symm
      _ = goodU.card * (S.card.factorial * (N - S.card).factorial) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hgoodU : goodU.card ≤ (r + 1) * Nat.choose N r := by
    have hinj : Function.Injective (fun U : Finset (Fin N) => symmDiff U T) := by
      intro U1 U2 h
      have := congrArg (fun X => symmDiff X T) h
      simpa [symmDiff_symmDiff_cancel_right] using this
    have hsub : goodU.image (fun U => symmDiff U T) ⊆
        Finset.univ.filter (fun D : Finset (Fin N) => D.card ≤ r) := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨U, hU, rfl⟩
      simp only [goodU, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
      exact hU.2
    calc goodU.card = (goodU.image (fun U => symmDiff U T)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter (fun D : Finset (Fin N) => D.card ≤ r)).card :=
          Finset.card_le_card hsub
      _ = ∑ k ∈ Finset.range (r + 1), Nat.choose N k := by
          rw [card_filter_le_of_finset_sum, Fintype.card_fin]
      _ ≤ (r + 1) * Nat.choose N r := sum_choose_le N r hr
  have hS_le : S.card ≤ N := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hfac : Nat.choose N S.card * (S.card.factorial * (N - S.card).factorial) = N.factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hS_le
  rw [hpart, hsum]
  calc goodU.card * (S.card.factorial * (N - S.card).factorial) * Nat.choose N S.card
      = goodU.card * (Nat.choose N S.card * (S.card.factorial * (N - S.card).factorial)) := by ring
    _ = goodU.card * N.factorial := by rw [hfac]
    _ ≤ ((r + 1) * Nat.choose N r) * N.factorial := Nat.mul_le_mul_right _ hgoodU
    _ = N.factorial * ((r + 1) * Nat.choose N r) := by ring

lemma zero_bdry_impossible (N : ℕ) [NeZero N] (hN : 0 < N) (p0 p1 : Equiv.Perm (Fin N))
    (y : Bool × (Bool × Fin N) → Bool)
    (hm1 : 0 < railMass N y) (hm2 : 2 * railMass N y ≤ 4 * N) :
    0 < railRed N y + railBlue N y + railCross0 N y p0 + railCross1 N y p1 := by
  by_contra h0
  have hred0 : railRed N y = 0 := by omega
  have hblue0 : railBlue N y = 0 := by omega
  have hc0 : railCross0 N y p0 = 0 := by omega
  have hred : ∀ i, y (false, i) = y (true, i) := by
    intro i
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j : Bool × Fin N => y (false, j) ≠ y (true, j)) := by
      simp [hne]
    have := Finset.card_pos.mpr ⟨i, hmem⟩
    exact Nat.ne_of_gt this hred0
  have hblue : ∀ i, y (false, i) = y (true, (i.1, i.2 + 1)) := by
    intro i
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j : Bool × Fin N =>
        y (false, j) ≠ y (true, (j.1, j.2 + 1))) := by
      simp [hne]
    have := Finset.card_pos.mpr ⟨i, hmem⟩
    exact Nat.ne_of_gt this hblue0
  have hcross : ∀ k, y (false, (false, k)) = y (true, (true, p0 k)) := by
    intro k
    by_contra hne
    have hmem : k ∈ Finset.univ.filter (fun j : Fin N =>
        y (false, (false, j)) ≠ y (true, (true, p0 j))) := by
      simp [hne]
    have := Finset.card_pos.mpr ⟨k, hmem⟩
    exact Nat.ne_of_gt this hc0
  have hrail_const : ∀ (r : Bool) (k : ℕ) (hk : k < N),
      y (true, (r, ⟨k, hk⟩)) = y (true, (r, ⟨0, hN⟩)) := by
    intro r k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hk
      have hm : m < N := by omega
      have hsucc : (⟨m, hm⟩ : Fin N) + 1 = ⟨m + 1, hk⟩ := by
        apply Fin.ext
        by_cases hN1 : N = 1
        · omega
        · change (m + 1 % N) % N = m + 1
          rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt hk]
      calc y (true, (r, ⟨m + 1, hk⟩))
          = y (true, (r, (⟨m, hm⟩ : Fin N) + 1)) := by rw [hsucc]
        _ = y (false, (r, ⟨m, hm⟩)) := (hblue (r, ⟨m, hm⟩)).symm
        _ = y (true, (r, ⟨m, hm⟩)) := hred (r, ⟨m, hm⟩)
        _ = y (true, (r, ⟨0, hN⟩)) := ih hm
  have hboth : y (true, (true, ⟨0, hN⟩)) = y (true, (false, ⟨0, hN⟩)) := by
    calc y (true, (true, ⟨0, hN⟩))
        = y (true, (true, p0 ⟨0, hN⟩)) := (hrail_const true (p0 ⟨0, hN⟩).val (p0 ⟨0, hN⟩).isLt).symm
      _ = y (false, (false, ⟨0, hN⟩)) := (hcross ⟨0, hN⟩).symm
      _ = y (true, (false, ⟨0, hN⟩)) := hred (false, ⟨0, hN⟩)
  set c := y (true, (false, ⟨0, hN⟩))
  have hall : ∀ u : Bool × (Bool × Fin N), y u = c := by
    intro ⟨side, r, k⟩
    have ht : y (true, (r, k)) = c := by
      have h1 := hrail_const r k.val k.isLt
      cases r
      · exact h1
      · exact h1.trans hboth
    cases side
    · exact (hred (r, k)).trans ht
    · exact ht
  cases hc : c
  · have : railMass N y = 0 := by
      unfold railMass
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _; simp [hall u, hc]
    omega
  · have : railMass N y = 4 * N := by
      unfold railMass
      have hfilt : Finset.univ.filter (fun u : Bool × (Bool × Fin N) => y u = true) = Finset.univ := by
        ext u; simp [hall u, hc]
      rw [hfilt, Finset.card_univ]
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    omega

lemma card_filter_diff_le (N : ℕ) (f g : Fin N → Bool) :
    (Finset.univ.filter (fun k : Fin N => f k = true)).card ≤
      (Finset.univ.filter (fun k : Fin N => g k = true)).card +
      (Finset.univ.filter (fun k : Fin N => f k ≠ g k)).card := by
  have hsub : Finset.univ.filter (fun k : Fin N => f k = true) ⊆
      (Finset.univ.filter (fun k : Fin N => g k = true)) ∪
      (Finset.univ.filter (fun k : Fin N => f k ≠ g k)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
    by_cases hg : g k = true
    · exact Or.inl hg
    · exact Or.inr (by rw [hk]; exact fun h => hg h.symm)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

lemma railMass_split (N : ℕ) (y : Bool × (Bool × Fin N) → Bool) :
    railMass N y =
      (Finset.univ.filter (fun k : Fin N => y (false, (false, k)) = true)).card +
      (Finset.univ.filter (fun k : Fin N => y (true, (false, k)) = true)).card +
      (Finset.univ.filter (fun k : Fin N => y (false, (true, k)) = true)).card +
      (Finset.univ.filter (fun k : Fin N => y (true, (true, k)) = true)).card := by
  unfold railMass
  let e : Bool × (Bool × Fin N) ≃ (Bool × Bool) × Fin N :=
    ⟨fun x => ((x.1, x.2.1), x.2.2), fun x => (x.1.1, (x.1.2, x.2)),
     fun _ => rfl, fun _ => rfl⟩
  have h1 : (Finset.univ.filter (fun u : Bool × (Bool × Fin N) => y u = true)).card =
      ∑ p : Bool × Bool, (Finset.univ.filter (fun k : Fin N => y (p.1, (p.2, k)) = true)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun u _ => ⟨(u.1, u.2.1), u.2.2⟩) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hu ⊢
      exact hu
    · intro u1 _ u2 _ h
      rcases u1 with ⟨a1, b1, k1⟩
      rcases u2 with ⟨a2, b2, k2⟩
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      rfl
    · intro ⟨⟨a, b⟩, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
      exact ⟨(a, (b, k)), by simp [h], rfl⟩
  rw [h1]
  have hsum : ∑ p : Bool × Bool,
      (Finset.univ.filter (fun k : Fin N => y (p.1, (p.2, k)) = true)).card =
      (Finset.univ.filter (fun k : Fin N => y (false, (false, k)) = true)).card +
      (Finset.univ.filter (fun k : Fin N => y (true, (false, k)) = true)).card +
      (Finset.univ.filter (fun k : Fin N => y (false, (true, k)) = true)).card +
      (Finset.univ.filter (fun k : Fin N => y (true, (true, k)) = true)).card := by
    simp [Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  exact hsum

lemma rail_balance (N : ℕ) (p0 p1 : Equiv.Perm (Fin N))
    (y : Bool × (Bool × Fin N) → Bool) (r : ℕ)
    (hR : railRed N y ≤ r) (hC0 : railCross0 N y p0 ≤ r) (hC1 : railCross1 N y p1 ≤ r)
    (hm1 : 128 * r < railMass N y) (hm2 : 2 * railMass N y ≤ 4 * N) :
    let a0 := (Finset.univ.filter (fun k : Fin N => y (false, (false, k)) = true)).card
    let a1 := (Finset.univ.filter (fun k : Fin N => y (false, (true, k)) = true)).card
    16 * r ≤ a0 ∧ a0 + 16 * r ≤ N ∧ 16 * r ≤ a1 ∧ a1 + 16 * r ≤ N := by
  set a0 := (Finset.univ.filter (fun k : Fin N => y (false, (false, k)) = true)).card
  set b0 := (Finset.univ.filter (fun k : Fin N => y (true, (false, k)) = true)).card
  set a1 := (Finset.univ.filter (fun k : Fin N => y (false, (true, k)) = true)).card
  set b1 := (Finset.univ.filter (fun k : Fin N => y (true, (true, k)) = true)).card
  have hmass : railMass N y = a0 + b0 + a1 + b1 := railMass_split N y
  have hred0 : (Finset.univ.filter (fun k : Fin N =>
      y (false, (false, k)) ≠ y (true, (false, k)))).card ≤ railRed N y := by
    unfold railRed
    have hsub : (Finset.univ.filter (fun k : Fin N =>
        y (false, (false, k)) ≠ y (true, (false, k)))).image (fun k => (false, k)) ⊆
        Finset.univ.filter (fun i : Bool × Fin N => y (false, i) ≠ y (true, i)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    rw [← Finset.card_image_of_injective _ (f := fun k : Fin N => (false, k)) (fun _ _ h => by simpa using h)]
    exact Finset.card_le_card hsub
  have hred1 : (Finset.univ.filter (fun k : Fin N =>
      y (false, (true, k)) ≠ y (true, (true, k)))).card ≤ railRed N y := by
    unfold railRed
    have hsub : (Finset.univ.filter (fun k : Fin N =>
        y (false, (true, k)) ≠ y (true, (true, k)))).image (fun k => (true, k)) ⊆
        Finset.univ.filter (fun i : Bool × Fin N => y (false, i) ≠ y (true, i)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    rw [← Finset.card_image_of_injective _ (f := fun k : Fin N => (true, k)) (fun _ _ h => by simpa using h)]
    exact Finset.card_le_card hsub
  have hb1_eq : (Finset.univ.filter (fun k : Fin N => y (true, (true, p0 k)) = true)).card = b1 := by
    refine Finset.card_bij (fun k _ => p0 k) ?_ ?_ ?_
    · intro k hk; simpa using hk
    · intro k1 _ k2 _ h; exact p0.injective h
    · intro k hk; exact ⟨p0.symm k, by simpa using hk, p0.apply_symm_apply k⟩
  have hb0_eq : (Finset.univ.filter (fun k : Fin N => y (true, (false, p1 k)) = true)).card = b0 := by
    refine Finset.card_bij (fun k _ => p1 k) ?_ ?_ ?_
    · intro k hk; simpa using hk
    · intro k1 _ k2 _ h; exact p1.injective h
    · intro k hk; exact ⟨p1.symm k, by simpa using hk, p1.apply_symm_apply k⟩
  have ha0_b0 : a0 ≤ b0 + r := by
    have := card_filter_diff_le N (fun k => y (false, (false, k))) (fun k => y (true, (false, k)))
    omega
  have hb0_a0 : b0 ≤ a0 + r := by
    have := card_filter_diff_le N (fun k => y (true, (false, k))) (fun k => y (false, (false, k)))
    have hsym : (Finset.univ.filter (fun k : Fin N =>
        y (true, (false, k)) ≠ y (false, (false, k)))).card =
        (Finset.univ.filter (fun k : Fin N =>
        y (false, (false, k)) ≠ y (true, (false, k)))).card := by
      congr 1; ext k; simp [ne_comm]
    omega
  have ha1_b1 : a1 ≤ b1 + r := by
    have := card_filter_diff_le N (fun k => y (false, (true, k))) (fun k => y (true, (true, k)))
    omega
  have hb1_a1 : b1 ≤ a1 + r := by
    have := card_filter_diff_le N (fun k => y (true, (true, k))) (fun k => y (false, (true, k)))
    have hsym : (Finset.univ.filter (fun k : Fin N =>
        y (true, (true, k)) ≠ y (false, (true, k)))).card =
        (Finset.univ.filter (fun k : Fin N =>
        y (false, (true, k)) ≠ y (true, (true, k)))).card := by
      congr 1; ext k; simp [ne_comm]
    omega
  have ha0_b1 : a0 ≤ b1 + r := by
    have := card_filter_diff_le N (fun k => y (false, (false, k))) (fun k => y (true, (true, p0 k)))
    rw [hb1_eq] at this
    exact le_trans this (Nat.add_le_add_left hC0 b1)
  have hb1_a0 : b1 ≤ a0 + r := by
    have := card_filter_diff_le N (fun k => y (true, (true, p0 k))) (fun k => y (false, (false, k)))
    rw [hb1_eq] at this
    have hsym : (Finset.univ.filter (fun k : Fin N =>
        y (true, (true, p0 k)) ≠ y (false, (false, k)))).card = railCross0 N y p0 := by
      unfold railCross0; congr 1; ext k; simp [ne_comm]
    rw [hsym] at this
    exact le_trans this (Nat.add_le_add_left hC0 a0)
  have ha1_b0 : a1 ≤ b0 + r := by
    have := card_filter_diff_le N (fun k => y (false, (true, k))) (fun k => y (true, (false, p1 k)))
    rw [hb0_eq] at this
    exact le_trans this (Nat.add_le_add_left hC1 b0)
  have hb0_a1 : b0 ≤ a1 + r := by
    have := card_filter_diff_le N (fun k => y (true, (false, p1 k))) (fun k => y (false, (true, k)))
    rw [hb0_eq] at this
    have hsym : (Finset.univ.filter (fun k : Fin N =>
        y (true, (false, p1 k)) ≠ y (false, (true, k)))).card = railCross1 N y p1 := by
      unfold railCross1; congr 1; ext k; simp [ne_comm]
    rw [hsym] at this
    exact le_trans this (Nat.add_le_add_left hC1 a1)
  omega

lemma exists_expander_perms (N : ℕ) [NeZero N] (hN : 0 < N) :
    ∃ p0 p1 : Equiv.Perm (Fin N),
      ∀ y : Bool × (Bool × Fin N) → Bool,
        2 * railMass N y ≤ 4 * N →
        railMass N y ≤ 128 * (railRed N y + railBlue N y +
          railCross0 N y p0 + railCross1 N y p1) := by
  classical
  let P := Equiv.Perm (Fin N) × Equiv.Perm (Fin N)
  let isBad : P → (Bool × (Bool × Fin N) → Bool) → Prop := fun p y =>
    2 * railMass N y ≤ 4 * N ∧
    128 * (railRed N y + railBlue N y + railCross0 N y p.1 + railCross1 N y p.2) < railMass N y
  let badCount : P → ℕ := fun p =>
    (Finset.univ.filter (fun y => isBad p y)).card
  suffices hsum_lt : ∑ p : P, badCount p < Fintype.card P by
    have hne : (Finset.univ : Finset P).Nonempty := ⟨(1, 1), Finset.mem_univ _⟩
    have hex : ∃ p ∈ (Finset.univ : Finset P), badCount p < 1 := by
      by_contra hall
      push_neg at hall
      have hge : Fintype.card P ≤ ∑ p : P, badCount p := by
        calc Fintype.card P = ∑ _p : P, 1 := by simp
          _ ≤ ∑ p : P, badCount p := Finset.sum_le_sum (fun p _ => hall p (Finset.mem_univ p))
      omega
    rcases hex with ⟨⟨p0, p1⟩, _, hlt⟩
    refine ⟨p0, p1, ?_⟩
    intro y hm
    by_contra hbad
    have hmem : y ∈ Finset.univ.filter (fun z => isBad (p0, p1) z) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBad]
      exact ⟨hm, by omega⟩
    have hpos_card := Finset.card_pos.mpr ⟨y, hmem⟩
    change (Finset.univ.filter (fun z => isBad (p0, p1) z)).card < 1 at hlt
    omega
  let Rmax := N / 64
  let badR : ℕ → P → Finset (Bool × (Bool × Fin N) → Bool) := fun r p =>
    Finset.univ.filter (fun y =>
      railRed N y + railBlue N y ≤ r ∧
      railCross0 N y p.1 ≤ r ∧
      railCross1 N y p.2 ≤ r ∧
      128 * r < railMass N y ∧
      2 * railMass N y ≤ 4 * N)
  have hcover : ∀ p : P, badCount p ≤ ∑ r ∈ Finset.Icc 1 Rmax, (badR r p).card := by
    intro p
    have hsub : Finset.univ.filter (fun y => isBad p y) ⊆
        (Finset.Icc 1 Rmax).biUnion (fun r => badR r p) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBad] at hy
      set r := railRed N y + railBlue N y + railCross0 N y p.1 + railCross1 N y p.2
      have hmpos : 0 < railMass N y := by omega
      have hrpos : 0 < r := zero_bdry_impossible N hN p.1 p.2 y hmpos hy.1
      have hrle : r ≤ Rmax := by
        have : 128 * r < 2 * N := by omega
        omega
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hrpos, hrle⟩, ?_⟩
      simp only [badR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega, by omega, hy.2, hy.1⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcardP : Fintype.card P = N.factorial ^ 2 := by
    simp [P, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, sq]
  have hper_r : ∀ r ∈ Finset.Icc 1 Rmax,
      2 ^ r * (∑ p : P, (badR r p).card) * 2 < Fintype.card P := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrN : 64 * r ≤ N := by
      have := (Finset.mem_Icc.mp hr).2
      omega
    let Y_r := Finset.univ.filter (fun y : Bool × (Bool × Fin N) → Bool =>
      railRed N y + railBlue N y ≤ r ∧ 128 * r < railMass N y ∧ 2 * railMass N y ≤ 4 * N)
    have hswap : ∑ p : P, (badR r p).card =
        ∑ y ∈ Y_r, (Finset.univ.filter (fun p : P =>
          railCross0 N y p.1 ≤ r ∧ railCross1 N y p.2 ≤ r)).card := by
      have h1 : ∀ p : P, (badR r p).card =
          ∑ y ∈ Y_r, if railCross0 N y p.1 ≤ r ∧ railCross1 N y p.2 ≤ r then 1 else 0 := by
        intro p
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext y
        simp only [badR, Y_r, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_boole, Nat.cast_id]
    have hY_card : Y_r.card ≤ 4 * (r + 1) * Nat.choose (4 * N) r := by
      have hsub : Y_r ⊆ Finset.univ.filter (fun y => railRed N y + railBlue N y ≤ r) := by
        intro y hy
        simp only [Y_r, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hy.1
      exact le_trans (Finset.card_le_card hsub) (card_rail_bdry_le N r hN (by omega))
    have hper_y : ∀ y ∈ Y_r,
        (Finset.univ.filter (fun p : P =>
          railCross0 N y p.1 ≤ r ∧ railCross1 N y p.2 ≤ r)).card *
          (Nat.choose N (16 * r)) ^ 2 ≤
        N.factorial ^ 2 * ((r + 1) * Nat.choose N r) ^ 2 := by
      intro y hy
      simp only [Y_r, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_cases hexp : ∃ p : P, railCross0 N y p.1 ≤ r ∧ railCross1 N y p.2 ≤ r
      · rcases hexp with ⟨⟨q0, q1⟩, hq0, hq1⟩
        have hbal := rail_balance N q0 q1 y r (by omega) hq0 hq1 hy.2.1 hy.2.2
        let S0 := Finset.univ.filter (fun k : Fin N => y (false, (false, k)) = true)
        let T0 := Finset.univ.filter (fun k : Fin N => y (true, (true, k)) = true)
        let S1 := Finset.univ.filter (fun k : Fin N => y (false, (true, k)) = true)
        let T1 := Finset.univ.filter (fun k : Fin N => y (true, (false, k)) = true)
        have hprod : (Finset.univ.filter (fun p : P =>
            railCross0 N y p.1 ≤ r ∧ railCross1 N y p.2 ≤ r)).card =
            (Finset.univ.filter (fun p0 : Equiv.Perm (Fin N) => railCross0 N y p0 ≤ r)).card *
            (Finset.univ.filter (fun p1 : Equiv.Perm (Fin N) => railCross1 N y p1 ≤ r)).card := by
          rw [← Finset.card_product]
          congr 1
          ext ⟨p0, p1⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finset.mem_product]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hc0_eq : ∀ p0 : Equiv.Perm (Fin N),
            railCross0 N y p0 =
              (Finset.univ.filter (fun k : Fin N => (k ∈ S0) ≠ (p0 k ∈ T0))).card := by
          intro p0; unfold railCross0; congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0, T0]
          cases y (false, (false, k)) <;> cases y (true, (true, p0 k)) <;> simp
        have hc1_eq : ∀ p1 : Equiv.Perm (Fin N),
            railCross1 N y p1 =
              (Finset.univ.filter (fun k : Fin N => (k ∈ S1) ≠ (p1 k ∈ T1))).card := by
          intro p1; unfold railCross1; congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, T1]
          cases y (false, (true, k)) <;> cases y (true, (false, p1 k)) <;> simp
        have hb0 := card_perm_cross_le N r S0 T0 (by omega)
        have hb1 := card_perm_cross_le N r S1 T1 (by omega)
        simp_rw [← hc0_eq] at hb0
        simp_rw [← hc1_eq] at hb1
        have hch0 : Nat.choose N (16 * r) ≤ Nat.choose N S0.card :=
          choose_le_choose_of_mid N (16 * r) S0.card hbal.1 hbal.2.1
        have hch1 : Nat.choose N (16 * r) ≤ Nat.choose N S1.card :=
          choose_le_choose_of_mid N (16 * r) S1.card hbal.2.2.1 hbal.2.2.2
        rw [hprod]
        calc (Finset.univ.filter (fun p0 => railCross0 N y p0 ≤ r)).card *
              (Finset.univ.filter (fun p1 => railCross1 N y p1 ≤ r)).card *
              (Nat.choose N (16 * r)) ^ 2
            = ((Finset.univ.filter (fun p0 => railCross0 N y p0 ≤ r)).card *
                Nat.choose N (16 * r)) *
              ((Finset.univ.filter (fun p1 => railCross1 N y p1 ≤ r)).card *
                Nat.choose N (16 * r)) := by ring
          _ ≤ ((Finset.univ.filter (fun p0 => railCross0 N y p0 ≤ r)).card *
                Nat.choose N S0.card) *
              ((Finset.univ.filter (fun p1 => railCross1 N y p1 ≤ r)).card *
                Nat.choose N S1.card) := by gcongr
          _ ≤ (N.factorial * ((r + 1) * Nat.choose N r)) *
              (N.factorial * ((r + 1) * Nat.choose N r)) := Nat.mul_le_mul hb0 hb1
          _ = N.factorial ^ 2 * ((r + 1) * Nat.choose N r) ^ 2 := by ring
      · have hempty : Finset.univ.filter (fun p : P =>
            railCross0 N y p.1 ≤ r ∧ railCross1 N y p.2 ≤ r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p _ h
          exact hexp ⟨p, h⟩
        rw [hempty, Finset.card_empty, zero_mul]
        exact Nat.zero_le _
    have hch_pos : 0 < (Nat.choose N (16 * r)) ^ 2 := by
      have : 0 < Nat.choose N (16 * r) := Nat.choose_pos (by omega)
      positivity
    apply Nat.lt_of_mul_lt_mul_right (a := (Nat.choose N (16 * r)) ^ 2)
    have hsum_y : (∑ p : P, (badR r p).card) * (Nat.choose N (16 * r)) ^ 2 ≤
        Y_r.card * (N.factorial ^ 2 * ((r + 1) * Nat.choose N r) ^ 2) := by
      rw [hswap, Finset.sum_mul]
      calc ∑ y ∈ Y_r, (Finset.univ.filter (fun p : P =>
              railCross0 N y p.1 ≤ r ∧ railCross1 N y p.2 ≤ r)).card *
              (Nat.choose N (16 * r)) ^ 2
          ≤ ∑ _y ∈ Y_r, (N.factorial ^ 2 * ((r + 1) * Nat.choose N r) ^ 2) :=
            Finset.sum_le_sum hper_y
        _ = Y_r.card * (N.factorial ^ 2 * ((r + 1) * Nat.choose N r) ^ 2) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hkey := key_binom_ineq N r hr1 hrN
    have hfac_pos : 0 < N.factorial ^ 2 := by
      have := Nat.factorial_pos N; positivity
    rw [hcardP]
    calc 2 ^ r * (∑ p : P, (badR r p).card) * 2 * (Nat.choose N (16 * r)) ^ 2
        = 2 ^ r * 2 * ((∑ p : P, (badR r p).card) * (Nat.choose N (16 * r)) ^ 2) := by ring
      _ ≤ 2 ^ r * 2 * (Y_r.card * (N.factorial ^ 2 * ((r + 1) * Nat.choose N r) ^ 2)) :=
          Nat.mul_le_mul_left _ hsum_y
      _ ≤ 2 ^ r * 2 * (4 * (r + 1) * Nat.choose (4 * N) r *
            (N.factorial ^ 2 * ((r + 1) * Nat.choose N r) ^ 2)) := by gcongr
      _ = N.factorial ^ 2 *
          (2 ^ r * 4 * (r + 1) ^ 3 * Nat.choose (4 * N) r * (Nat.choose N r) ^ 2 * 2) := by ring
      _ < N.factorial ^ 2 * (Nat.choose N (16 * r)) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hkey hfac_pos
  have hsum_all : ∑ p : P, badCount p ≤
      ∑ r ∈ Finset.Icc 1 Rmax, ∑ p : P, (badR r p).card := by
    calc ∑ p : P, badCount p
        ≤ ∑ p : P, ∑ r ∈ Finset.Icc 1 Rmax, (badR r p).card :=
          Finset.sum_le_sum (fun p _ => hcover p)
      _ = ∑ r ∈ Finset.Icc 1 Rmax, ∑ p : P, (badR r p).card := Finset.sum_comm
  have hpow_pos : 0 < 2 ^ Rmax := Nat.two_pow_pos Rmax
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ Rmax)
  have hscale : 2 ^ Rmax * (∑ r ∈ Finset.Icc 1 Rmax, ∑ p : P, (badR r p).card) <
      2 ^ Rmax * Fintype.card P := by
    by_cases hR0 : Rmax = 0
    · simp only [hR0, Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, mul_zero,
        pow_zero, one_mul, hcardP]
      have := Nat.factorial_pos N; positivity
    · rw [Finset.mul_sum]
      have hterm : ∀ r ∈ Finset.Icc 1 Rmax,
          2 ^ Rmax * (∑ p : P, (badR r p).card) ≤ 2 ^ (Rmax - r) * Fintype.card P := by
        intro r hr
        have hrle : r ≤ Rmax := (Finset.mem_Icc.mp hr).2
        have hlt := hper_r r hr
        have hsplit : 2 ^ Rmax = 2 ^ (Rmax - r) * 2 ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hrle]
        rw [hsplit]
        calc 2 ^ (Rmax - r) * 2 ^ r * ∑ p : P, (badR r p).card
            ≤ 2 ^ (Rmax - r) * (2 ^ r * (∑ p : P, (badR r p).card) * 2) := by
              have : 2 ^ r * ∑ p : P, (badR r p).card ≤
                  2 ^ r * (∑ p : P, (badR r p).card) * 2 := by omega
              calc 2 ^ (Rmax - r) * 2 ^ r * ∑ p : P, (badR r p).card
                  = 2 ^ (Rmax - r) * (2 ^ r * ∑ p : P, (badR r p).card) := by ring
                _ ≤ 2 ^ (Rmax - r) * (2 ^ r * (∑ p : P, (badR r p).card) * 2) :=
                    Nat.mul_le_mul_left _ this
          _ ≤ 2 ^ (Rmax - r) * Fintype.card P := Nat.mul_le_mul_left _ (le_of_lt hlt)
      have hgeo : ∑ r ∈ Finset.Icc 1 Rmax, 2 ^ (Rmax - r) < 2 ^ Rmax := by
        clear hper_r hsum_all hpow_pos hR0 hterm
        induction Rmax with
        | zero => simp
        | succ k ih =>
          have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          simp only [Nat.sub_self, pow_zero]
          have h2 : ∑ x ∈ Finset.Icc 1 k, 2 ^ (k + 1 - x) =
              2 * ∑ x ∈ Finset.Icc 1 k, 2 ^ (k - x) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            have hxk : x ≤ k := (Finset.mem_Icc.mp hx).2
            have he : k + 1 - x = (k - x) + 1 := by omega
            rw [he, pow_succ']
          rw [h2, pow_succ']
          omega
      have hPpos : 0 < Fintype.card P := by rw [hcardP]; have := Nat.factorial_pos N; positivity
      calc ∑ r ∈ Finset.Icc 1 Rmax, 2 ^ Rmax * ∑ p : P, (badR r p).card
          ≤ ∑ r ∈ Finset.Icc 1 Rmax, 2 ^ (Rmax - r) * Fintype.card P :=
            Finset.sum_le_sum hterm
        _ = (∑ r ∈ Finset.Icc 1 Rmax, 2 ^ (Rmax - r)) * Fintype.card P := by
            rw [Finset.sum_mul]
        _ < 2 ^ Rmax * Fintype.card P := Nat.mul_lt_mul_of_pos_right hgeo hPpos
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hsum_all) hscale

end PEqualNP.Outside.L_pcx_409_aux

/-!
# Helpers: basic facts about resolution derivations

Used by the lemma files of the proof complexity program. Nothing here is a recorded statement.
-/

namespace PEqualNP.ProofComplexity.Helpers

open PEqualNP.ProofComplexity

/-- An assignment satisfying both premises satisfies the resolvent. -/
theorem resolvent_sound {V : Type} [DecidableEq V] (a : V → Bool) {C D R : Clause V}
    (h : IsResolvent C D R) (hC : ClauseSat a C) (hD : ClauseSat a D) : ClauseSat a R := by
  obtain ⟨v, -, -, rfl⟩ := h
  obtain ⟨l, hl, hal⟩ := hC
  obtain ⟨l', hl', hal'⟩ := hD
  by_cases h : l = (v, true)
  · subst h
    refine ⟨l', Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hl'⟩), hal'⟩
    rintro rfl
    simp_all
  · exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hl⟩), hal⟩

/-- An assignment satisfying the axioms satisfies every clause of a derivation. -/
theorem derivation_sound {V : Type} [DecidableEq V] (a : V → Bool) {F : Set (Clause V)}
    {π : List (Clause V)} (h : IsDerivation F π) (ha : Satisfies a F) :
    ∀ C ∈ π, ClauseSat a C := by
  induction h with
  | nil => intro C hC; simp at hC
  | ax _ hCF ih =>
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact ha _ hCF
    · exact ih E hE
  | res _ hC hD hR ih =>
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact resolvent_sound a hR (ih _ hC) (ih _ hD)
    · exact ih E hE

end PEqualNP.ProofComplexity.Helpers

/-!
# Helpers: completeness of resolution with the exponential length bound

The induction is on the set `S` of variables still free. Given an assignment `a` such that
every assignment agreeing with `a` outside `S` falsifies a clause of `F`, there is a
derivation of at most `2 ^ (|S| + 1) - 1` lines holding a clause falsified by `a` that
mentions no variable of `S`.
-/

namespace PEqualNP.ProofComplexity.Helpers

open PEqualNP.ProofComplexity

/-- Derivations can be concatenated. -/
theorem derivation_append {V : Type} [DecidableEq V] {F : Set (Clause V)}
    {π₁ π₂ : List (Clause V)} (h₁ : IsDerivation F π₁) (h₂ : IsDerivation F π₂) :
    IsDerivation F (π₁ ++ π₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | ax _ hC ih => exact IsDerivation.ax ih hC
  | res _ hC hD hR ih =>
    exact IsDerivation.res ih (List.mem_append_left _ hC) (List.mem_append_left _ hD) hR

theorem completeness_aux {V : Type} [DecidableEq V] (F : Set (Clause V)) (S : Finset V) :
    ∀ a : V → Bool,
      (∀ b : V → Bool, (∀ v, v ∉ S → b v = a v) → ∃ C ∈ F, ¬ ClauseSat b C) →
      ∃ π : List (Clause V), IsDerivation F π ∧ π.length + 1 ≤ 2 ^ (S.card + 1) ∧
        ∃ C ∈ π, (∀ l ∈ C, a l.1 ≠ l.2) ∧ ∀ l ∈ C, l.1 ∉ S := by
  induction S using Finset.induction_on with
  | empty =>
    intro a h
    obtain ⟨C, hCF, hC⟩ := h a (fun _ _ => rfl)
    refine ⟨[C], IsDerivation.ax IsDerivation.nil hCF, by simp, C, by simp, ?_, by simp⟩
    intro l hl hal
    exact hC ⟨l, hl, hal⟩
  | insert x S hx ih =>
    intro a h
    have hsub : ∀ t : Bool, ∀ b : V → Bool, (∀ v, v ∉ S → b v = Function.update a x t v) →
        ∃ C ∈ F, ¬ ClauseSat b C := by
      intro t b hb
      apply h b
      intro v hv
      have hvx : v ≠ x := fun e => hv (e ▸ Finset.mem_insert_self x S)
      have hvS : v ∉ S := fun e => hv (Finset.mem_insert_of_mem e)
      rw [hb v hvS, Function.update_of_ne hvx]
    obtain ⟨π₀, hπ₀, hlen₀, C₀, hC₀π, hC₀a, hC₀S⟩ := ih (Function.update a x false) (hsub false)
    obtain ⟨π₁, hπ₁, hlen₁, C₁, hC₁π, hC₁a, hC₁S⟩ := ih (Function.update a x true) (hsub true)
    have hpow : 2 ^ ((insert x S).card + 1) = 2 * 2 ^ (S.card + 1) := by
      rw [Finset.card_insert_of_notMem hx, pow_succ, mul_comm]
    -- a literal on a variable other than `x`, falsified by an update of `a`, is falsified by `a`
    have key : ∀ (t : Bool) (C : Clause V), (∀ l ∈ C, Function.update a x t l.1 ≠ l.2) →
        (∀ l ∈ C, l.1 ∉ S) → ∀ l ∈ C, l.1 ≠ x → a l.1 ≠ l.2 ∧ l.1 ∉ insert x S := by
      intro t C hCa hCS l hl hlx
      refine ⟨?_, ?_⟩
      · have := hCa l hl
        rwa [Function.update_of_ne hlx] at this
      · intro hmem
        rcases Finset.mem_insert.mp hmem with e | e
        · exact hlx e
        · exact hCS l hl e
    -- a literal on `x` in a clause falsified by the update to `t` is `(x, !t)`
    have onx : ∀ (t : Bool) (C : Clause V), (∀ l ∈ C, Function.update a x t l.1 ≠ l.2) →
        ∀ l ∈ C, l.1 = x → l = (x, !t) := by
      intro t C hCa l hl hlx
      have := hCa l hl
      rw [hlx, Function.update_self] at this
      obtain ⟨v, s⟩ := l
      simp only at hlx this
      subst hlx
      cases t <;> cases s <;> simp_all
    by_cases h₀ : (x, true) ∈ C₀
    · by_cases h₁ : (x, false) ∈ C₁
      · refine ⟨(C₀.erase (x, true) ∪ C₁.erase (x, false)) :: (π₀ ++ π₁), ?_, ?_, _,
          List.mem_cons_self, ?_, ?_⟩
        · exact IsDerivation.res (derivation_append hπ₀ hπ₁) (List.mem_append_left _ hC₀π)
            (List.mem_append_right _ hC₁π) ⟨x, h₀, h₁, rfl⟩
        · rw [hpow]; simp only [List.length_cons, List.length_append]; omega
        · intro l hl
          rcases Finset.mem_union.mp hl with hl | hl
          · obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
            have hlx : l.1 ≠ x := fun e => hne (by simpa using onx false C₀ hC₀a l hl e)
            exact (key false C₀ hC₀a hC₀S l hl hlx).1
          · obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
            have hlx : l.1 ≠ x := fun e => hne (by simpa using onx true C₁ hC₁a l hl e)
            exact (key true C₁ hC₁a hC₁S l hl hlx).1
        · intro l hl
          rcases Finset.mem_union.mp hl with hl | hl
          · obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
            have hlx : l.1 ≠ x := fun e => hne (by simpa using onx false C₀ hC₀a l hl e)
            exact (key false C₀ hC₀a hC₀S l hl hlx).2
          · obtain ⟨hne, hl⟩ := Finset.mem_erase.mp hl
            have hlx : l.1 ≠ x := fun e => hne (by simpa using onx true C₁ hC₁a l hl e)
            exact (key true C₁ hC₁a hC₁S l hl hlx).2
      · have hnox : ∀ l ∈ C₁, l.1 ≠ x := by
          intro l hl e
          have := onx true C₁ hC₁a l hl e
          simp at this
          exact h₁ (this ▸ hl)
        refine ⟨π₁, hπ₁, by rw [hpow]; omega, C₁, hC₁π, ?_, ?_⟩
        · exact fun l hl => (key true C₁ hC₁a hC₁S l hl (hnox l hl)).1
        · exact fun l hl => (key true C₁ hC₁a hC₁S l hl (hnox l hl)).2
    · have hnox : ∀ l ∈ C₀, l.1 ≠ x := by
        intro l hl e
        have := onx false C₀ hC₀a l hl e
        simp at this
        exact h₀ (this ▸ hl)
      refine ⟨π₀, hπ₀, by rw [hpow]; omega, C₀, hC₀π, ?_, ?_⟩
      · exact fun l hl => (key false C₀ hC₀a hC₀S l hl (hnox l hl)).1
      · exact fun l hl => (key false C₀ hC₀a hC₀S l hl (hnox l hl)).2

/-- Completeness with the length bound. -/
theorem completeness {V : Type} [DecidableEq V] [Fintype V] (F : Set (Clause V))
    (h : ¬ Satisfiable F) :
    ∃ π : List (Clause V), IsRefutation F π ∧ π.length ≤ 2 ^ (Fintype.card V + 1) - 1 := by
  have hF : ∀ b : V → Bool, ∃ C ∈ F, ¬ ClauseSat b C := by
    intro b
    by_contra hb
    exact h ⟨b, fun C hC => by_contra fun hn => hb ⟨C, hC, hn⟩⟩
  obtain ⟨π, hπ, hlen, C, hCπ, -, hCS⟩ :=
    completeness_aux F Finset.univ (fun _ => false) (fun b _ => hF b)
  have hC : C = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => hCS l hl (Finset.mem_univ _)
  refine ⟨π, ⟨hπ, hC ▸ hCπ⟩, ?_⟩
  rw [Finset.card_univ] at hlen
  omega

end PEqualNP.ProofComplexity.Helpers

/-!
# Short resolution refutations give narrow ones: the combinatorial part

The system of `Defs/ProofComplexity.lean` has no weakening rule, so the argument runs with two
notions of our own:

* `Der F W C`: the clause `C` has a derivation from `F` in which every clause has at most `W`
  literals (a real derivation, no weakening);
* `SDer F π`: the list `π` is a derivation with weakening allowed at every line. Restricting
  by a literal keeps this notion line by line (`SDer.restrict`), which the real notion does
  not.

`main` is the counting induction: a weakened refutation with few fat clauses gives a real
refutation of small width.
-/

namespace PEqualNP.ProofComplexity.Helpers.SizeWidth

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

/-- The opposite literal. -/
def neg (l : Literal V) : Literal V := (l.1, !l.2)

theorem neg_neg (l : Literal V) : neg (neg l) = l := by
  rcases l with ⟨v, b⟩; simp [neg]

theorem neg_ne (l : Literal V) : neg l ≠ l := by
  rcases l with ⟨v, b⟩; simp [neg]

/-- `Der F W C`: `C` is derivable from `F` by resolution through clauses of at most `W`
literals. -/
inductive Der (F : Set (Clause V)) (W : ℕ) : Clause V → Prop
  | ax {C : Clause V} : C ∈ F → C.card ≤ W → Der F W C
  | res {C D : Clause V} (l : Literal V) : Der F W C → Der F W D → l ∈ C → neg l ∈ D →
      (C.erase l ∪ D.erase (neg l)).card ≤ W → Der F W (C.erase l ∪ D.erase (neg l))

theorem Der.mono {F : Set (Clause V)} {W W' : ℕ} (hW : W ≤ W') {C : Clause V}
    (h : Der F W C) : Der F W' C := by
  induction h with
  | ax hC hc => exact Der.ax hC (hc.trans hW)
  | res l _ _ hl hnl hc ihC ihD => exact Der.res l ihC ihD hl hnl (hc.trans hW)

/-- A `Der` derivation unfolds to a list derivation of the same width. -/
theorem Der.toList {F : Set (Clause V)} {W : ℕ} {C : Clause V} (h : Der F W C) :
    ∃ π : List (Clause V), IsDerivation F π ∧ C ∈ π ∧ ∀ D ∈ π, D.card ≤ W := by
  induction h with
  | @ax C hC hc =>
    refine ⟨[C], IsDerivation.ax IsDerivation.nil hC, by simp, ?_⟩
    intro D hD
    simp only [List.mem_singleton] at hD
    subst hD; exact hc
  | @res C D l _ _ hl hnl hc ihC ihD =>
    obtain ⟨π₁, h₁, hC₁, hw₁⟩ := ihC
    obtain ⟨π₂, h₂, hD₂, hw₂⟩ := ihD
    have happ := Helpers.derivation_append h₁ h₂
    have hCm : C ∈ π₁ ++ π₂ := List.mem_append_left _ hC₁
    have hDm : D ∈ π₁ ++ π₂ := List.mem_append_right _ hD₂
    have hR : IsResolvent C D (C.erase l ∪ D.erase (neg l)) ∨
        IsResolvent D C (C.erase l ∪ D.erase (neg l)) := by
      rcases l with ⟨v, b⟩
      cases b with
      | true => exact Or.inl ⟨v, hl, hnl, rfl⟩
      | false => exact Or.inr ⟨v, hnl, hl, Finset.union_comm _ _⟩
    refine ⟨(C.erase l ∪ D.erase (neg l)) :: (π₁ ++ π₂), ?_, by simp, ?_⟩
    · rcases hR with hR | hR
      · exact IsDerivation.res happ hCm hDm hR
      · exact IsDerivation.res happ hDm hCm hR
    · intro E hE
      rcases List.mem_cons.1 hE with rfl | hE
      · exact hc
      · rcases List.mem_append.1 hE with hE | hE
        · exact hw₁ E hE
        · exact hw₂ E hE

/-- A derivation with weakening at every line, newest clause first. -/
inductive SDer (F : Set (Clause V)) : List (Clause V) → Prop
  | nil : SDer F []
  | ax {π : List (Clause V)} {C A : Clause V} : SDer F π → A ∈ F → A ⊆ C → SDer F (C :: π)
  | res {π : List (Clause V)} {C C1 C2 : Clause V} (l : Literal V) : SDer F π → C1 ∈ π →
      C2 ∈ π → C1.erase l ∪ C2.erase (neg l) ⊆ C → SDer F (C :: π)

theorem SDer.of_derivation {F : Set (Clause V)} {π : List (Clause V)}
    (h : IsDerivation F π) : SDer F π := by
  induction h with
  | nil => exact SDer.nil
  | ax _ hC ih => exact SDer.ax ih hC (Finset.Subset.refl _)
  | res _ hC hD hR ih =>
    obtain ⟨v, hv1, hv2, rfl⟩ := hR
    exact SDer.res (v, true) ih hC hD (Finset.Subset.refl _)

/-- Subsumption in place of weakening: every line of a weakened derivation of width `W` has a
subclause with a real derivation of width `W`. -/
theorem SDer.sub {F : Set (Clause V)} {W : ℕ} (hF : ∀ A ∈ F, A.card ≤ W)
    {π : List (Clause V)} (h : SDer F π) (hw : ∀ C ∈ π, C.card ≤ W) :
    ∀ C ∈ π, ∃ C' : Clause V, C' ⊆ C ∧ Der F W C' := by
  induction h with
  | nil => intro C hC; simp at hC
  | @ax π C A _ hA hAC ih =>
    intro E hE
    rcases List.mem_cons.1 hE with rfl | hE
    · exact ⟨A, hAC, Der.ax hA (hF A hA)⟩
    · exact ih (fun C hC => hw C (List.mem_cons_of_mem _ hC)) E hE
  | @res π C C1 C2 l _ h1 h2 hsub ih =>
    have ih' := ih (fun C hC => hw C (List.mem_cons_of_mem _ hC))
    intro E hE
    rcases List.mem_cons.1 hE with rfl | hE
    · obtain ⟨C1', hs1, hd1⟩ := ih' C1 h1
      obtain ⟨C2', hs2, hd2⟩ := ih' C2 h2
      by_cases hl : l ∈ C1'
      · by_cases hnl : neg l ∈ C2'
        · have hss : C1'.erase l ∪ C2'.erase (neg l) ⊆ E :=
            (Finset.union_subset_union (Finset.erase_subset_erase _ hs1)
              (Finset.erase_subset_erase _ hs2)).trans hsub
          exact ⟨_, hss, Der.res l hd1 hd2 hl hnl
            ((Finset.card_le_card hss).trans (hw E (by simp)))⟩
        · refine ⟨C2', ?_, hd2⟩
          intro x hx
          exact hsub (Finset.mem_union_right _
            (Finset.mem_erase.2 ⟨fun e => hnl (e ▸ hx), hs2 hx⟩))
      · refine ⟨C1', ?_, hd1⟩
        intro x hx
        exact hsub (Finset.mem_union_left _
          (Finset.mem_erase.2 ⟨fun e => hl (e ▸ hx), hs1 hx⟩))
    · exact ih' E hE

/-- The clause set after setting the literal `l` true. -/
def rF (l : Literal V) (F : Set (Clause V)) : Set (Clause V) :=
  {C | ∃ A ∈ F, l ∉ A ∧ C = A.erase (neg l)}

/-- A list of clauses after setting the literal `l` true. -/
def rs (l : Literal V) (π : List (Clause V)) : List (Clause V) :=
  (π.filter (fun C => l ∉ C)).map (fun C => C.erase (neg l))

theorem rs_cons_of_mem {l : Literal V} {C : Clause V} (π : List (Clause V)) (h : l ∈ C) :
    rs l (C :: π) = rs l π := by
  simp [rs, h]

theorem rs_cons_of_not_mem {l : Literal V} {C : Clause V} (π : List (Clause V)) (h : l ∉ C) :
    rs l (C :: π) = C.erase (neg l) :: rs l π := by
  simp [rs, h]

theorem mem_rs {l : Literal V} {π : List (Clause V)} {C : Clause V} (hC : C ∈ π)
    (h : l ∉ C) : C.erase (neg l) ∈ rs l π := by
  simp only [rs, List.mem_map, List.mem_filter]
  exact ⟨C, ⟨hC, by simpa using h⟩, rfl⟩

theorem of_mem_rs {l : Literal V} {π : List (Clause V)} {C' : Clause V} (h : C' ∈ rs l π) :
    ∃ C ∈ π, l ∉ C ∧ C' = C.erase (neg l) := by
  simp only [rs, List.mem_map, List.mem_filter] at h
  obtain ⟨C, ⟨hC, hl⟩, rfl⟩ := h
  exact ⟨C, hC, by simpa using hl, rfl⟩

theorem rF_card {l : Literal V} {F : Set (Clause V)} {k : ℕ} (hF : ∀ A ∈ F, A.card ≤ k) :
    ∀ A ∈ rF l F, A.card ≤ k := by
  rintro _ ⟨A, hA, _, rfl⟩
  exact (Finset.card_erase_le).trans (hF A hA)

/-- Restriction keeps weakened derivations, line by line. -/
theorem SDer.restrict (l : Literal V) {F : Set (Clause V)} {π : List (Clause V)}
    (h : SDer F π) : SDer (rF l F) (rs l π) := by
  induction h with
  | nil => exact SDer.nil
  | @ax π C A _ hA hAC ih =>
    by_cases hl : l ∈ C
    · rw [rs_cons_of_mem π hl]; exact ih
    · rw [rs_cons_of_not_mem π hl]
      exact SDer.ax ih ⟨A, hA, fun h => hl (hAC h), rfl⟩ (Finset.erase_subset_erase _ hAC)
  | @res π C C1 C2 m _ h1 h2 hsub ih =>
    by_cases hl : l ∈ C
    · rw [rs_cons_of_mem π hl]; exact ih
    · rw [rs_cons_of_not_mem π hl]
      by_cases hl1 : l ∈ C1
      · -- then `m = l`, and `C2` survives
        have hml : l = m := by
          by_contra hne
          exact hl (hsub (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hl1⟩)))
        subst hml
        have hl2 : l ∉ C2 := fun h2' =>
          hl (hsub (Finset.mem_union_right _
            (Finset.mem_erase.2 ⟨(neg_ne l).symm, h2'⟩)))
        refine SDer.res l ih (mem_rs h2 hl2) (mem_rs h2 hl2) ?_
        intro x hx
        have hx2 : x ∈ C2.erase (neg l) := by
          rcases Finset.mem_union.1 hx with hx | hx
          · exact Finset.mem_of_mem_erase hx
          · exact Finset.mem_of_mem_erase hx
        exact Finset.mem_erase.2
          ⟨(Finset.mem_erase.1 hx2).1, hsub (Finset.mem_union_right _ hx2)⟩
      · by_cases hl2 : l ∈ C2
        · -- then `l = neg m`, and `C1` survives
          have hml : l = neg m := by
            by_contra hne
            exact hl (hsub (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hl2⟩)))
          have hmn : neg l = m := by rw [hml, neg_neg]
          refine SDer.res l ih (mem_rs h1 hl1) (mem_rs h1 hl1) ?_
          intro x hx
          have hx1 : x ∈ C1.erase (neg l) := by
            rcases Finset.mem_union.1 hx with hx | hx
            · exact Finset.mem_of_mem_erase hx
            · exact Finset.mem_of_mem_erase hx
          refine Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx1).1, ?_⟩
          rw [hmn] at hx1
          exact hsub (Finset.mem_union_left _ hx1)
        · refine SDer.res m ih (mem_rs h1 hl1) (mem_rs h2 hl2) ?_
          intro x hx
          rcases Finset.mem_union.1 hx with hx | hx
          · obtain ⟨hxm, hx⟩ := Finset.mem_erase.1 hx
            obtain ⟨hxl, hx⟩ := Finset.mem_erase.1 hx
            exact Finset.mem_erase.2
              ⟨hxl, hsub (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxm, hx⟩))⟩
          · obtain ⟨hxm, hx⟩ := Finset.mem_erase.1 hx
            obtain ⟨hxl, hx⟩ := Finset.mem_erase.1 hx
            exact Finset.mem_erase.2
              ⟨hxl, hsub (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxm, hx⟩))⟩

/-- The number of lines with more than `d` literals. -/
def fat (d : ℕ) (π : List (Clause V)) : ℕ := π.countP (fun C => d < C.card)

/-- The number of lines with more than `d` literals that hold the literal `l`. -/
def cnt (d : ℕ) (l : Literal V) (π : List (Clause V)) : ℕ :=
  π.countP (fun C => d < C.card ∧ l ∈ C)

theorem fat_le_length (d : ℕ) (π : List (Clause V)) : fat d π ≤ π.length :=
  List.countP_le_length

theorem fat_rs (d : ℕ) (l : Literal V) (π : List (Clause V)) :
    fat d (rs l π) + cnt d l π ≤ fat d π := by
  induction π with
  | nil => simp [fat, cnt, rs]
  | cons C π ih =>
    by_cases hl : l ∈ C
    · rw [rs_cons_of_mem π hl]
      by_cases hd : d < C.card
      · simp only [fat, cnt, List.countP_cons, hd, hl] at ih ⊢
        simp only [and_self, decide_true, if_true]
        omega
      · simp only [fat, cnt, List.countP_cons, hd, hl] at ih ⊢
        simp only [false_and, decide_false, Bool.false_eq_true, if_false]
        omega
    · rw [rs_cons_of_not_mem π hl]
      have hc : (C.erase (neg l)).card ≤ C.card := Finset.card_erase_le
      by_cases hd : d < C.card
      · by_cases hd' : d < (C.erase (neg l)).card
        · simp only [fat, cnt, List.countP_cons, hd, hd', hl] at ih ⊢
          simp only [and_false, decide_true, decide_false, Bool.false_eq_true, if_true,
            if_false]
          omega
        · simp only [fat, cnt, List.countP_cons, hd, hd', hl] at ih ⊢
          simp only [and_false, decide_true, decide_false, Bool.false_eq_true, if_true,
            if_false]
          omega
      · have hd' : ¬ d < (C.erase (neg l)).card := by omega
        simp only [fat, cnt, List.countP_cons, hd, hd', hl] at ih ⊢
        simp only [and_false, decide_false, Bool.false_eq_true, if_false]
        omega

theorem sum_cnt (d : ℕ) (L : Finset (Literal V)) :
    ∀ π : List (Clause V), (∀ C ∈ π, C ⊆ L) → (d + 1) * fat d π ≤ ∑ l ∈ L, cnt d l π := by
  intro π
  induction π with
  | nil => intro _; simp [fat, cnt]
  | cons C π ih =>
    intro hsub
    have ih' := ih (fun D hD => hsub D (List.mem_cons_of_mem _ hD))
    have hCL : C ⊆ L := hsub C (by simp)
    have hsplit : ∑ l ∈ L, cnt d l (C :: π) =
        ∑ l ∈ L, cnt d l π + ∑ l ∈ L, (if d < C.card ∧ l ∈ C then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro l _
      by_cases hp : d < C.card ∧ l ∈ C
      · simp [cnt, List.countP_cons, hp]
      · simp [cnt, List.countP_cons, hp]
    rw [hsplit]
    by_cases hd : d < C.card
    · have hsum : ∑ l ∈ L, (if d < C.card ∧ l ∈ C then 1 else 0) = C.card := by
        have : ∀ l ∈ L, (if d < C.card ∧ l ∈ C then 1 else 0) = if l ∈ C then 1 else 0 := by
          intro l _; simp [hd]
        rw [Finset.sum_congr rfl this, ← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 hCL]
      have hf : fat d (C :: π) = fat d π + 1 := by simp [fat, List.countP_cons, hd]
      rw [hsum, hf]
      have : (d + 1) * (fat d π + 1) = (d + 1) * fat d π + (d + 1) := by ring
      omega
    · have hsum : ∑ l ∈ L, (if d < C.card ∧ l ∈ C then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro l _; simp [hd]
      have hf : fat d (C :: π) = fat d π := by simp [fat, List.countP_cons, hd]
      rw [hsum, hf]
      omega

/-- Pigeonhole: some literal lies in a `(d + 1) / |L|` fraction of the fat lines. -/
theorem exists_popular (d : ℕ) (L : Finset (Literal V)) (π : List (Clause V))
    (hsub : ∀ C ∈ π, C ⊆ L) (hpos : 0 < fat d π) :
    ∃ l ∈ L, (d + 1) * fat d π ≤ cnt d l π * L.card := by
  have hs := sum_cnt d L π hsub
  rcases L.eq_empty_or_nonempty with rfl | hne
  · simp at hs; omega
  · refine Finset.exists_le_of_sum_le hne ?_
    rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_right _ hs

/-- Lifting back: a width `W` derivation from `F` with `l` set true gives a width `W + 1`
derivation from `F` of the same clause, or of that clause with the opposite literal added. -/
theorem lift (l : Literal V) {F : Set (Clause V)} {W : ℕ} {C : Clause V}
    (h : Der (rF l F) W C) :
    (l ∉ C ∧ neg l ∉ C) ∧ (Der F (W + 1) C ∨ Der F (W + 1) (insert (neg l) C)) := by
  induction h with
  | ax hC hW =>
    obtain ⟨A, hA, hl, rfl⟩ := hC
    refine ⟨⟨fun h => hl (Finset.mem_of_mem_erase h), fun h => (Finset.mem_erase.1 h).1 rfl⟩,
      ?_⟩
    by_cases hn : neg l ∈ A
    · right
      rw [Finset.insert_erase hn]
      have := Finset.card_erase_of_mem hn
      exact Der.ax hA (by omega)
    · left
      have he : A.erase (neg l) = A := Finset.erase_eq_self.2 hn
      rw [he] at hW ⊢
      exact Der.ax hA (by omega)
  | @res C D m _ _ hm hnm hW ihC ihD =>
    obtain ⟨⟨hlC, hnC⟩, hC'⟩ := ihC
    obtain ⟨⟨hlD, hnD⟩, hD'⟩ := ihD
    have h1 : neg l ≠ m := fun e => hnC (e ▸ hm)
    have h2 : neg l ≠ neg m := fun e => hnD (e ▸ hnm)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h
      rcases Finset.mem_union.1 h with h | h
      · exact hlC (Finset.mem_of_mem_erase h)
      · exact hlD (Finset.mem_of_mem_erase h)
    · intro h
      rcases Finset.mem_union.1 h with h | h
      · exact hnC (Finset.mem_of_mem_erase h)
      · exact hnD (Finset.mem_of_mem_erase h)
    · have hcard : (insert (neg l) (C.erase m ∪ D.erase (neg m))).card ≤ W + 1 :=
        (Finset.card_insert_le _ _).trans (by omega)
      rcases hC' with hC' | hC' <;> rcases hD' with hD' | hD'
      · exact Or.inl (Der.res m hC' hD' hm hnm (by omega))
      · right
        have e : C.erase m ∪ (insert (neg l) D).erase (neg m) =
            insert (neg l) (C.erase m ∪ D.erase (neg m)) := by
          rw [Finset.erase_insert_of_ne h2, Finset.union_insert]
        rw [← e]
        exact Der.res m hC' hD' hm (Finset.mem_insert_of_mem hnm) (by rw [e]; exact hcard)
      · right
        have e : (insert (neg l) C).erase m ∪ D.erase (neg m) =
            insert (neg l) (C.erase m ∪ D.erase (neg m)) := by
          rw [Finset.erase_insert_of_ne h1, Finset.insert_union]
        rw [← e]
        exact Der.res m hC' hD' (Finset.mem_insert_of_mem hm) hnm (by rw [e]; exact hcard)
      · right
        have e : (insert (neg l) C).erase m ∪ (insert (neg l) D).erase (neg m) =
            insert (neg l) (C.erase m ∪ D.erase (neg m)) := by
          rw [Finset.erase_insert_of_ne h1, Finset.erase_insert_of_ne h2, Finset.insert_union,
            Finset.union_insert, Finset.insert_idem]
        rw [← e]
        exact Der.res m hC' hD' (Finset.mem_insert_of_mem hm) (Finset.mem_insert_of_mem hnm)
          (by rw [e]; exact hcard)

/-- With the unit clause `{m}` in hand, every derivation from `F` with `m` set true is a
derivation from `F`. -/
theorem unit_resolve (m : Literal V) {F : Set (Clause V)} {W : ℕ} (hu : Der F W {m})
    (hk : ∀ A ∈ F, A.card ≤ W) {C : Clause V} (h : Der (rF m F) W C) : Der F W C := by
  induction h with
  | ax hC hW =>
    obtain ⟨A, hA, hl, rfl⟩ := hC
    by_cases hn : neg m ∈ A
    · have he : A.erase (neg m) ∪ ({m} : Clause V).erase (neg (neg m)) = A.erase (neg m) := by
        rw [neg_neg, Finset.erase_singleton, Finset.union_empty]
      have hmem : neg (neg m) ∈ ({m} : Clause V) := by rw [neg_neg]; simp
      have := Der.res (neg m) (Der.ax hA (hk A hA)) hu hn hmem (by rw [he]; exact hW)
      rwa [he] at this
    · have he : A.erase (neg m) = A := Finset.erase_eq_self.2 hn
      rw [he]
      exact Der.ax hA (hk A hA)
  | res l _ _ hl hnl hW ihC ihD => exact Der.res l ihC ihD hl hnl hW

theorem arith {f f1 c M d Lc b : ℕ} (h1 : f1 + c ≤ f) (h2 : (d + 1) * f ≤ c * Lc)
    (hL : Lc ≤ M) (hM : 0 < M) (h : f * (M - d) ^ (b + 1) < M ^ (b + 1)) :
    f1 * (M - d) ^ b < M ^ b := by
  have h3 : (d + 1) * f ≤ c * M := h2.trans (Nat.mul_le_mul_left _ hL)
  have key : f1 * M ≤ f * (M - d) := by
    by_cases hd : d ≤ M
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
      have he : d + e - d = e := by omega
      rw [he]
      have := Nat.mul_le_mul_right (d + e) h1
      nlinarith
    · have hfc : f ≤ c := by
        by_contra hcf
        have hcf : c + 1 ≤ f := by omega
        have h4 := Nat.mul_le_mul_right M hcf
        have h5 : f * M ≤ f * d := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      have : f1 = 0 := by omega
      simp [this]
  have h6 : f1 * (M - d) ^ b * M < M ^ b * M := by
    calc f1 * (M - d) ^ b * M = f1 * M * (M - d) ^ b := by ring
      _ ≤ f * (M - d) * (M - d) ^ b := Nat.mul_le_mul_right _ key
      _ = f * (M - d) ^ (b + 1) := by ring
      _ < M ^ (b + 1) := h
      _ = M ^ b * M := by ring
  exact Nat.lt_of_mul_lt_mul_right h6

/-- The counting induction: a weakened refutation of `F` over the literals `L`, with fewer
than `(M / (M - d)) ^ b` fat lines, gives a real refutation of width `d + b + k`. -/
theorem main (M d k : ℕ) : ∀ (n : ℕ) (L : Finset (Literal V)) (F : Set (Clause V))
    (π : List (Clause V)) (b : ℕ), L.card ≤ n → L.card ≤ M → (∀ A ∈ F, A.card ≤ k) →
    SDer F π → (∅ : Clause V) ∈ π → (∀ C ∈ π, C ⊆ L) →
    fat d π * (M - d) ^ b < M ^ b → Der F (d + b + k) ∅ := by
  have base : ∀ (F : Set (Clause V)) (π : List (Clause V)) (b : ℕ),
      (∀ A ∈ F, A.card ≤ k) → SDer F π → (∅ : Clause V) ∈ π → fat d π = 0 →
      Der F (d + b + k) ∅ := by
    intro F π b hk hS hemp hf
    have hw : ∀ C ∈ π, C.card ≤ d + b + k := by
      intro C hC
      have := (List.countP_eq_zero.1 hf) C hC
      simp only [decide_eq_true_eq, not_lt] at this
      omega
    obtain ⟨C', hsub, hder⟩ :=
      hS.sub (W := d + b + k) (fun A hA => (hk A hA).trans (by omega)) hw ∅ hemp
    rw [Finset.subset_empty.1 hsub] at hder
    exact hder
  intro n
  induction n with
  | zero =>
    intro L F π b hLn hLM hk hS hemp hsub hb
    by_cases hf : fat d π = 0
    · exact base F π b hk hS hemp hf
    · obtain ⟨l, hl, -⟩ := exists_popular d L π hsub (Nat.pos_of_ne_zero hf)
      have : L = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [this] at hl
      simp at hl
  | succ n ih =>
    intro L F π b hLn hLM hk hS hemp hsub hb
    by_cases hf : fat d π = 0
    · exact base F π b hk hS hemp hf
    · have hpos : 0 < fat d π := Nat.pos_of_ne_zero hf
      obtain ⟨l, hl, hpop⟩ := exists_popular d L π hsub hpos
      have hLe : (L.erase l).card ≤ n := by
        rw [Finset.card_erase_of_mem hl]; omega
      have hLeM : (L.erase l).card ≤ M := (Finset.card_erase_le).trans hLM
      cases b with
      | zero => simp at hb; omega
      | succ b =>
        have hM : 0 < M := by
          rcases Nat.eq_zero_or_pos M with h0 | h0
          · subst h0; simp at hb
          · exact h0
        have hb1 : fat d (rs l π) * (M - d) ^ b < M ^ b :=
          arith (fat_rs d l π) hpop hLM hM hb
        have hemp1 : (∅ : Clause V) ∈ rs l π := by
          have := mem_rs (l := l) hemp (by simp)
          simpa using this
        have hsub1 : ∀ C ∈ rs l π, C ⊆ L.erase l := by
          intro C' hC'
          obtain ⟨C, hC, hlC, rfl⟩ := of_mem_rs hC'
          intro x hx
          have hxC := Finset.mem_of_mem_erase hx
          exact Finset.mem_erase.2 ⟨fun e => hlC (e ▸ hxC), hsub C hC hxC⟩
        have ih1 := ih (L.erase l) (rF l F) (rs l π) b hLe hLeM (rF_card hk)
          (hS.restrict l) hemp1 hsub1 hb1
        obtain ⟨-, h | h⟩ := lift l ih1
        · exact h.mono (by omega)
        · have hu : Der F (d + (b + 1) + k) {neg l} := by
            have h' : Der F (d + b + k + 1) {neg l} := by simpa using h
            exact h'.mono (by omega)
          have hemp2 : (∅ : Clause V) ∈ rs (neg l) π := by
            have := mem_rs (l := neg l) hemp (by simp)
            simpa using this
          have hsub2 : ∀ C ∈ rs (neg l) π, C ⊆ L.erase l := by
            intro C' hC'
            obtain ⟨C, hC, hlC, rfl⟩ := of_mem_rs hC'
            rw [neg_neg]
            exact Finset.erase_subset_erase _ (hsub C hC)
          have hb2 : fat d (rs (neg l) π) * (M - d) ^ (b + 1) < M ^ (b + 1) := by
            have := fat_rs d (neg l) π
            exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hb
          have ih2 := ih (L.erase l) (rF (neg l) F) (rs (neg l) π) (b + 1) hLe hLeM
            (rF_card hk) (hS.restrict (neg l)) hemp2 hsub2 hb2
          exact unit_resolve (neg l) hu (fun A hA => (hk A hA).trans (by omega)) ih2

end PEqualNP.ProofComplexity.Helpers.SizeWidth

/-!
# Short resolution refutations give narrow ones: the choice of parameters

With `n` variables and a refutation of `S ≥ 2` lines, take the fatness threshold `d` and the
exponent `b` both equal to `t = ⌊√(2 n ln S)⌋ + 1`. Then `S (1 - t / 2n) ^ t < 1`, so the
counting induction `main` of `SizeWidth1` gives width `k + 2 t ≤ k + 8 √(n ln S)`.
-/

namespace PEqualNP.ProofComplexity.Helpers.SizeWidth

open PEqualNP.ProofComplexity

theorem params (N S : ℕ) (hN : 1 ≤ N) (hS : 2 ≤ S) :
    ∃ t : ℕ, S * (2 * N - t) ^ t < (2 * N) ^ t ∧
      (2 * t : ℝ) ≤ 8 * Real.sqrt ((N : ℝ) * Real.log (S : ℝ)) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSr : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hSpos : (0 : ℝ) < S := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog : (0.69 : ℝ) < Real.log S :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hSr)
  set x : ℝ := (N : ℝ) * Real.log (S : ℝ) with hx
  have hx69 : (0.69 : ℝ) < x := by rw [hx]; nlinarith
  have hx0 : 0 ≤ x := by linarith
  set s : ℝ := Real.sqrt x with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg x
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx0
  have hshalf : (1 : ℝ) ≤ 2 * s := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  set r : ℝ := Real.sqrt (2 * x) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * x := Real.sq_sqrt (by linarith)
  have hrs : r ≤ 2 * s := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  refine ⟨⌊r⌋₊ + 1, ?_, ?_⟩
  · set t : ℕ := ⌊r⌋₊ + 1 with ht
    have htr : r < (t : ℝ) := by
      rw [ht]; push_cast; exact Nat.lt_floor_add_one r
    have ht2 : 2 * x < (t : ℝ) ^ 2 := by nlinarith
    have ht1 : 1 ≤ t := by omega
    by_cases hle : 2 * N ≤ t
    · have h0 : 2 * N - t = 0 := by omega
      rw [h0, zero_pow (by omega), mul_zero]
      exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    · push_neg at hle
      have hle' : t ≤ 2 * N := hle.le
      have hMpos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
      have hreal : (S : ℝ) * (2 * (N : ℝ) - t) ^ t < (2 * (N : ℝ)) ^ t := by
        have htM : (t : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hle'
        have h1 : 2 * (N : ℝ) - t ≤ 2 * (N : ℝ) * Real.exp (-((t : ℝ) / (2 * (N : ℝ)))) := by
          have := Real.add_one_le_exp (-((t : ℝ) / (2 * (N : ℝ))))
          have h2 : 2 * (N : ℝ) * (-((t : ℝ) / (2 * (N : ℝ))) + 1) = 2 * (N : ℝ) - t := by
            field_simp
            ring
          rw [← h2]
          exact mul_le_mul_of_nonneg_left this hMpos.le
        have h3 : (2 * (N : ℝ) - t) ^ t ≤
            (2 * (N : ℝ)) ^ t * Real.exp (-((t : ℝ) / (2 * (N : ℝ)))) ^ t := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by linarith) h1 t
        have h4 : Real.exp (-((t : ℝ) / (2 * (N : ℝ)))) ^ t < (S : ℝ)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_log hSpos, ← Real.exp_neg, Real.exp_lt_exp]
          have h5 : Real.log S < (t : ℝ) * ((t : ℝ) / (2 * (N : ℝ))) := by
            rw [← mul_div_assoc, lt_div_iff₀ hMpos]
            have : Real.log (S : ℝ) * (2 * (N : ℝ)) = 2 * x := by rw [hx]; ring
            rw [this]
            nlinarith
          linarith
        have hMt : (0 : ℝ) < (2 * (N : ℝ)) ^ t := pow_pos hMpos t
        calc (S : ℝ) * (2 * (N : ℝ) - t) ^ t
            ≤ (S : ℝ) * ((2 * (N : ℝ)) ^ t * Real.exp (-((t : ℝ) / (2 * (N : ℝ)))) ^ t) :=
              mul_le_mul_of_nonneg_left h3 hSpos.le
          _ < (S : ℝ) * ((2 * (N : ℝ)) ^ t * (S : ℝ)⁻¹) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h4 hMt) hSpos
          _ = (2 * (N : ℝ)) ^ t := by field_simp
      have hcast : ((S * (2 * N - t) ^ t : ℕ) : ℝ) < (((2 * N) ^ t : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hle']
        exact hreal
      exact_mod_cast hcast
  · have hfl : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0
    push_cast
    linarith

/-- Ben-Sasson and Wigderson: a resolution refutation of `S` lines of a formula with clauses
of at most `k` literals over `n` variables gives one of width `k + 8 √(n ln S)`. -/
theorem bsw : ∃ c : ℝ, ∀ (V : Type) [DecidableEq V] [Fintype V] (F : Set (Clause V))
    (π : List (Clause V)) (k : ℕ), IsRefutation F π → (∀ C ∈ F, C.card ≤ k) →
    ∃ π' : List (Clause V), IsRefutation F π' ∧ ∀ C ∈ π',
      (C.card : ℝ) ≤ (k : ℝ) + c * Real.sqrt ((Fintype.card V : ℝ) * Real.log (π.length : ℝ)) := by
  refine ⟨8, ?_⟩
  intro V _ _ F π k hπ hk
  have hnn : ∀ y : ℝ, (0 : ℝ) ≤ (k : ℝ) + 8 * Real.sqrt y := fun y =>
    add_nonneg (Nat.cast_nonneg k) (mul_nonneg (by norm_num) (Real.sqrt_nonneg y))
  by_cases hN : Fintype.card V = 0
  · -- no variables: every clause is empty
    haveI : IsEmpty V := Fintype.card_eq_zero_iff.1 hN
    refine ⟨π, hπ, ?_⟩
    intro C _
    rw [Finset.eq_empty_of_isEmpty C]
    simpa using hnn _
  by_cases hS : π.length < 2
  · -- one line: it is the empty clause
    refine ⟨π, hπ, ?_⟩
    intro C hC
    have hlen : π.length = 1 := by
      have := List.length_pos_of_mem hπ.2
      omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
    have ha : (∅ : Clause V) = a := by simpa using hπ.2
    have hCa : C = a := by simpa using hC
    rw [hCa, ← ha]
    simpa using hnn _
  · push_neg at hS
    obtain ⟨t, ht1, ht2⟩ := params (Fintype.card V) π.length (Nat.pos_of_ne_zero hN) hS
    have hcard : (Finset.univ : Finset (Literal V)).card ≤ 2 * Fintype.card V := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]; omega
    have hfat : fat t π * (2 * Fintype.card V - t) ^ t < (2 * Fintype.card V) ^ t :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (fat_le_length t π)) ht1
    have hder := main (2 * Fintype.card V) t k (2 * Fintype.card V) Finset.univ F π t hcard
      hcard hk (SDer.of_derivation hπ.1) hπ.2 (fun C _ => Finset.subset_univ C) hfat
    obtain ⟨π', hπ', hemp', hw⟩ := hder.toList
    refine ⟨π', ⟨hπ', hemp'⟩, ?_⟩
    intro C hC
    have h1 : ((C.card : ℕ) : ℝ) ≤ ((t + t + k : ℕ) : ℝ) := by exact_mod_cast hw C hC
    push_cast at h1
    linarith

end PEqualNP.ProofComplexity.Helpers.SizeWidth

namespace PEqualNP.ResolutionCover.Expansion

open PEqualNP.Search.Helpers
open scoped BigOperators

variable {m n : Nat}

/-- Each numbered edge is counted once, including when two edges have the same endpoints. -/
def boundary (G : EdgeGraph m n) (U : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter (fun e => ¬ ((G.ends e).1 ∈ U ↔ (G.ends e).2 ∈ U))

theorem mem_boundary {G : EdgeGraph m n} {U : Finset (Fin m)} {e : Fin n} :
    e ∈ boundary G U ↔ ¬ ((G.ends e).1 ∈ U ↔ (G.ends e).2 ∈ U) := by
  simp [boundary]

def Expands (G : EdgeGraph m n) (D : Nat) : Prop :=
  ∀ U : Finset (Fin m), 2*U.card ≤ m → U.card ≤ D*(boundary G U).card

private noncomputable def component (G : EdgeGraph m n) (S : Finset (Fin n)) (v : Fin m) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun w => G.Reach S v w)

private theorem mem_component {G : EdgeGraph m n} {S : Finset (Fin n)} {u v : Fin m} :
    v ∈ component G S u ↔ G.Reach S u v := by simp [component]

private noncomputable def components (G : EdgeGraph m n) (S : Finset (Fin n)) :
    Finset (Finset (Fin m)) :=
  Finset.univ.image (component G S)

private theorem mem_components {G : EdgeGraph m n} {S : Finset (Fin n)}
    {U : Finset (Fin m)} : U ∈ components G S ↔ ∃ v, component G S v = U := by
  simp [components]

private theorem component_eq_of_mem {G : EdgeGraph m n} {S : Finset (Fin n)} {v w : Fin m}
    (reaches : w ∈ component G S v) : component G S v = component G S w := by
  have path := mem_component.mp reaches
  ext u
  simp only [mem_component]
  exact ⟨fun a => (reach_symm path).trans a, fun b => path.trans b⟩

private theorem component_of_member {G : EdgeGraph m n} {S : Finset (Fin n)}
    {U : Finset (Fin m)} {v : Fin m} (part : U ∈ components G S) (hv : v ∈ U) :
    U = component G S v := by
  obtain ⟨w, rfl⟩ := mem_components.mp part
  exact component_eq_of_mem hv

private theorem component_card_sum (G : EdgeGraph m n) (S : Finset (Fin n)) :
    (∑ U ∈ components G S, U.card) = m := by
  have pairwise : (↑(components G S) : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro U hU V hV different
    apply Finset.disjoint_left.mpr
    intro v inU inV
    exact different ((component_of_member hU inU).trans (component_of_member hV inV).symm)
  have union : (components G S).biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    exact Finset.mem_biUnion.mpr ⟨component G S v, mem_components.mpr ⟨v,rfl⟩,
      mem_component.mpr Relation.ReflTransGen.refl⟩
  simpa only [id_eq, union, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_biUnion pairwise).symm

private theorem component_boundary_subset {G : EdgeGraph m n} {S : Finset (Fin n)}
    {U : Finset (Fin m)} (part : U ∈ components G S) : boundary G U ⊆ S := by
  intro e crosses
  by_contra outside
  have edge : G.Adj S (G.ends e).1 (G.ends e).2 :=
    ⟨e,outside,Or.inl (Prod.eta _)⟩
  have path : G.Reach S (G.ends e).1 (G.ends e).2 := Relation.ReflTransGen.single edge
  obtain ⟨v,rfl⟩ := mem_components.mp part
  apply mem_boundary.mp crosses
  simp only [mem_component]
  exact ⟨fun h => h.trans path, fun h => h.trans (reach_symm path)⟩

private theorem crossing_components_le (G : EdgeGraph m n) (S : Finset (Fin n)) (e : Fin n) :
    ((components G S).filter (fun U => e ∈ boundary G U)).card ≤ 2 := by
  have sub : (components G S).filter (fun U => e ∈ boundary G U) ⊆
      {component G S (G.ends e).1, component G S (G.ends e).2} := by
    intro U inside
    obtain ⟨part,crosses⟩ := Finset.mem_filter.mp inside
    by_cases left : (G.ends e).1 ∈ U
    · exact Finset.mem_insert.mpr (Or.inl (component_of_member part left))
    · have right : (G.ends e).2 ∈ U := by
        by_contra missing
        exact (mem_boundary.mp crosses) (by simp [left,missing])
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (component_of_member part right)))
  exact (Finset.card_le_card sub).trans Finset.card_le_two

private theorem component_cut_sum (G : EdgeGraph m n) (S : Finset (Fin n)) :
    (∑ U ∈ components G S, (boundary G U).card) ≤ 2*S.card := by
  calc
    _ = ∑ U ∈ components G S, (S.filter (fun e => e ∈ boundary G U)).card := by
      apply Finset.sum_congr rfl
      intro U part
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun hit => ⟨component_boundary_subset part hit, hit⟩, And.right⟩
    _ = ∑ U ∈ components G S, ∑ e ∈ S, if e ∈ boundary G U then 1 else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ S, ∑ U ∈ components G S, if e ∈ boundary G U then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ S, ((components G S).filter (fun U => e ∈ boundary G U)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum (fun e _ => crossing_components_le G S e)
    _ = 2*S.card := by simp [Nat.mul_comm]

/-- After deleting fewer than m/(2D) edges, some component still contains a majority. -/
theorem majority_of_expansion {G : EdgeGraph m n} {D : Nat} (expand : Expands G D)
    (S : Finset (Fin n)) (bound : 2*D*S.card < m) : ∃ v, G.BigComp S v := by
  by_contra! none
  have small (U : Finset (Fin m)) (part : U ∈ components G S) : 2*U.card ≤ m := by
    obtain ⟨v,rfl⟩ := mem_components.mp part
    exact Nat.le_of_not_gt (none v)
  have total : m ≤ 2*D*S.card := by
    calc
      m = ∑ U ∈ components G S, U.card := (component_card_sum G S).symm
      _ ≤ ∑ U ∈ components G S, D*(boundary G U).card :=
        Finset.sum_le_sum (fun U part => expand U (small U part))
      _ = D*(∑ U ∈ components G S, (boundary G U).card) := by rw [Finset.mul_sum]
      _ ≤ D*(2*S.card) := Nat.mul_le_mul_left _ (component_cut_sum G S)
      _ = 2*D*S.card := by ring
  exact (Nat.not_lt_of_ge total) bound

/-- The number of numbered edges, counted with multiplicity, is at most 3m/2. -/
theorem edge_count_le_of_degree {G : EdgeGraph m n}
    (degree : ∀ v, (G.incident v).card ≤ 3) : 2*n ≤ 3*m := by
  have twice : (∑ v, (G.incident v).card) = 2*n := by
    simpa [tcount] using sum_tcount G (fun _ => true)
  rw [← twice]
  calc
    _ ≤ ∑ _v : Fin m, 3 := Finset.sum_le_sum (fun v _ => degree v)
    _ = 3*m := by simp [Nat.mul_comm]

end PEqualNP.ResolutionCover.Expansion

namespace PEqualNP.ResolutionCover.CubicFamily

open PEqualNP.Search.Helpers
open PEqualNP.ResolutionCover.Expansion
open PEqualNP.Outside.L_pcx_409_aux
open scoped BigOperators

private abbrev Bank (N : Nat) := Bool × Fin N
private abbrev Vertex (N : Nat) := Bool × Bank N
private abbrev Edge (N : Nat) := Fin 3 × Bank N

/-- The red, blue, and cross perfect matchings in the accepted L-pcx-409 construction. -/
private def route {N : Nat} (p0 p1 : Equiv.Perm (Fin N)) : Fin 3 → Equiv.Perm (Bank N) :=
  ![Equiv.refl _, Equiv.prodCongr (Equiv.refl _) (finRotate N), mkCrossPerm N p0 p1]

private def ends {N : Nat} (p0 p1 : Equiv.Perm (Fin N)) (e : Edge N) : Vertex N × Vertex N :=
  ((false, e.2), (true, route p0 p1 e.1 e.2))

private theorem loopless {N : Nat} (p0 p1 : Equiv.Perm (Fin N)) (e : Edge N) :
    (ends p0 p1 e).1 ≠ (ends p0 p1 e).2 := by
  intro eq
  have bad : false = true := congrArg Prod.fst eq
  cases bad

private noncomputable def vertexEquiv (N : Nat) : Vertex N ≃ Fin (4 * N) :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega)

private noncomputable def edgeEquiv (N : Nat) : Edge N ≃ Fin (6 * N) :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega)

private noncomputable def graph {N : Nat} (p0 p1 : Equiv.Perm (Fin N)) : EdgeGraph (4 * N) (6 * N) :=
  EdgeGraph.ofEquiv (vertexEquiv N) (edgeEquiv N) (ends p0 p1) (loopless p0 p1)

private theorem degree_le {N : Nat} (p0 p1 : Equiv.Perm (Fin N)) (v : Fin (4 * N)) :
    ((graph p0 p1).incident v).card ≤ 3 := by
  have bound := EdgeGraph.ofEquiv_incident_card (vertexEquiv N) (edgeEquiv N)
    (ends p0 p1) (loopless p0 p1) v
  apply bound.trans
  let x := (vertexEquiv N).symm v
  let incident := Finset.univ.filter (fun e : Edge N => (ends p0 p1 e).1 = x ∨ (ends p0 p1 e).2 = x)
  change incident.card ≤ 3
  have color_injective : Set.InjOn (fun e : Edge N => e.1) (↑incident : Set (Edge N)) := by
    rintro ⟨c,i⟩ hi ⟨d,j⟩ hj eq
    change c = d at eq
    subst d
    have left : (ends p0 p1 (c,i)).1 = x ∨ (ends p0 p1 (c,i)).2 = x :=
      (Finset.mem_filter.mp (show (c,i) ∈ incident from hi)).2
    have right : (ends p0 p1 (c,j)).1 = x ∨ (ends p0 p1 (c,j)).2 = x :=
      (Finset.mem_filter.mp (show (c,j) ∈ incident from hj)).2
    generalize hx : x = z at left right
    rcases z with ⟨side,k⟩
    cases side with
    | false =>
      have hi' : i = k := by simpa [ends] using left
      have hj' : j = k := by simpa [ends] using right
      exact Prod.ext rfl (hi'.trans hj'.symm)
    | true =>
      have hi' : route p0 p1 c i = k := by simpa [ends] using left
      have hj' : route p0 p1 c j = k := by simpa [ends] using right
      exact Prod.ext rfl ((route p0 p1 c).injective (hi'.trans hj'.symm))
  calc
    incident.card ≤ (Finset.univ : Finset (Fin 3)).card :=
      Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) color_injective
    _ = 3 := by simp

private theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ a : α, (Finset.univ.filter (fun b : β => p (a,b))).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]

private theorem count_matchings {N : Nat} [NeZero N] (p0 p1 : Equiv.Perm (Fin N))
    (y : Vertex N → Bool) :
    (Finset.univ.filter (fun e : Edge N => y (ends p0 p1 e).1 ≠ y (ends p0 p1 e).2)).card =
      railRed N y + railBlue N y + railCross0 N y p0 + railCross1 N y p1 := by
  rw [card_filter_prod, Fin.sum_univ_three]
  have red : (Finset.univ.filter (fun i : Bank N =>
      y (ends p0 p1 (0,i)).1 ≠ y (ends p0 p1 (0,i)).2)).card = railRed N y := rfl
  have blue : (Finset.univ.filter (fun i : Bank N =>
      y (ends p0 p1 (1,i)).1 ≠ y (ends p0 p1 (1,i)).2)).card = railBlue N y := by
    change (Finset.univ.filter (fun i : Bank N =>
      y (false,i) ≠ y (true,(i.1,finRotate N i.2)))).card = railBlue N y
    simp only [finRotate_apply, railBlue]
  have cross : (Finset.univ.filter (fun i : Bank N =>
      y (ends p0 p1 (2,i)).1 ≠ y (ends p0 p1 (2,i)).2)).card =
      railCross0 N y p0 + railCross1 N y p1 := by
    change (Finset.univ.filter (fun i : Bank N =>
      y (false,i) ≠ y (true,mkCrossPerm N p0 p1 i))).card = _
    rw [card_filter_prod, Fintype.sum_bool]
    simp [mkCrossPerm, railCross0, railCross1, Nat.add_comm]
  simp only [red, blue, cross, Nat.add_assoc]

private theorem mass_count {N : Nat} (U : Finset (Fin (4 * N))) :
    railMass N (fun v => decide (vertexEquiv N v ∈ U)) = U.card := by
  classical
  unfold railMass
  have equal : (Finset.univ.filter (fun v : Vertex N => decide (vertexEquiv N v ∈ U) = true)) =
      U.map (vertexEquiv N).symm.toEmbedding := by
    ext v
    simp [Finset.mem_map_equiv]
  rw [equal, Finset.card_map]

private theorem boundary_count {N : Nat} [NeZero N] (p0 p1 : Equiv.Perm (Fin N))
    (U : Finset (Fin (4 * N))) :
    let y : Vertex N → Bool := fun v => decide (vertexEquiv N v ∈ U)
    (boundary (graph p0 p1) U).card =
      railRed N y + railBlue N y + railCross0 N y p0 + railCross1 N y p1 := by
  classical
  let y : Vertex N → Bool := fun v => decide (vertexEquiv N v ∈ U)
  change _ = railRed N y + railBlue N y + railCross0 N y p0 + railCross1 N y p1
  have equal : (boundary (graph p0 p1) U).map (edgeEquiv N).symm.toEmbedding =
      Finset.univ.filter (fun e : Edge N => y (ends p0 p1 e).1 ≠ y (ends p0 p1 e).2) := by
    ext e
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, mem_boundary, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have endpoint : (graph p0 p1).ends (edgeEquiv N e) =
        (vertexEquiv N (ends p0 p1 e).1, vertexEquiv N (ends p0 p1 e).2) := by
      simp [graph, EdgeGraph.ofEquiv]
    rw [endpoint]
    by_cases first : vertexEquiv N (ends p0 p1 e).1 ∈ U <;>
      by_cases second : vertexEquiv N (ends p0 p1 e).2 ∈ U <;> simp [y, first, second]
  rw [← Finset.card_map (f := (edgeEquiv N).symm.toEmbedding), equal]
  exact count_matchings p0 p1 y

/-- An accepted expansion theorem on the three matchings, with every edge separately numbered. -/
theorem exists_expands (N : Nat) (positive : 0 < N) :
    ∃ G : EdgeGraph (4 * N) (6 * N), (∀ v, (G.incident v).card ≤ 3) ∧ Expands G 128 := by
  letI : NeZero N := ⟨Nat.ne_of_gt positive⟩
  obtain ⟨p0,p1,expand⟩ := exists_expander_perms N positive
  refine ⟨graph p0 p1, degree_le p0 p1, ?_⟩
  intro U half
  let y : Vertex N → Bool := fun v => decide (vertexEquiv N v ∈ U)
  have mass : railMass N y = U.card := mass_count U
  have cut : (boundary (graph p0 p1) U).card =
      railRed N y + railBlue N y + railCross0 N y p0 + railCross1 N y p1 :=
    boundary_count p0 p1 U
  simpa only [mass, ← cut] using expand y (by rwa [mass])

end PEqualNP.ResolutionCover.CubicFamily

namespace PEqualNP.ResolutionCover.TseitinCover

open Classical
open PEqualNP.ProofComplexity (Clause IsRefutation Satisfiable)
open PEqualNP.Search.Helpers (EdgeGraph DuplicatorStrategy tseitin tseitinClause tseitin_width
  tseitin_unsat tseitin_duplicator Falsifies)
open PEqualNP.SparseTriples (Formula slots occurrences board_card)
open PEqualNP.SparseDegree (count width E)
open PEqualNP.Outside.L_meta_61142_aux (BF_card BF_deg)
open scoped BigOperators

variable {m n : Nat}

noncomputable def lengths (G : EdgeGraph m n) (v₀ : Fin m) :=
  ClauseIndex.lengths (tseitin G v₀)

noncomputable def formula (G : EdgeGraph m n) (v₀ : Fin m) :
    Formula n (tseitin G v₀).card (lengths G v₀) :=
  ClauseIndex.formula (tseitin G v₀)

theorem source_eq (G : EdgeGraph m n) (v₀ : Fin m) :
    sourceCNF (formula G v₀) = (↑(tseitin G v₀) : Set (Clause (Fin n))) := by
  ext C
  change (∃ h, Finset.univ.image (formula G v₀ h) = C) ↔ C ∈ tseitin G v₀
  constructor
  · rintro ⟨h,rfl⟩
    have row := ClauseIndex.row_eq_image (tseitin G v₀) h
    change ClauseIndex.row (tseitin G v₀) h = Finset.univ.image (formula G v₀ h) at row
    rw [← row]
    exact ClauseIndex.row_mem (tseitin G v₀) h
  · intro mem
    obtain ⟨h,row⟩ := (ClauseIndex.mem_family_iff _ _).mp mem
    exact ⟨h,(ClauseIndex.row_eq_image (tseitin G v₀) h).symm.trans row⟩

theorem lengths_le (G : EdgeGraph m n) (v₀ : Fin m)
    (degree : ∀ v, (G.incident v).card ≤ 3) (h : Fin (tseitin G v₀).card) :
    lengths G v₀ h ≤ 3 :=
  tseitin_width G v₀ degree _ (ClauseIndex.row_mem (tseitin G v₀) h)

theorem lengths_positive (G : EdgeGraph m n) (v₀ : Fin m) {K : Nat}
    (D : DuplicatorStrategy (↑(tseitin G v₀) : Set (Clause (Fin n))) K)
    (h : Fin (tseitin G v₀).card) : 0 < lengths G v₀ h := by
  by_contra no
  have empty : ClauseIndex.row (tseitin G v₀) h = ∅ := Finset.card_eq_zero.mp (by
    change lengths G v₀ h = 0
    omega)
  exact D.no_falsify ∅ D.empty_mem _ (ClauseIndex.row_mem (tseitin G v₀) h)
    (by simp [empty,Falsifies])

private theorem bad_patterns_le (I : Finset (Fin n)) (demand : Prop)
    [DecidablePred (fun T : Finset (Fin n) => (T.card % 2 = 1) ≠ demand)]
    (degree : I.card ≤ 3) :
    (I.powerset.filter (fun T => (T.card % 2 = 1) ≠ demand)).card ≤ 4 := by
  let R := I.powerset.filter (fun T => (T.card % 2 = 1) ≠ demand)
  have bound (a b : Nat) (small : Nat.choose 3 a + Nat.choose 3 b ≤ 4)
      (sub : R ⊆ I.powersetCard a ∪ I.powersetCard b) : R.card ≤ 4 := by
    calc
      _ ≤ (I.powersetCard a ∪ I.powersetCard b).card := Finset.card_le_card sub
      _ ≤ (I.powersetCard a).card + (I.powersetCard b).card := Finset.card_union_le _ _
      _ = I.card.choose a + I.card.choose b := by simp only [Finset.card_powersetCard]
      _ ≤ Nat.choose 3 a + Nat.choose 3 b :=
        Nat.add_le_add (Nat.choose_le_choose a degree) (Nat.choose_le_choose b degree)
      _ ≤ 4 := small
  change R.card ≤ 4
  by_cases oddDemand : demand
  · apply bound 0 2 (by decide)
    intro T mem
    obtain ⟨subset,wrong⟩ := Finset.mem_filter.mp mem
    have sub := Finset.mem_powerset.mp subset
    have range := (Finset.card_le_card sub).trans degree
    have even : T.card % 2 ≠ 1 := fun odd => wrong (propext ⟨fun _ => oddDemand,fun _ => odd⟩)
    have sizes : T.card = 0 ∨ T.card = 2 := by omega
    exact Finset.mem_union.mpr (sizes.imp (fun h => Finset.mem_powersetCard.mpr ⟨sub,h⟩)
      (fun h => Finset.mem_powersetCard.mpr ⟨sub,h⟩))
  · apply bound 1 3 (by decide)
    intro T mem
    obtain ⟨subset,wrong⟩ := Finset.mem_filter.mp mem
    have sub := Finset.mem_powerset.mp subset
    have range := (Finset.card_le_card sub).trans degree
    have odd : T.card % 2 = 1 := by
      by_contra even
      exact wrong (propext ⟨fun h => (even h).elim,fun h => (oddDemand h).elim⟩)
    have sizes : T.card = 1 ∨ T.card = 3 := by omega
    exact Finset.mem_union.mpr (sizes.imp (fun h => Finset.mem_powersetCard.mpr ⟨sub,h⟩)
      (fun h => Finset.mem_powersetCard.mpr ⟨sub,h⟩))

theorem clauses_le (G : EdgeGraph m n) (v₀ : Fin m) (degree : ∀ v, (G.incident v).card ≤ 3) :
    (tseitin G v₀).card ≤ 4*m := by
  let part (v : Fin m) := ((G.incident v).powerset.filter
    (fun T => (T.card % 2 = 1) ≠ (v = v₀))).image (tseitinClause G v)
  change (Finset.univ.biUnion part).card ≤ 4*m
  calc
    _ ≤ ∑ v, (part v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin m, 4 := Finset.sum_le_sum (fun v _ =>
      Finset.card_image_le.trans (bad_patterns_le (G.incident v) (v = v₀) (degree v)))
    _ = 4*m := by simp [Nat.mul_comm]

theorem occurrences_le (G : EdgeGraph m n) (v₀ : Fin m) (degree : ∀ v, (G.incident v).card ≤ 3) :
    occurrences (lengths G v₀) ≤ 12*m := by
  unfold occurrences
  calc
    _ ≤ ∑ _ : Fin (tseitin G v₀).card, 3 :=
      Finset.sum_le_sum (fun h _ => lengths_le G v₀ degree h)
    _ = 3*(tseitin G v₀).card := by simp [Nat.mul_comm]
    _ ≤ 12*m := by have count := clauses_le G v₀ degree; omega

theorem board_degree {v f : Nat} {len : Fin f → Nat} (F : Formula v f len) (i : Fin 3) (j : Nat) :
    (degreeFiber (degreeBoard F) i j).card ≤ 3 :=
  (BF_deg (width v len) (count ∅ F) (E ∅ F) i j).trans (by split <;> decide)

private theorem liftedFiber_card_le {v f : Nat} {len : Fin f → Nat} (F : Formula v f len)
    (p : Fin 3 × Nat) : (liftedFiber F p).card ≤ 3 := by
  have mem (t : BoardRow F) : t ∈ liftedFiber F p ↔ t.val p.1 = p.2 := by
    unfold liftedFiber
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have image : (liftedFiber F p).image Subtype.val = degreeFiber (degreeBoard F) p.1 p.2 := by
    ext t
    rw [Finset.mem_image,mem_degreeFiber]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨r.property,(mem r).mp hr⟩
    · rintro ⟨inBoard,onLabel⟩
      exact ⟨⟨t,inBoard⟩,(mem ⟨t,inBoard⟩).mpr onLabel,rfl⟩
  rw [← Finset.card_image_of_injective (liftedFiber F p) Subtype.val_injective,image]
  exact board_degree F p.1 p.2

theorem degree_axiom_width {v f : Nat} {len : Fin f → Nat} (F : Formula v f len)
    (C : Clause (BoardRow F)) (ax : C ∈ degreeCNF F) : C.card ≤ 3 := by
  obtain ⟨p,clauses⟩ := ax
  rcases clauses with positive | forbidden | conflict
  · obtain ⟨_,rfl⟩ := positive
    exact Finset.card_image_le.trans (liftedFiber_card_le F p)
  · obtain ⟨_,t,_,rfl⟩ := forbidden
    simp
  · obtain ⟨t,_,u,_,_,rfl⟩ := conflict
    exact (Finset.card_insert_le _ _).trans (by simp)

/-- A robust cubic source gives a linear-sized degree-three cover CNF with a width lower bound. -/
theorem tseitin_3matching_width (G : EdgeGraph m n) (v₀ : Fin m) (k : Nat)
    (hm : 2 ≤ m) (degree : ∀ v, (G.incident v).card ≤ 3)
    (big : ∀ S : Finset (Fin n), S.card ≤ 3*(k+1)+3 → ∃ v, G.BigComp S v)
    (charge : G.BigComp ∅ v₀) :
    let F := formula G v₀
    (degreeBoard F).card ≤ 42*(n+12*m) ∧
    (∀ i j, (degreeFiber (degreeBoard F) i j).card ≤ 3) ∧
    (∀ C ∈ degreeCNF F, C.card ≤ 3) ∧
    ¬ Satisfiable (degreeCNF F) ∧
    ∀ π : List (Clause (BoardRow F)), IsRefutation (degreeCNF F) π →
      (∀ C ∈ π, C.card ≤ k) → False := by
  let F := formula G v₀
  obtain ⟨D⟩ := tseitin_duplicator G v₀ (3*k+5) hm
    (fun S bound => big S (by omega)) charge
  refine ⟨?_,board_degree F,degree_axiom_width F,?_,?_⟩
  · have boardSize : (degreeBoard F).card = 7 * count ∅ F :=
      BF_card (width _ _) (count ∅ F) (E ∅ F)
    have small : count ∅ F ≤ 6*slots n (lengths G v₀) := board_card ∅ F
    have occ := occurrences_le G v₀ degree
    change (degreeBoard F).card ≤ _
    rw [boardSize]
    unfold slots at small
    omega
  · intro sat
    have source := degree_satisfiable_source F sat
    change Satisfiable (sourceCNF (formula G v₀)) at source
    rw [source_eq] at source
    exact tseitin_unsat G v₀ source
  · intro π refuted widthBound
    have strategy : DuplicatorStrategy (sourceCNF F) (3*k+5) := (source_eq G v₀).symm ▸ D
    let enc := degreeEncoding F (lengths_positive G v₀ D) (lengths_le G v₀ degree)
    exact local_encoding_no_refutation enc strategy (by omega) π refuted widthBound

end PEqualNP.ResolutionCover.TseitinCover

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity

private def SizeWidthConstant (c : ℝ) : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (F : Set (Clause V))
    (π : List (Clause V)), IsRefutation F π → (∀ C ∈ F, C.card ≤ 3) →
      ∃ ξ : List (Clause V), IsRefutation F ξ ∧ ∀ C ∈ ξ,
        (C.card : ℝ) ≤ 3 + c * Real.sqrt ((Fintype.card V : ℝ) * Real.log (π.length : ℝ))

private theorem positive_size_width : ∃ c : ℝ, 0 < c ∧ SizeWidthConstant c := by
  obtain ⟨c, theorem_⟩ := PEqualNP.ProofComplexity.Helpers.SizeWidth.bsw
  refine ⟨max c 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro V _ _ F π proof width
  obtain ⟨ξ,valid,narrow⟩ := theorem_ V F π 3 proof width
  refine ⟨ξ,valid,fun C hc => ?_⟩
  have first := narrow C hc
  simp only [Nat.cast_ofNat] at first
  exact first.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left c 1) (Real.sqrt_nonneg _)) 3)

private theorem square_le_scaled {x c gap : ℝ}
    (nonnegative : 0 ≤ gap) (radicand : 0 ≤ x) (lower : gap ≤ c * Real.sqrt x) :
    gap^2 ≤ c^2*x := by
  calc
    _ ≤ (c * Real.sqrt x)^2 := pow_le_pow_left₀ nonnegative lower 2
    _ = _ := by rw [mul_pow,Real.sq_sqrt radicand]

/-- A width threshold for a 3-CNF yields an exponential lower bound on refutation length. -/
theorem exp_size_of_no_width :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [DecidableEq V] [Fintype V] (F : Set (Clause V))
        (π : List (Clause V)) (k : Nat), IsRefutation F π → (∀ C ∈ F, C.card ≤ 3) →
        3 ≤ k → 0 < Fintype.card V →
        (∀ ξ : List (Clause V), IsRefutation F ξ → (∀ C ∈ ξ, C.card ≤ k) → False) →
        Real.exp (((k : ℝ)-3)^2 / (c^2 * (Fintype.card V : ℝ))) ≤ (π.length : ℝ) := by
  obtain ⟨c,hc,bsw⟩ := positive_size_width
  refine ⟨c,hc,?_⟩
  intro V _ _ F π k proof width atLeast nPositive impossible
  obtain ⟨ξ,valid,narrow⟩ := bsw V F π proof width
  have tooWide : ¬ ∀ C ∈ ξ, C.card ≤ k := impossible ξ valid
  push Not at tooWide
  obtain ⟨C,inProof,larger⟩ := tooWide
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast atLeast
  have hr : (k : ℝ) ≤ C.card := by exact_mod_cast larger.le
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast nPositive
  have len : 0 < π.length := List.length_pos_of_mem proof.2
  have lenReal : (0 : ℝ) < π.length := by exact_mod_cast len
  have logNonnegative : 0 ≤ Real.log (π.length : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt len)
  have gap : (k : ℝ)-3 ≤ c * Real.sqrt ((Fintype.card V : ℝ) * Real.log (π.length : ℝ)) :=
    by linarith [narrow C inProof]
  have square := square_le_scaled (sub_nonneg.mpr hk) (mul_nonneg hN.le logNonnegative) gap
  have logBound : (((k : ℝ)-3)^2 / (c^2 * (Fintype.card V : ℝ))) ≤ Real.log (π.length : ℝ) := by
    apply (div_le_iff₀ (mul_pos (pow_pos hc _) hN)).mpr
    convert square using 1
    ring
  rw [← Real.exp_log lenReal]
  exact Real.exp_le_exp.mpr logBound

/-- A linear width floor yields an exponential size floor for 3-CNFs of linear variable count. -/
theorem exp_size_of_linear_floor :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [DecidableEq V] [Fintype V] (F : Set (Clause V))
        (π : List (Clause V)) (m d A : Nat),
        IsRefutation F π → (∀ C ∈ F, C.card ≤ 3) → 0 < d → 60*d ≤ m →
        0 < Fintype.card V → Fintype.card V ≤ A*m →
        (∀ w (ξ : List (Clause V)), IsRefutation F ξ →
          (∀ C ∈ ξ, C.card ≤ w) → m ≤ 6*d*(w+2)) →
        Real.exp ((m : ℝ) / (144 * (A : ℝ) * (d : ℝ)^2 * c^2)) ≤ (π.length : ℝ) := by
  obtain ⟨c,hc,bsw⟩ := positive_size_width
  refine ⟨c,hc,?_⟩
  intro V _ _ F π m d A proof width degreePositive large nPositive nBound floor
  obtain ⟨ξ,valid,narrow⟩ := bsw V F π proof width
  let logSize := Real.log (π.length : ℝ)
  let root := Real.sqrt ((Fintype.card V : ℝ) * logSize)
  let w := ⌊3+c*root⌋₊
  have wBound : (w : ℝ) ≤ 3+c*root :=
    Nat.floor_le (add_nonneg (by norm_num) (mul_nonneg hc.le (Real.sqrt_nonneg _)))
  have all : ∀ C ∈ ξ, C.card ≤ w := fun C used => Nat.le_floor (narrow C used)
  have fromFloor : (m : ℝ) ≤ 6 * (d : ℝ) * ((w : ℝ)+2) := by
    exact_mod_cast floor w ξ valid all
  have minimum : (60 : ℝ)*d ≤ m := by exact_mod_cast large
  have mPos : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 60) degreePositive) large)
  have dPos : (0 : ℝ) < d := by exact_mod_cast degreePositive
  have aPos : (0 : ℝ) < A := by
    have : 0 < A := by
      by_contra! nonpositive
      have zero : A = 0 := by omega
      simp [zero] at nBound
      omega
    exact_mod_cast this
  have nPos : (0 : ℝ) < Fintype.card V := by exact_mod_cast nPositive
  have nLe : (Fintype.card V : ℝ) ≤ (A : ℝ) * m := by exact_mod_cast nBound
  have len : 0 < π.length := List.length_pos_of_mem proof.2
  have lenReal : (0 : ℝ) < π.length := by exact_mod_cast len
  have logNonnegative : 0 ≤ logSize :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt len)
  have scaled : (m : ℝ) ≤ 6 * (d : ℝ) * (5+c*root) := by
    apply fromFloor.trans
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) dPos.le)
  have gap : (m : ℝ) ≤ (12*(d : ℝ)*c)*root := by nlinarith [scaled,minimum]
  have square : (m : ℝ)^2 ≤
      (12*(d : ℝ)*c)^2 * ((Fintype.card V : ℝ) * logSize) :=
    square_le_scaled mPos.le (mul_nonneg nPos.le logNonnegative) gap
  let denom := 144 * (A : ℝ) * (d : ℝ)^2 * c^2
  have denomPos : 0 < denom := by dsimp [denom]; positivity
  have cancel : (m : ℝ) ≤ logSize * denom := by
    apply (mul_le_mul_iff_right₀ mPos).mp
    calc
      (m : ℝ)*m = (m : ℝ)^2 := by ring
      _ ≤ _ := square
      _ ≤ (12*(d : ℝ)*c)^2 * ((A : ℝ)*m*logSize) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nLe logNonnegative) (sq_nonneg _)
      _ = (m : ℝ) * (logSize * denom) := by dsimp [denom]; ring
  have logBound : (m : ℝ)/denom ≤ logSize := (div_le_iff₀ denomPos).mpr cancel
  rw [← Real.exp_log lenReal]
  exact Real.exp_le_exp.mpr logBound

end PEqualNP.ResolutionCover

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers
open PEqualNP.ResolutionCover.Expansion
open PEqualNP.ResolutionCover.TseitinCover

variable {m n D : Nat}

/-- A small resolution width would cut a majority component in the source graph. -/
theorem expander_cover_width_floor (G : EdgeGraph m n) (charge : Fin m)
    (hm : 2 ≤ m) (degree : ∀ v, (G.incident v).card ≤ 3)
    (expand : Expands G D) (whole : G.BigComp ∅ charge)
    (w : Nat) (π : List (Clause (BoardRow (formula G charge))))
    (refutation : IsRefutation (degreeCNF (formula G charge)) π)
    (width : ∀ C ∈ π, C.card ≤ w) : m ≤ 6*D*(w+2) := by
  by_contra! narrow
  have resilient (S : Finset (Fin n)) (small : S.card ≤ 3*(w+1)+3) : ∃ v, G.BigComp S v := by
    apply majority_of_expansion expand S
    calc
      2*D*S.card ≤ 2*D*(3*(w+1)+3) := Nat.mul_le_mul_left _ small
      _ = 6*D*(w+2) := by ring
      _ < m := narrow
  exact (tseitin_3matching_width G charge w hm degree resilient whole).2.2.2.2 π refutation width

/-- The ordinary CNF of exact cover on a fixed tripartite board. -/
noncomputable def boardCNF (B : Finset (Fin 3 → Nat)) (demand : Fin 3 × Nat → Prop) :
    Set (Clause {t // t ∈ B}) :=
  coverCNF (fun p => Finset.univ.filter (fun t : {t // t ∈ B} => t.val p.1 = p.2)) demand

/-- A linear-size family of degree-three triple exact-cover formulas has exponential
ordinary resolution refutation length. -/
theorem exponential_3matching_family :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N : Nat, 1920 ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (demand : Fin 3 × Nat → Prop),
        B.card ≤ 2268*N ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ boardCNF B demand, C.card ≤ 3) ∧
        ¬ Satisfiable (boardCNF B demand) ∧
        (∀ w (π : List (Clause {t // t ∈ B})), IsRefutation (boardCNF B demand) π →
          (∀ C ∈ π, C.card ≤ w) → N ≤ 192*(w+2)) ∧
        ∀ π : List (Clause {t // t ∈ B}), IsRefutation (boardCNF B demand) π →
          Real.exp (γ*(N : ℝ)) ≤ (π.length : ℝ) := by
  obtain ⟨c,hc,short⟩ := exp_size_of_linear_floor
  let denominator : ℝ := 144*567*128^2*c^2
  refine ⟨4/denominator,by positivity,?_⟩
  intro N large
  obtain ⟨G,degree,expand⟩ := CubicFamily.exists_expands N (by omega)
  have hm : 2 ≤ 4*N := by omega
  obtain ⟨charge,whole⟩ := majority_of_expansion expand ∅ (by simpa using (show 0 < 4*N by omega))
  have residual (S : Finset (Fin (6*N))) (small : S.card ≤ 3*(0+1)+3) :
      ∃ v, G.BigComp S v := majority_of_expansion expand S (by omega)
  obtain ⟨card,deg,axioms,unsat,_⟩ := tseitin_3matching_width G charge 0 hm degree residual whole
  let F := formula G charge
  have width_floor (w : Nat) (π : List (Clause (BoardRow F)))
      (valid : IsRefutation (degreeCNF F) π) (cap : ∀ C ∈ π, C.card ≤ w) :
      4*N ≤ 6*128*(w+2) :=
    expander_cover_width_floor G charge hm degree expand whole w π valid cap
  have cardBoard : (degreeBoard F).card ≤ 2268*N := by
    change (degreeBoard F).card ≤ _ at card ⊢
    omega
  refine ⟨degreeBoard F,liftedDemand F,cardBoard,deg,axioms,unsat,?_,?_⟩
  · intro w π valid cap
    have width := width_floor w π valid cap
    omega
  · intro π valid
    have bound : Fintype.card (BoardRow F) ≤ 567*(4*N) := by
      rw [Fintype.card_coe]
      omega
    have positive : 0 < Fintype.card (BoardRow F) := by
      by_contra! nonpos
      letI : IsEmpty (BoardRow F) := Fintype.card_eq_zero_iff.mp (by omega)
      have width : ∀ C ∈ π, C.card ≤ 0 := by
        intro C _
        rw [Finset.eq_empty_of_isEmpty C, Finset.card_empty]
      have impossible := width_floor 0 π valid width
      omega
    have size := short (BoardRow F) (degreeCNF F) π (4*N) 128 567 valid axioms
      (by decide) (by omega) positive bound width_floor
    change Real.exp ((4/denominator)*(N : ℝ)) ≤ _
    have exponent : ((4*N : Nat) : ℝ) / denominator = (4/denominator)*(N : ℝ) := by
      push_cast
      ring
    change Real.exp (((4*N : Nat) : ℝ) / denominator) ≤ _ at size
    rwa [exponent] at size

end PEqualNP.ResolutionCover
