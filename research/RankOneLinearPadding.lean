import RankOnePaddingCore
import RankOneHadamard

namespace PEqualNP.Research.RankOneLinearPadding

open scoped BigOperators
open RankOnePadding
open RankOneHadamard (exists_calibrated_pad)

private theorem power_two_window (b : ℕ) (hb : 1 < b) :
    ∃ k : ℕ, b ≤ 2^k ∧ 2^k < 2*b := by
  have easy (i : ℕ) : i ≤ 2^i := by
    induction i with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have h : 0 < (2 : ℕ)^j := by positivity
      omega
  have hex : ∃ k : ℕ, b ≤ 2^k := ⟨b, easy b⟩
  have spec := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he, pow_zero] at spec
    omega
  | succ j =>
    have prior : 2^j < b := by
      by_contra no
      have lower := Nat.find_min' hex (show b ≤ 2^j by omega)
      omega
    rw [he] at spec
    exact ⟨j+1, spec, by rw [pow_succ]; omega⟩

private theorem exists_optimalScore {α β : Type*} [Fintype α] [Fintype β]
    (A : α → β → ℤ) : ∃ a : ℤ, optimalScore A a := by
  classical
  let values := (Finset.univ : Finset (Finset α × Finset β)).image (fun t => score A t.1 t.2)
  have nonempty : values.Nonempty :=
    ⟨_, Finset.mem_image.mpr ⟨(∅, ∅), Finset.mem_univ _, rfl⟩⟩
  refine ⟨values.max' nonempty, ?_, ?_⟩
  · intro X Y
    exact Finset.le_max' values _ (Finset.mem_image.mpr ⟨(X, Y), Finset.mem_univ _, rfl⟩)
  · obtain ⟨⟨X, Y⟩, _, h⟩ := Finset.mem_image.mp (Finset.max'_mem values nonempty)
    exact ⟨X, Y, h⟩

private theorem optimalDistance_unique {α β : Type*} [Fintype α] [Fintype β]
    {A : α → β → Bool} {x y : ℤ}
    (hx : optimalDistance A x) (hy : optimalDistance A y) : x = y := by
  obtain ⟨X, Y, hX⟩ := hx.2
  obtain ⟨U, V, hU⟩ := hy.2
  exact le_antisymm (hU ▸ hx.1 U V) (hX ▸ hy.1 X Y)

private theorem rectangle_map {α β : Type*} (e : α ≃ β)
    (S T : Finset α) (i j : α) :
    rectangle (S.map e.toEmbedding) (T.map e.toEmbedding) (e i) (e j) =
      rectangle S T i j := by
  classical
  simp [rectangle]

private theorem distance_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : β → β → Bool) (S T : Finset α) :
    distance (fun i j => A (e i) (e j)) (rectangle S T) =
      distance A (rectangle (S.map e.toEmbedding) (T.map e.toEmbedding)) := by
  classical
  unfold distance
  simp_rw [← rectangle_map e S T]
  have row (i : α) :
      (∑ j, if A (e i) (e j) =
        rectangle (S.map e.toEmbedding) (T.map e.toEmbedding) (e i) (e j)
        then (0 : ℤ) else 1) =
      ∑ j, if A (e i) j =
        rectangle (S.map e.toEmbedding) (T.map e.toEmbedding) (e i) j
        then (0 : ℤ) else 1 :=
    Equiv.sum_comp e (fun j => if A (e i) j =
      rectangle (S.map e.toEmbedding) (T.map e.toEmbedding) (e i) j
      then (0 : ℤ) else 1)
  simp_rw [row]
  exact Equiv.sum_comp e (fun i => ∑ j, if A i j =
    rectangle (S.map e.toEmbedding) (T.map e.toEmbedding) i j
    then (0 : ℤ) else 1)

private theorem optimalDistance_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : β → β → Bool) (v : ℤ) (h : optimalDistance A v) :
    optimalDistance (fun i j => A (e i) (e j)) v := by
  classical
  constructor
  · intro X Y
    exact (distance_reindex e A X Y).symm ▸ h.1 _ _
  · obtain ⟨X, Y, hXY⟩ := h.2
    refine ⟨X.map e.symm.toEmbedding, Y.map e.symm.toEmbedding, ?_⟩
    rw [distance_reindex]
    have cancel (S : Finset β) : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
      ext i
      simp
    rw [cancel, cancel, hXY]

private theorem signed_value (b : Bool) :
    sign b = if b then (1 : ℤ) else -1 := by cases b <;> decide

set_option maxRecDepth 8192 in
/-- Exact rank-one distance padding on explicit Boolean outer-product
supports. The output order is a power of two and is less than 40m+8192. -/
theorem linear_padding_exact_gap (m d : ℕ) (A : Fin m → Fin m → Bool)
    (budget : d ≤ m^2) :
    ∃ k : ℕ, ∃ B : Fin (2^k) → Fin (2^k) → Bool,
      8 ≤ 2^k ∧ (2^k : ℕ) < 40*m + 8192 ∧
      ∀ value : ℤ, optimalDistance A value →
        optimalDistance B (((2^k)*(2^k-1)/4 : ℕ) + value - (d : ℤ)) := by
  classical
  let a := 2*m + 512
  let L := a+a
  let M := m+L
  have big : 1 < 4*M := by dsimp [M, L, a]; omega
  obtain ⟨k, lower, upper⟩ := power_two_window (4*M) big
  let N : ℕ := 2^k
  let p := N - M
  let D := N * (N-1) / 4
  have hLow : 4*M ≤ N := lower
  have hUp : N < 8*M := calc
    _ < 2*(4*M) := upper
    _ = _ := by ring
  have hDlow : M^2 ≤ D := by
    apply (Nat.le_div_iff_mul_le (show 0 < (4 : ℕ) by decide)).mpr
    have enough : M ≤ N-1 := by omega
    calc
      M^2 * 4 = (4*M)*M := by ring
      _ ≤ N*(N-1) := Nat.mul_le_mul hLow enough
  have hDhigh : 2*D ≤ p*p := by
    have hFour : 4*D ≤ N*N := calc
      4*D = D*4 := by ac_rfl
      _ ≤ N*(N-1) := Nat.div_mul_le_self _ _
      _ ≤ N*N := Nat.mul_le_mul_left _ (by omega)
    have hProd : (3*N)*(3*N) ≤ (4*p)*(4*p) := by
      have h : 3*N ≤ 4*p := by dsimp [p]; omega
      exact Nat.mul_le_mul h h
    nlinarith only [hFour, hProd]
  have nSmall : N ≤ 10*L := by dsimp [M, L, a] at hUp ⊢; omega
  have scale : N^3 ≤ L^4 := calc
    _ ≤ (10*L)^3 := Nat.pow_le_pow_left nSmall _
    _ = 1000*L^3 := by ring
    _ ≤ _ := by
      rw [show L^4 = L * L^3 by ring]
      have sufficient : 1000 ≤ L := by dsimp [L, a]; omega
      exact Nat.mul_le_mul_right (L^3) sufficient
  have pd : m*L+d ≤ D := calc
    _ ≤ m*L + m^2 := by omega
    _ = (m+L)*m := by ring
    _ ≤ (m+L)*(m+L) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ D := by simpa [M, pow_two] using hDlow
  let target := D - m*L - d
  have cap : 2*target ≤ p*p := by
    dsimp [target]
    omega
  obtain ⟨P, pWeight, pBound⟩ := exists_calibrated_pad k p target L
    (by change p ≤ N; dsimp [p]; omega) cap scale
  let Anchor := Fin a ⊕ Fin a
  let s : Anchor → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have anchorCard : Fintype.card Anchor = L := by simp [Anchor, L]
  have balance : (∑ i, sign (s i)) = 0 := by
    simp [s, Anchor, Fintype.sum_sum_type, sign, bit]
    ring
  have calibrated : weight P = (D : ℤ) - (Fintype.card (Fin m) : ℤ) * Fintype.card Anchor - (d : ℤ) := by
    rw [anchorCard]
    have hp : weight P = (target : ℤ) := pWeight
    rw [hp]
    dsimp [target]
    have hd' : d ≤ D-m*L := by omega
    have hml : m*L ≤ D := by omega
    rw [Nat.cast_sub hd', Nat.cast_sub hml]
    simp
  obtain ⟨aScore, hA⟩ := exists_optimalScore (fun i j => sign (A i j))
  obtain ⟨pScore, hP⟩ := exists_optimalScore (fun i j => sign (P i j))
  have pSmall : pScore ≤ (Fintype.card Anchor : ℤ)^2 := by
    obtain ⟨U, V, exactScore⟩ := hP.2
    rw [← exactScore, anchorCard]
    simpa only [score, signed_value] using pBound U V
  let C := diagonalBinary (anchorBinary A s) P
  have outGap : optimalDistance C (D + (weight A-aScore) - (d : ℤ)) :=
    exact_gap_of_calibration A s P D d aScore pScore
      (by rw [anchorCard, Fintype.card_fin]; dsimp [L, a]; omega) balance hA hP pSmall calibrated
  let Gamma := (Fin m ⊕ Anchor) ⊕ Fin p
  have outCard : Fintype.card Gamma = N := by
    simp only [Gamma, Fintype.card_sum, Fintype.card_fin, anchorCard]
    dsimp [p, M] at *
    omega
  let e : Fin N ≃ Gamma := Fintype.equivOfCardEq (by simpa using outCard.symm)
  let B (i j : Fin N) := C (e i) (e j)
  refine ⟨k, B, ?_, ?_, ?_⟩
  · change 8 ≤ N
    dsimp [M, L, a] at hLow
    omega
  · change N < 40*m+8192
    calc
      N < 8*M := hUp
      _ = 40*m+8192 := by dsimp [M, L, a]; ring
  · intro value hvalue
    have h := optimalDistance_unique hvalue (optimalDistance_of_score A aScore hA)
    rw [h]
    exact optimalDistance_reindex e C _ outGap

end PEqualNP.Research.RankOneLinearPadding
