import Mathlib

namespace LatticeBall

open scoped BigOperators

def Ball (d r : ℕ) := { z : Fin d → ℤ // ∑ i, (z i).natAbs ≤ r }

private theorem replicate_card_sum {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℕ) (s : Finset α) :
    (∑ i ∈ s, Multiset.replicate (v i) i).card = ∑ i ∈ s, v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp [Finset.sum_insert ha, Multiset.card_add, ih]

private theorem replicate_count_sum {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℕ) (s : Finset α) (i : α) :
    (∑ j ∈ s, Multiset.replicate (v j) j).count i =
      ∑ j ∈ s, if j = i then v j else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp [Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate, ih]

def magnitudeWithSlack {d r : ℕ} (z : Ball d r) : Fin (d + 1) → ℕ :=
  Fin.cons (r - ∑ i, (z.val i).natAbs) (fun i => (z.val i).natAbs)

theorem magnitudeWithSlack_sum {d r : ℕ} (z : Ball d r) :
    ∑ i, magnitudeWithSlack z i = r := by
  rw [Fin.sum_univ_succ]
  change (r - ∑ i, (z.val i).natAbs) + (∑ i, (z.val i).natAbs) = r
  exact Nat.sub_add_cancel z.property

/-- Record each magnitude as the multiplicity of its index, using zero
    for the slack coordinate. -/
def magnitudes {d r : ℕ} (z : Ball d r) : Sym (Fin (d + 1)) r :=
  ⟨∑ i, Multiset.replicate (magnitudeWithSlack z i) i, by
    rw [replicate_card_sum, magnitudeWithSlack_sum]⟩

theorem magnitudes_count {d r : ℕ} (z : Ball d r) (i : Fin (d + 1)) :
    (magnitudes z).toMultiset.count i = magnitudeWithSlack z i := by
  change (∑ j, Multiset.replicate (magnitudeWithSlack z j) j).count i = _
  rw [replicate_count_sum]
  simp

def encode {d r : ℕ} (z : Ball d r) : (Fin d → Bool) × Sym (Fin (d + 1)) r :=
  ⟨fun i => decide (z.val i < 0), magnitudes z⟩

theorem encode_injective (d r : ℕ) : Function.Injective (encode (d := d) (r := r)) := by
  intro x y h
  apply Subtype.ext
  funext i
  have sign := congrFun (congrArg Prod.fst h) i
  change decide (x.val i < 0) = decide (y.val i < 0) at sign
  have abs := congrArg (fun s : Sym (Fin (d + 1)) r => s.toMultiset.count i.succ)
    (congrArg Prod.snd h)
  change (magnitudes x).toMultiset.count i.succ = (magnitudes y).toMultiset.count i.succ at abs
  rw [magnitudes_count, magnitudes_count] at abs
  change (x.val i).natAbs = (y.val i).natAbs at abs
  by_cases xneg : x.val i < 0
  · have yneg : y.val i < 0 := decide_eq_true_eq.mp (sign.symm.trans (decide_eq_true xneg))
    exact (Int.natAbs_inj_of_nonpos_of_nonpos xneg.le yneg.le).mp abs
  · have yneg : ¬ y.val i < 0 := of_decide_eq_false (sign.symm.trans (decide_eq_false xneg))
    exact (Int.natAbs_inj_of_nonneg_of_nonneg (le_of_not_gt xneg) (le_of_not_gt yneg)).mp abs

theorem finite_ball (d r : ℕ) : Finite (Ball d r) :=
  Finite.of_injective _ (encode_injective d r)

/-- A sign vector times the weak compositions of the radius. -/
theorem card_ball_choose (d r : ℕ) :
    Nat.card (Ball d r) ≤ 2 ^ d * (d + r).choose r := by
  have h := Nat.card_le_card_of_injective _ (encode_injective d r)
  rw [Nat.card_prod, Sym.natCard_sym_eq_choose] at h
  have e : Nat.card (Fin (d + 1)) + r - 1 = d + r := by simp
  rw [e] at h
  simpa [Nat.card_eq_fintype_card] using h

theorem card_ball_pow (d r : ℕ) : Nat.card (Ball d r) ≤ 2 ^ (r + 2 * d) := by
  calc
    Nat.card (Ball d r) ≤ 2 ^ d * (d + r).choose r := card_ball_choose d r
    _ ≤ 2 ^ d * 2 ^ (d + r) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = 2 ^ (r + 2 * d) := by rw [← pow_add]; congr 1; omega

theorem card_ball_constant_radius (d C : ℕ) :
    Nat.card (Ball d (C * d)) ≤ 2 ^ ((C + 2) * d) := by
  simpa [Nat.add_mul] using card_ball_pow d (C * d)

theorem l1_bound_of_square_sum (d C : ℕ) (z : Fin d → ℤ)
    (bound : ∑ i, (z i).natAbs ^ 2 ≤ C ^ 2 * d) :
    ∑ i, (z i).natAbs ≤ C * d := by
  have cs : (∑ i, (z i).natAbs) ^ 2 ≤ d * ∑ i, (z i).natAbs ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d => (1 : ℕ)) (fun i => (z i).natAbs)
  have upper := cs.trans (Nat.mul_le_mul_left d bound)
  rw [show d * (C ^ 2 * d) = (C * d) ^ 2 by ring] at upper
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp upper

/-- A logarithmic dimension yields an explicit polynomial bound. -/
theorem card_ball_log_dimension (n d C K D : ℕ) (nonzero : n ≠ 0)
    (dimension : d ≤ K * Nat.log 2 n + D) :
    Nat.card (Ball d (C * d)) ≤ 2 ^ ((C + 2) * D) * n ^ ((C + 2) * K) := by
  have factor : (C + 2) * (K * Nat.log 2 n + D) =
      (C + 2) * D + Nat.log 2 n * ((C + 2) * K) := by ring
  calc
    Nat.card (Ball d (C * d)) ≤ 2 ^ ((C + 2) * d) :=
      card_ball_constant_radius d C
    _ ≤ 2 ^ ((C + 2) * (K * Nat.log 2 n + D)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ dimension)
    _ = 2 ^ ((C + 2) * D) * (2 ^ Nat.log 2 n) ^ ((C + 2) * K) := by
      rw [factor, pow_add, pow_mul (2 : ℕ) (Nat.log 2 n) ((C + 2) * K)]
    _ ≤ 2 ^ ((C + 2) * D) * n ^ ((C + 2) * K) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 nonzero) _)

/-- Cardinal bound directly on the integer points of a Euclidean ball. -/
theorem card_square_ball_log_dimension (n d C K D : ℕ) (nonzero : n ≠ 0)
    (dimension : d ≤ K * Nat.log 2 n + D) :
    Nat.card {z : Fin d → ℤ // ∑ i, (z i).natAbs ^ 2 ≤ C ^ 2 * d} ≤
      2 ^ ((C + 2) * D) * n ^ ((C + 2) * K) := by
  let embed : {z : Fin d → ℤ // ∑ i, (z i).natAbs ^ 2 ≤ C ^ 2 * d} → Ball d (C * d) :=
    fun z => ⟨z.val, l1_bound_of_square_sum d C z.val z.property⟩
  have injective : Function.Injective embed := fun a b h =>
    Subtype.ext (congrArg (fun z : Ball d (C * d) => z.val) h)
  let : Finite (Ball d (C * d)) := finite_ball d (C * d)
  exact (Nat.card_le_card_of_injective embed injective).trans
    (card_ball_log_dimension n d C K D nonzero dimension)

end LatticeBall
