import PEqualNP.Outside.L_lib_823

namespace PEqualNP.PaddedClique.DistanceCode

open PEqualNP.Outside.L_lib_823
open scoped BigOperators

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Matrix (n m : ℕ) := Fin m → Bits n

def codeLength (n : ℕ) : ℕ := 8 * (n + 1)

def rowParity {n : ℕ} (a x : Bits n) : Bool :=
  (List.finRange n).foldr (fun j acc => xor (a j && x j) acc) false

def encode {n m : ℕ} (A : Matrix n m) (x : Bits n) : Bits m :=
  fun i => rowParity (A i) x

def distance {m : ℕ} (x y : Bits m) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ y i)).card

def weight {m : ℕ} (x : Bits m) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

private theorem xor_mix (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem foldr_xor_add {I : Type} (L : List I) (a b : I → Bool) :
    L.foldr (fun j acc => xor (xor (a j) (b j)) acc) false =
      xor (L.foldr (fun j acc => xor (a j) acc) false)
        (L.foldr (fun j acc => xor (b j) acc) false) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons, ih]
    exact xor_mix _ _ _ _

theorem rowParity_add_rows {n : ℕ} (a b x : Bits n) :
    rowParity (fun j => xor (a j) (b j)) x = xor (rowParity a x) (rowParity b x) := by
  unfold rowParity
  simp only [Bool.and_xor_distrib_right]
  exact foldr_xor_add _ _ _

theorem rowParity_add_messages {n : ℕ} (a x y : Bits n) :
    rowParity a (fun j => xor (x j) (y j)) = xor (rowParity a x) (rowParity a y) := by
  unfold rowParity
  simp only [Bool.and_xor_distrib_left]
  exact foldr_xor_add _ _ _

private theorem foldr_xor_mask {I : Type} [DecidableEq I] (L : List I)
    (j : I) (b : Bool) (nodup : L.Nodup) :
    L.foldr (fun i acc => xor (if i = j then b else false) acc) false =
      if j ∈ L then b else false := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nodup
    simp only [List.foldr_cons, ih unique]
    by_cases same : i = j
    · subst i
      simp [absent]
    · have reverse : j ≠ i := Ne.symm same
      simp [same, reverse]

private def flipAt {n : ℕ} (j : Fin n) (a : Bits n) : Bits n :=
  fun i => xor (a i) (decide (i = j))

private theorem flipAt_involutive {n : ℕ} (j : Fin n) :
    Function.Involutive (flipAt j) := by
  intro a
  funext i
  change xor (xor (a i) (decide (i = j))) (decide (i = j)) = a i
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem rowParity_single {n : ℕ} (j : Fin n) (x : Bits n) :
    rowParity (fun i => decide (i = j)) x = x j := by
  have mask (i : Fin n) : (decide (i = j) && x i) = if i = j then x j else false := by
    by_cases same : i = j
    · subst i
      simp
    · simp [same]
  unfold rowParity
  simp only [mask]
  simpa only [List.mem_finRange, ite_true] using
    foldr_xor_mask (List.finRange n) j (x j) (List.nodup_finRange n)

private theorem rowParity_flip {n : ℕ} (a x : Bits n) (j : Fin n) (hj : x j = true) :
    rowParity (flipAt j a) x = !(rowParity a x) := by
  unfold flipAt
  rw [rowParity_add_rows, rowParity_single, hj, Bool.xor_true]

theorem distance_encode {n m : ℕ} (A : Matrix n m) (x y : Bits n) :
    distance (encode A x) (encode A y) = weight (encode A (fun j => xor (x j) (y j))) := by
  unfold distance weight
  congr 1
  apply Finset.ext
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change rowParity (A i) x ≠ rowParity (A i) y ↔
    rowParity (A i) (fun j => xor (x j) (y j)) = true
  rw [rowParity_add_messages, Bool.xor_iff_ne]

private def rowMoment {n : ℕ} (a x : Bits n) : ℕ :=
  if rowParity a x = true then 1 else 2

private def moment {n m : ℕ} (A : Matrix n m) (x : Bits n) : ℕ :=
  ∏ i, rowMoment (A i) x

private theorem moment_eq_pow {n m : ℕ} (A : Matrix n m) (x : Bits n) :
    moment A x = 2 ^ (m - weight (encode A x)) := by
  change (∏ i, if encode A x i = true then (1 : ℕ) else 2) = _
  rw [Finset.prod_ite (fun _ => (1 : ℕ)) (fun _ => (2 : ℕ))]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have parts := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => encode A x i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at parts
  unfold weight
  omega

private theorem rowMoment_sum {n : ℕ} (x : Bits n) (nonzero : x ≠ fun _ => false) :
    2 * (∑ a : Bits n, rowMoment a x) = 3 * Fintype.card (Bits n) := by
  classical
  have hit : ∃ j, x j = true := by
    by_contra none
    apply nonzero
    funext j
    cases value : x j with
    | false => rfl
    | true => exact False.elim (none ⟨j, value⟩)
  obtain ⟨j, hj⟩ := hit
  let flip : Bits n ≃ Bits n := Equiv.ofBijective (flipAt j) (flipAt_involutive j).bijective
  have permuted : (∑ a : Bits n, rowMoment (flipAt j a) x) = ∑ a, rowMoment a x :=
    Fintype.sum_equiv flip _ _ (fun _ => rfl)
  have pair (a : Bits n) : rowMoment a x + rowMoment (flipAt j a) x = 3 := by
    unfold rowMoment
    rw [rowParity_flip _ _ _ hj]
    cases rowParity a x <;> decide
  calc
    _ = ∑ a : Bits n, (rowMoment a x + rowMoment (flipAt j a) x) := by
      rw [Finset.sum_add_distrib, permuted]
      omega
    _ = _ := by simp [pair, Nat.mul_comm]

private theorem moment_sum {n m : ℕ} (x : Bits n) (nonzero : x ≠ fun _ => false) :
    2 ^ m * (∑ A : Matrix n m, moment A x) = 3 ^ m * Fintype.card (Matrix n m) := by
  have product : (∑ A : Matrix n m, moment A x) = (∑ a : Bits n, rowMoment a x) ^ m :=
    (Fintype.sum_pow (fun a : Bits n => rowMoment a x) m).symm
  rw [product, ← mul_pow, rowMoment_sum x nonzero, mul_pow]
  simp only [Matrix, Fintype.card_fun, Fintype.card_fin]

theorem exists_weight_code (n : ℕ) :
    ∃ A : Matrix n (codeLength n),
      ∀ x : Bits n, x ≠ (fun _ => false) → 2 * (n + 1) < weight (encode A x) := by
  classical
  let m := codeLength n
  let nonzero : Finset (Bits n) := Finset.univ.filter (fun x => x ≠ fun _ => false)
  let penalty (A : Matrix n m) : ℕ := ∑ x ∈ nonzero, moment A x
  by_contra noCode
  have bad (A : Matrix n m) : ∃ x : Bits n, x ≠ (fun _ => false) ∧
      weight (encode A x) ≤ 2 * (n + 1) := by
    by_contra noBad
    apply noCode
    refine ⟨A, ?_⟩
    intro x hx
    exact Nat.lt_of_not_ge (fun le => noBad ⟨x, hx, le⟩)
  have lower (A : Matrix n m) : (2 : ℕ) ^ (6 * (n + 1)) ≤ penalty A := by
    obtain ⟨x, hx, lowWeight⟩ := bad A
    have member : x ∈ nonzero := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    calc
      _ ≤ moment A x := by
        rw [moment_eq_pow]
        apply Nat.pow_le_pow_right (by decide)
        change 6 * (n + 1) ≤ 8 * (n + 1) - weight (encode A x)
        omega
      _ ≤ penalty A := Finset.single_le_sum (fun _ _ => Nat.zero_le _) member
  have lowerSum : Fintype.card (Matrix n m) * 2 ^ (6 * (n + 1)) ≤
      ∑ A : Matrix n m, penalty A := by
    calc
      _ = ∑ _ : Matrix n m, (2 : ℕ) ^ (6 * (n + 1)) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun A _ => lower A)
  have total : (2 : ℕ) ^ m * (∑ A : Matrix n m, penalty A) =
      nonzero.card * (3 ^ m * Fintype.card (Matrix n m)) := by
    simp only [penalty]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_const_nat
    intro x hx
    exact moment_sum x (Finset.mem_filter.mp hx).2
  have scaled : (2 ^ m * 2 ^ (6 * (n + 1))) * Fintype.card (Matrix n m) ≤
      (nonzero.card * 3 ^ m) * Fintype.card (Matrix n m) := by
    calc
      _ = 2 ^ m * (Fintype.card (Matrix n m) * 2 ^ (6 * (n + 1))) := by ring
      _ ≤ 2 ^ m * (∑ A : Matrix n m, penalty A) := Nat.mul_le_mul_left _ lowerSum
      _ = _ := by rw [total]; ring
  have cardinalPositive : 0 < Fintype.card (Matrix n m) :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ => false⟩
  have cancelled := Nat.le_of_mul_le_mul_right scaled cardinalPositive
  have cardBound : nonzero.card ≤ 2 ^ n := by
    calc
      _ ≤ (Finset.univ : Finset (Bits n)).card := Finset.card_filter_le _ _
      _ = _ := by simp [Bits]
  have powBound : (3 : ℕ) ^ m ≤ 2 ^ (13 * (n + 1)) := by
    dsimp [m, codeLength]
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have strict : nonzero.card * 3 ^ m < 2 ^ m * 2 ^ (6 * (n + 1)) := by
    calc
      _ ≤ 2 ^ n * 2 ^ (13 * (n + 1)) := Nat.mul_le_mul cardBound powBound
      _ = 2 ^ (n + 13 * (n + 1)) := (pow_add _ _ _).symm
      _ < 2 ^ (m + 6 * (n + 1)) := by
        apply Nat.pow_lt_pow_right (by decide)
        dsimp [m, codeLength]
        omega
      _ = _ := by rw [pow_add]
  exact (Nat.not_lt_of_ge cancelled) strict

theorem exists_distance_code (n : ℕ) :
    ∃ A : Matrix n (codeLength n),
      ∀ x y : Bits n, x ≠ y → 2 * (n + 1) < distance (encode A x) (encode A y) := by
  obtain ⟨A, good⟩ := exists_weight_code n
  refine ⟨A, ?_⟩
  intro x y different
  rw [distance_encode]
  apply good
  intro allZero
  apply different
  funext i
  have xi := congrFun allZero i
  change xor (x i) (y i) = false at xi
  by_contra unequal
  have yes := Bool.xor_iff_ne.mpr unequal
  rw [yes] at xi
  contradiction

theorem cb_rowParity {n : ℕ} (a : Bits n) : Cb (Fin n) (5 * n + 1) (rowParity a) := by
  have each (i : Fin n) : Cb (Fin n) 1 (fun x => a i && x i) := by
    cases hit : a i with
    | false => simpa [hit] using (Cb.const (ι := Fin n) false)
    | true => simpa [hit] using (Cb.var i).mono (show 0 ≤ 1 by decide)
  change Cb (Fin n) (5 * n + 1)
    (fun v => (List.finRange n).foldr (fun j acc => xor (a j && v j) acc) false)
  simpa [Nat.mul_comm] using fa_listXor each (List.finRange n)

theorem cmp_encode {n m : ℕ} (A : Matrix n m) : Cmp (Fin n) (Fin m) (m * (5*n+1)) (encode A) := by
  simpa only [Fintype.card_fin] using Cmp.ofBits (F := encode A) (fun i => cb_rowParity (A i))

noncomputable def encodeOn {I : Type} [Fintype I] {m : ℕ}
    (A : Fin m → I → Bool) (x : I → Bool) : Bits m :=
  encode (fun i j => A i ((Fintype.equivFin I).symm j)) (fun j => x ((Fintype.equivFin I).symm j))

theorem cmp_encodeOn {I : Type} [Fintype I] {m : ℕ} (A : Fin m → I → Bool) :
    Cmp I (Fin m) (m * (5 * Fintype.card I + 1)) (encodeOn A) := by
  change Cmp I (Fin m) (m * (5 * Fintype.card I + 1))
    (fun v => encode (fun i j => A i ((Fintype.equivFin I).symm j))
      (fun j => v ((Fintype.equivFin I).symm j)))
  simpa only [zero_add] using
    Cmp.comp (Cmp.wire (Fintype.equivFin I).symm)
      (cmp_encode (fun i j => A i ((Fintype.equivFin I).symm j)))

theorem exists_uniform_encoder_on (I : Type) [Fintype I] :
    ∃ A : Fin (codeLength (Fintype.card I)) → I → Bool,
      Cmp I (Fin (codeLength (Fintype.card I))) (40 * (Fintype.card I + 1)^2) (encodeOn A) ∧
      ∀ x y : I → Bool, x ≠ y → 2 * (Fintype.card I + 1) < distance (encodeOn A x) (encodeOn A y) := by
  let n := Fintype.card I
  let idx := Fintype.equivFin I
  obtain ⟨M, good⟩ := exists_distance_code n
  let A (i : Fin (codeLength n)) (j : I) : Bool := M i (idx j)
  refine ⟨A, (cmp_encodeOn A).mono ?_, ?_⟩
  · calc
      codeLength n * (5*n+1) ≤ codeLength n * (5*(n+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by unfold codeLength; ring
  · intro x y different
    have pullDifferent : (fun j => x (idx.symm j)) ≠ (fun j => y (idx.symm j)) := by
      intro same
      apply different
      funext i
      simpa only [Equiv.symm_apply_apply] using congrFun same (idx i)
    have transport (x : I → Bool) : encodeOn A x = encode M (fun j => x (idx.symm j)) := by
      change encode (fun i j => M i (idx (idx.symm j))) _ = encode M _
      simp only [Equiv.apply_symm_apply]
      rfl
    rw [transport, transport]
    exact good _ _ pullDifferent

end PEqualNP.PaddedClique.DistanceCode
