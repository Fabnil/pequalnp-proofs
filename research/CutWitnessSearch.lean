import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.CutWitnessSearch

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

abbrev Word (n : ℕ) := Fin n → Bool

/-- Binary value with the most significant bit first. -/
def value : {n : ℕ} → Word n → ℕ
  | 0, _ => 0
  | n + 1, w => (if w 0 then 2 ^ n else 0) + value (Fin.tail w)

@[simp] theorem value_cons {n : ℕ} (b : Bool) (w : Word n) :
    value (Fin.cons b w) = (if b then 2 ^ n else 0) + value w := by
  simp [value]

@[simp] theorem value_zero (n : ℕ) : value (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + value (fun _ : Fin n => false) = 0
    simpa only [Nat.zero_add] using ih

theorem value_lt {n : ℕ} (w : Word n) : value w < 2 ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have tail := ih (Fin.tail w)
    rw [value, Nat.pow_succ, Nat.mul_two]
    split <;> omega

def ofValue : (n : ℕ) → ℕ → Word n
  | 0, _ => Fin.elim0
  | n + 1, j =>
    if 2 ^ n ≤ j then Fin.cons true (ofValue n (j - 2 ^ n))
    else Fin.cons false (ofValue n j)

theorem value_ofValue {n j : ℕ} (inside : j < 2 ^ n) : value (ofValue n j) = j := by
  induction n generalizing j with
  | zero => simp [value] at inside ⊢; omega
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two] at inside
    by_cases high : 2 ^ n ≤ j
    · simp [ofValue, high, ih (by omega : j - 2 ^ n < 2 ^ n), Nat.add_sub_of_le high]
    · simp [ofValue, high, ih (by omega : j < 2 ^ n)]

theorem ofValue_value {n : ℕ} (x : Word n) : ofValue n (value x) = x := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have cover := Fin.cons_self_tail x
    conv_rhs => rw [← cover]
    have small := value_lt (Fin.tail x)
    rw [value]
    cases x 0 with
    | false => simp [ofValue, Nat.not_le_of_lt small, ih (Fin.tail x)]
    | true => simp [ofValue, ih (Fin.tail x)]

/-- Each call reads the midpoint, keeps the corresponding half, and fixes one bit.
The two constant values are parameters so the circuit compiler can share their wires. -/
def descend : {n : ℕ} → Bool → Bool → (Word n → Bool) → Word n
  | 0, _, _, _ => Fin.elim0
  | _n + 1, zero, one, query =>
    let b := query (Fin.cons one fun _ => zero)
    Fin.cons b (descend zero one (fun w => query (Fin.cons b w)))

/-- Bisection finds a descending edge even when the intervening labels oscillate. -/
theorem descend_adjacent_drop (n : ℕ) (label : ℕ → Bool)
    (start : label 0 = true) (finish : label (2 ^ n) = false) :
    let i := value (descend false true (fun w : Word n => label (value w)))
    label i = true ∧ label (i + 1) = false := by
  induction n generalizing label with
  | zero => simpa [value] using And.intro start finish
  | succ n ih =>
    cases middle : label (2 ^ n) with
    | false =>
      simpa [descend, middle] using ih label start middle
    | true =>
      have next := ih (fun i => label (2 ^ n + i)) (by simpa using middle)
        (by simpa [Nat.pow_succ, Nat.mul_two] using finish)
      simpa [descend, middle, Nat.add_assoc] using next

/-- If only one transition can lower the cut label, the entire scan computes
comparison with that transition's index. -/
theorem unique_drop_threshold (label : ℕ → Bool) (steps target : ℕ)
    (start : label 0 = true) (finish : label steps = false)
    (onlyDrop : ∀ i < steps, label i = true → label (i + 1) = false → i = target)
    {j : ℕ} (inside : j ≤ steps) : label j = decide (j ≤ target) := by
  by_cases early : j ≤ target
  · rw [decide_eq_true early]
    induction j with
    | zero => exact start
    | succ i ih =>
      cases next : label (i + 1) with
      | true => rfl
      | false =>
        have atTarget := onlyDrop i (by omega) (ih (by omega) (by omega)) next
        omega
  · rw [decide_eq_false early]
    cases labelAt : label j with
    | false => rfl
    | true =>
      have stayTrue (suffix : ℕ) (within : j + suffix ≤ steps) :
          label (j + suffix) = true := by
        induction suffix with
        | zero => simpa using labelAt
        | succ d ih =>
          have previous := ih (by omega)
          have eq : j + (d + 1) = (j + d) + 1 := rfl
          rw [eq]
          cases next : label (j + d + 1) with
          | true => rfl
          | false =>
            have atTarget := onlyDrop (j + d) (by omega) previous next
            omega
      have finalTrue := stayTrue (steps - j) (by omega)
      have last : j + (steps - j) = steps := by omega
      rw [last, finish] at finalTrue
      contradiction

/-- Pin the data ports and use the remaining address ports for the bisection word. -/
def search {n p : ℕ} {κ : Type} (query : (κ → Bool) → Bool)
    (wiring : κ → (Fin n ⊕ Bool) ⊕ Fin p) (x : Word n) : Word p :=
  descend false true (fun w => query (Sum.elim (Sum.elim x id) w ∘ wiring))

theorem search_accepts {n p : ℕ} {κ : Type} (query : (κ → Bool) → Bool)
    (wiring : κ → (Fin n ⊕ Bool) ⊕ Fin p) (x : Word n) (label : ℕ → Bool)
    (validAddress : ∀ w : Word p, query (Sum.elim (Sum.elim x id) w ∘ wiring) = label (value w))
    (start : label 0 = true) (finish : label (2 ^ p) = false)
    (V : Word n → Word p → Bool)
    (witnessAtDrop : ∀ w : Word p, label (value w) = true →
      label (value w + 1) = false → V x w = true) : V x (search query wiring x) = true := by
  have same : (fun w => query (Sum.elim (Sum.elim x id) w ∘ wiring)) =
      (fun w => label (value w)) := funext validAddress
  rw [search, same]
  have drop := descend_adjacent_drop p label start finish
  exact witnessAtDrop _ drop.1 drop.2

/-- The bisection network uses one copy of the query per output bit. Previously
computed output bits and the supplied constant wires are reused as input wires. -/
theorem cmp_descend {ι κ : Type} {p g : ℕ} {query : (κ → Bool) → Bool}
    (compiled : Cb κ g query) (wiring : κ → ι ⊕ Fin p) (zero one : ι) :
    Cmp ι (Fin p) (p * g) (fun x =>
      descend (x zero) (x one) (fun w => query (Sum.elim x w ∘ wiring))) := by
  induction p generalizing ι with
  | zero =>
    simpa [Nat.zero_mul] using
      (Cmp.wire (ι := ι) (κ := Fin 0) Fin.elim0).congr fun _ i => i.elim0
  | succ p ih =>
    let mid : κ → ι := Sum.elim id (Fin.cases one fun _ => zero) ∘ wiring
    let tail : κ → (ι ⊕ Unit) ⊕ Fin p :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.cases (Sum.inl (Sum.inr ())) Sum.inr) ∘ wiring
    let out : Fin (p + 1) → (ι ⊕ Unit) ⊕ Fin p :=
      Fin.cases (Sum.inl (Sum.inr ())) Sum.inr
    have first := Cmp.sel mid compiled
    have rest := ih tail (Sum.inl zero) (Sum.inl one)
    have network := Cmp.comp (Cmp.comp first.keep rest.keep) (Cmp.wire out)
    have size : g + p * g + 0 = (p + 1) * g := by
      rw [Nat.succ_mul]; omega
    rw [size] at network
    refine network.congr fun x j => ?_
    let q : Word (p + 1) → Bool := fun w => query (Sum.elim x w ∘ wiring)
    let b := query (fun k => x (mid k))
    have head : b = q (Fin.cons (x one) fun _ => x zero) := by
      apply congrArg query
      funext k
      cases hk : wiring k with
      | inl i => simp [mid, hk]
      | inr i =>
        revert hk
        refine Fin.cases ?_ (fun l => ?_) i <;> intro hk <;> simp [mid, hk]
    have wires (w : Word p) : query (Sum.elim (Sum.elim x fun _ : Unit => b) w ∘ tail) =
        q (Fin.cons b w) := by
      apply congrArg query
      funext k
      cases hk : wiring k with
      | inl i => simp [tail, hk]
      | inr i =>
        revert hk
        refine Fin.cases ?_ (fun l => ?_) i <;> intro hk <;> simp [tail, hk]
    change Sum.elim (Sum.elim x fun _ : Unit => b)
      (descend (x zero) (x one)
        (fun w => query (Sum.elim (Sum.elim x fun _ : Unit => b) w ∘ tail))) (out j) =
      descend (x zero) (x one) q j
    rw [show (fun w => query (Sum.elim (Sum.elim x fun _ : Unit => b) w ∘ tail)) =
      (fun w => q (Fin.cons b w)) from funext wires]
    rw [descend, ← head]
    refine Fin.cases ?_ (fun l => ?_) j <;> simp [out]

/-- The witness selector costs at most (p g+2) gates, two of them shared constants. -/
theorem cmp_search {n p g : ℕ} {κ : Type} {query : (κ → Bool) → Bool}
    (compiled : Cb κ g query) (wiring : κ → (Fin n ⊕ Bool) ⊕ Fin p) :
    Cmp (Fin n) (Fin p) (p * g + 2) (search query wiring) := by
  have constants : Cmp (Fin n) Bool 2 (fun _ b => b) := by
    simpa only [Fintype.card_bool, Nat.mul_one] using
      Cmp.ofBits (ι := Fin n) (fun b : Bool => Cb.const b)
  rw [Nat.add_comm (p * g)]
  apply (Cmp.comp constants.keep (cmp_descend compiled wiring (Sum.inr false) (Sum.inr true))).congr
  intro x i
  rfl

/-- Include the value at the entrance to the scan with the same two constants. -/
theorem cmp_search_probe {n p g : ℕ} {κ : Type} {query : (κ → Bool) → Bool}
    (compiled : Cb κ g query) (wiring : κ → (Fin n ⊕ Bool) ⊕ Fin p) :
    Cmp (Fin n) (Fin p ⊕ Unit) ((p + 1) * g + 2) (fun x =>
      Sum.elim (search query wiring x)
        (fun _ => query (Sum.elim (Sum.elim x id) (fun _ => false) ∘ wiring))) := by
  have constants : Cmp (Fin n) Bool 2 (fun _ b => b) := by
    simpa only [Fintype.card_bool, Nat.mul_one] using
      Cmp.ofBits (ι := Fin n) (fun b : Bool => Cb.const b)
  let entrance := Sum.elim id (fun _ : Fin p => Sum.inr false) ∘ wiring
  have built := Cmp.comp constants.keep
    (Cmp.pair (cmp_descend compiled wiring (Sum.inr false) (Sum.inr true))
      (Cmp.sel entrance compiled))
  have size : 2 + (p * g + g) = (p + 1) * g + 2 := by rw [Nat.succ_mul]; omega
  rw [size] at built
  apply built.congr
  intro x i
  cases i with
  | inl k => rfl
  | inr k =>
    apply congrArg query
    funext j
    cases eq : wiring j with
    | inl i =>
      simp [entrance, eq]
      rfl
    | inr i => simp [entrance, eq]

end PEqualNP.ResolutionCover.SliceComparator.CutWitnessSearch
