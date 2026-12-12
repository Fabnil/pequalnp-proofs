import SparseWordAddresses

namespace GreedyCircuitAddress

open SparseWordAddresses

inductive Kind where
  | andGate
  | orGate
  | notGate

def fires : Kind → ℕ → Bool
  | .andGate, d => decide (d = 2)
  | .orGate, d => decide (0 < d)
  | .notGate, d => decide (d = 1)

def highWeight : Kind → ℕ → ℕ → ℕ
  | .notGate, a, _ => 2 * a
  | _, a, s => 2 * a - s

def lowWeight : Kind → ℕ → ℕ → ℕ
  | .andGate, a, _ => a
  | _, a, s => a - s

def subtractIfPossible (weight value : ℕ) : ℕ :=
  if weight ≤ value then value - weight else value

def greedy : List ℕ → ℕ → ℕ
  | [], t => t
  | d :: ds, t => greedy ds (subtractIfPossible d t)

theorem greedy_gate (kind : Kind) (a s r d : ℕ) (hd : d ≤ 2) (h : r + 2 * s < a) :
    greedy [highWeight kind a s, lowWeight kind a s] (d * a + r) =
      r + (if fires kind d then s else 0) := by
  interval_cases d <;> cases kind <;>
    simp only [greedy, highWeight, lowWeight, fires, ite_true, ite_false,
      Bool.false_eq_true, decide_true, decide_false, of_decide_eq_true,
      Nat.reduceEqDiff, Nat.reduceLT, Nat.zero_mul, Nat.one_mul] <;>
    unfold subtractIfPossible <;> split <;> split <;> omega

theorem weight_separation (kind : Kind) (a s tail : ℕ) (h : tail + s + 1 ≤ a) :
    tail + 1 ≤ lowWeight kind a s ∧
      lowWeight kind a s + tail + 1 ≤ highWeight kind a s := by
  cases kind <;> simp only [highWeight, lowWeight] <;> omega

theorem weight_sum_le (kind : Kind) (a s : ℕ) :
    highWeight kind a s + lowWeight kind a s ≤ 3 * a := by
  cases kind <;> simp only [highWeight, lowWeight] <;> omega

def place (i : ℕ) : ℕ := 16 ^ i

def placeSum (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, place j

theorem placeSum_eq (i : ℕ) : 15 * placeSum i + 1 = place i := by
  induction i with
  | zero => simp [place, placeSum]
  | succ n ih =>
    change 15 * (∑ j ∈ Finset.range (n + 1), place j) + 1 = 16 ^ (n + 1)
    rw [Finset.sum_range_succ, pow_succ]
    change 15 * (placeSum n + place n) + 1 = place n * 16
    omega

theorem placeSum_pos (i : ℕ) : 0 < placeSum (i + 1) := by
  unfold placeSum
  have h : place 0 ≤ ∑ j ∈ Finset.range (i + 1), place j :=
    Finset.single_le_sum (f := place) (fun _ _ => Nat.zero_le _) (by simp)
  have h0 : place 0 = 1 := by simp [place]
  omega

def encode (d : ℕ → ℕ) (length : ℕ) : ℕ :=
  ∑ j ∈ Finset.range length, d j * place j

theorem encode_le (d : ℕ → ℕ) (length : ℕ) (h : ∀ j < length, d j ≤ 2) :
    encode d length ≤ 2 * placeSum length := by
  unfold encode placeSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_right _ (h j (Finset.mem_range.mp hj))

theorem encode_succ (d : ℕ → ℕ) (i : ℕ) :
    encode d (i + 1) = encode d i + d i * place i := by
  unfold encode
  exact Finset.sum_range_succ _ _

/-- Distinct bounded register settings have distinct projected addresses. -/
theorem encode_injective {a b : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j < n, a j ≤ 2) (hb : ∀ j < n, b j ≤ 2)
    (h : encode a n = encode b n) :
    ∀ j < n, a j = b j := by
  induction n with
  | zero =>
    intro j hj
    omega
  | succ n ih =>
    have ha' (j) (hj : j < n) := ha j (by omega)
    have hb' (j) (hj : j < n) := hb j (by omega)
    have hal : encode a n < place n := by
      have hle := encode_le a n ha'
      have hsum := placeSum_eq n
      omega
    have hbl : encode b n < place n := by
      have hle := encode_le b n hb'
      have hsum := placeSum_eq n
      omega
    rw [encode_succ, encode_succ] at h
    have hleft := congrArg (fun t : ℕ => t % place n) h
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hal, Nat.mod_eq_of_lt hbl] at hleft
    have hlast : a n = b n := by
      apply Nat.eq_of_mul_eq_mul_right (by simp [place] : 0 < place n)
      omega
    intro j hj
    by_cases he : j = n
    · simpa [he] using hlast
    · exact ih ha' hb' hleft j (by omega)

structure Network where
  kind : ℕ → Kind
  wires : ℕ → ℕ → ℕ
  twoInputs : ∀ i j, wires i j ≤ 2

def signal (network : Network) (i : ℕ) : ℕ := encode (network.wires i) i

theorem signal_le (network : Network) (i : ℕ) : signal network i ≤ 2 * placeSum i :=
  encode_le _ _ (fun j _ => network.twoInputs i j)

def schedule (network : Network) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    highWeight (network.kind (n + 1)) (place (n + 1)) (signal network (n + 1)) ::
    lowWeight (network.kind (n + 1)) (place (n + 1)) (signal network (n + 1)) ::
    schedule network n

theorem schedule_sum_le (network : Network) (n : ℕ) :
    (schedule network n).sum ≤ 3 * placeSum (n + 1) := by
  induction n with
  | zero => simp [schedule]
  | succ k ih =>
    have hi := weight_sum_le (network.kind (k + 1)) (place (k + 1)) (signal network (k + 1))
    have hsum : placeSum (k + 1 + 1) = placeSum (k + 1) + place (k + 1) := by
      unfold placeSum
      exact Finset.sum_range_succ _ _
    simp only [schedule, List.sum_cons]
    rw [hsum]
    omega

theorem schedule_separated (network : Network) (n : ℕ) : Separated (schedule network n) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    have hsum := schedule_sum_le network k
    have hs := signal_le network (k + 1)
    have hplace := placeSum_eq (k + 1)
    have h := weight_separation (network.kind (k + 1)) (place (k + 1))
      (signal network (k + 1)) (schedule network k).sum (by omega)
    exact ⟨by simp only [List.sum_cons]; omega, h.1, ih⟩

def advance (network : Network) (i : ℕ) (counts : ℕ → ℕ) (j : ℕ) : ℕ :=
  counts j + (if fires (network.kind i) (counts i) then network.wires i j else 0)

theorem encode_advance (network : Network) (i : ℕ) (counts : ℕ → ℕ) :
    encode (advance network i counts) i =
      encode counts i + (if fires (network.kind i) (counts i) then signal network i else 0) := by
  simp only [encode, advance, signal]
  split <;> simp [Nat.add_mul, Finset.sum_add_distrib, *]

def capacity (network : Network) (n : ℕ) (counts : ℕ → ℕ) : Prop :=
  ∀ j ≤ n, counts j + (∑ k ∈ Finset.range (n + 1), network.wires k j) ≤ 2

theorem capacity_advance (network : Network) (n : ℕ) (counts : ℕ → ℕ)
    (hc : capacity network (n + 1) counts) :
    capacity network n (advance network (n + 1) counts) := by
  intro j hj
  have h := hc j (by omega)
  rw [Finset.sum_range_succ] at h
  unfold advance
  split <;> omega

def terminal (network : Network) : ℕ → (ℕ → ℕ) → ℕ
  | 0, c => c 0
  | n + 1, c => terminal network n (advance network (n + 1) c)

theorem greedy_simulates (network : Network) (n : ℕ) (counts : ℕ → ℕ)
    (hc : capacity network n counts) :
    greedy (schedule network n) (encode counts (n + 1)) = terminal network n counts := by
  induction n generalizing counts with
  | zero => simp [schedule, greedy, encode, place, terminal]
  | succ k ih =>
    have ha : encode counts (k + 1) ≤ 2 * placeSum (k + 1) := by
      apply encode_le
      intro j hj
      have h := hc j (by omega)
      omega
    have hd : counts (k + 1) ≤ 2 := (Nat.le_add_right ..).trans (hc (k + 1) (by omega))
    have hs := signal_le network (k + 1)
    have hplace := placeSum_eq (k + 1)
    have hg := greedy_gate (network.kind (k + 1)) (place (k + 1))
      (signal network (k + 1)) (encode counts (k + 1)) (counts (k + 1)) hd (by omega)
    rw [encode_succ, add_comm (encode counts (k + 1))]
    change greedy (schedule network k)
      (greedy [highWeight (network.kind (k + 1)) (place (k + 1)) (signal network (k + 1)),
               lowWeight (network.kind (k + 1)) (place (k + 1)) (signal network (k + 1))]
        (counts (k + 1) * place (k + 1) + encode counts (k + 1))) = _
    rw [hg, ← encode_advance network (k + 1) counts]
    exact ih _ (capacity_advance network k counts hc)


theorem subsetSum_le (ds : List ℕ) (t : ℕ) (ht : SubsetSum ds t) : t ≤ ds.sum := by
  induction ds generalizing t with
  | nil => simpa [SubsetSum] using ht
  | cons d ds ih =>
    rcases ht with h | ⟨j, rfl, h⟩
    · simp only [List.sum_cons]
      exact (ih t h).trans (Nat.le_add_left _ _)
    · simp only [List.sum_cons]
      exact Nat.add_le_add_left (ih j h) d

theorem greedy_zero_iff (ds : List ℕ) (sep : Separated ds) (t : ℕ) :
    greedy ds t = 0 ↔ SubsetSum ds t := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨bound, tail⟩ := sep
    simp only [greedy, SubsetSum, subtractIfPossible]
    rw [ih tail]
    split
    · rename_i hdt
      constructor
      · intro h
        exact Or.inr ⟨t - d, by omega, h⟩
      · rintro (h | ⟨j, rfl, h⟩)
        · exact False.elim (by have hle := subsetSum_le ds t h; omega)
        · simpa using h
    · rename_i hdt
      constructor
      · exact Or.inl
      · rintro (h | ⟨j, hj, _⟩)
        · exact h
        · omega

def padWeight (network : Network) (n : ℕ) : ℕ :=
  place (n + 1) - 1 - (schedule network n).sum

def paddedSchedule (network : Network) (n : ℕ) : List ℕ :=
  padWeight network n :: schedule network n

theorem padWeight_ge (network : Network) (n : ℕ) :
    12 * placeSum (n + 1) ≤ padWeight network n := by
  unfold padWeight
  have heq := placeSum_eq (n + 1)
  have hle := schedule_sum_le network n
  omega

theorem paddedSchedule_separated (network : Network) (n : ℕ) :
    Separated (paddedSchedule network n) := by
  refine ⟨?_, schedule_separated network n⟩
  have hpos := placeSum_pos n
  have hle := schedule_sum_le network n
  have hpad := padWeight_ge network n
  omega

theorem paddedSchedule_sum_add_one (network : Network) (n : ℕ) :
    (paddedSchedule network n).sum + 1 = place (n + 1) := by
  unfold paddedSchedule padWeight
  simp only [List.sum_cons]
  have heq := placeSum_eq (n + 1)
  have hle := schedule_sum_le network n
  omega

def addressWord (network : Network) (n : ℕ) : List Bool :=
  sparseWord (paddedSchedule network n)

theorem addressWord_length (network : Network) (n : ℕ) :
    (addressWord network n).length = place (n + 1) := by
  unfold addressWord
  rw [sparseWord_length _ (paddedSchedule_separated network n), paddedSchedule_sum_add_one]

theorem addressWord_ends (network : Network) (n : ℕ) :
    ∃ rest, addressWord network n = true :: rest ∧ finalBit true rest = true :=
  sparseWord_ends (paddedSchedule network n)

theorem address_lt_pad (network : Network) (n : ℕ) (counts : ℕ → ℕ)
    (hc : capacity network n counts) :
    encode counts (n + 1) < padWeight network n := by
  have hpos := placeSum_pos n
  have hpad := padWeight_ge network n
  have henc := encode_le counts (n + 1) (by
    intro j hj
    have h := hc j (by omega)
    omega)
  omega

theorem address_word_iff_terminal_zero (network : Network) (n : ℕ) (counts : ℕ → ℕ)
    (hc : capacity network n counts) :
    (addressWord network n)[encode counts (n + 1)]? = some true ↔ terminal network n counts = 0 := by
  unfold addressWord
  rw [sparseWord_ones _ (paddedSchedule_separated network n), ← greedy_zero_iff _ (paddedSchedule_separated network n)]
  unfold paddedSchedule greedy subtractIfPossible
  have h := not_le.mpr (address_lt_pad network n counts hc)
  simp only [h, ite_false]
  rw [greedy_simulates network n counts hc]

theorem encode_projection (counts : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, counts i ≤ 1) :
    encode counts n = ∑ i ∈ Finset.range n, if counts i = 1 then 2 ^ (4 * i) else 0 := by
  unfold encode
  apply Finset.sum_congr rfl
  intro i hi
  have hp : place i = 2 ^ (4 * i) := by
    unfold place
    rw [pow_mul]
    norm_num
  have hle := h i (Finset.mem_range.mp hi)
  interval_cases hcase : counts i <;> simp [hp]


/-- Any grammar for the padded word has the circuit's register output
as a forced cut label. The grammar and the transition sequence do not
depend on the initial register contents. -/
theorem compiled_register_address {k : ℕ} (G : Grammar BitRule k) (i : Fin k)
    (network : Network) (n : ℕ)
    (value : let w := G.eval bitRule i; w.first :: w.rest = addressWord network n) :
    let g := (compile G).eval edgesRule i
    (∀ f ∈ g, Monotone f) ∧ g.length + 1 = place (n + 1) ∧ run g 1 = 1 ∧
      (∀ j < g.length, ∀ k > 0, rank (run ((g.drop j).take k)) = 2) ∧
      ∀ C : ℕ → State → Prop, Coherent C 0 g → C 0 1 → ¬ C g.length 2 →
        ∀ counts, capacity network n counts →
          (C (encode counts (n + 1)) 1 ↔ terminal network n counts = 0) := by
  dsimp only
  let ds := paddedSchedule network n
  have sep : Separated ds := paddedSchedule_separated network n
  obtain ⟨ordered, length, safe, ranks, forced⟩ :=
    compiled_subset_sums G i ds sep value
  refine ⟨ordered, ?_, safe, ?_, ?_⟩
  · rw [length]
    exact paddedSchedule_sum_add_one network n
  · intro j hj k hk
    exact ranks j (length ▸ hj) k hk
  · intro C closed start finish counts hc
    have hend : ¬ C ds.sum 2 := length ▸ finish
    have haddress : encode counts (n + 1) < ds.sum + 1 := by
      have hl := address_lt_pad network n counts hc
      dsimp [ds, paddedSchedule]
      omega
    exact (forced C closed start hend _ haddress).trans
      ((sparseWord_ones ds sep _).symm.trans (address_word_iff_terminal_zero network n counts hc))

end GreedyCircuitAddress
