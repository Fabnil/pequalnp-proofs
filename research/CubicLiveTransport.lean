import Mathlib

namespace PEqualNP.Research.CubicLiveTransport

structure Frame where
  word : Nat
  carry : Nat
  tail : Nat
  deriving DecidableEq

def code (place : Nat) (f : Frame) : Nat :=
  2 * place * f.word + place * f.carry + f.tail

def valid (place : Nat) (f : Frame) : Prop := f.carry ≤ 1 ∧ f.tail < place

def decode (place x : Nat) : Frame := ⟨x / (2 * place), x / place % 2, x % place⟩

theorem decode_code {place : Nat} {f : Frame} (hf : valid place f) :
    decode place (code place f) = f := by
  rcases f with ⟨word, carry, tail⟩
  rcases hf with ⟨hc, ht⟩
  change carry ≤ 1 at hc
  change tail < place at ht
  have hp : 0 < place := by omega
  have hcode : code place ⟨word, carry, tail⟩ = tail + place * (2 * word + carry) := by
    unfold code
    simp only
    ring
  have hq : code place ⟨word, carry, tail⟩ / place = 2 * word + carry := by
    rw [hcode, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ht, zero_add]
  have hv : code place ⟨word, carry, tail⟩ / (2 * place) = word := by
    rw [Nat.mul_comm 2 place, ← Nat.div_div_eq_div_mul, hq]
    omega
  have hm : code place ⟨word, carry, tail⟩ % place = tail := by
    rw [hcode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  unfold decode
  rw [hv, hq, hm, show (2 * word + carry) % 2 = carry by omega]

theorem code_decode (place x : Nat) :
    code place (decode place x) = x := by
  unfold code decode
  rw [Nat.mul_comm 2 place, ← Nat.div_div_eq_div_mul]
  calc
    _ = place * ((x / place) % 2 + 2 * (x / place / 2)) + x % place := by ring
    _ = place * (x / place) + x % place := by rw [Nat.mod_add_div]
    _ = x := by have h := Nat.mod_add_div x place; omega

def next (half : Nat) (f : Frame) : Frame :=
  ⟨f.word / 2, (f.word % 2) * f.carry,
    half * ((f.word % 2 + f.carry) % 2) + if f.carry = 0 then f.tail / 2 else 0⟩

def weight (place : Nat) (f : Frame) : Nat :=
  place * (f.word + f.carry) + if f.carry = 0 then f.tail else 0

theorem valid_next {half : Nat} {f : Frame} (hf : valid (2 * half) f) :
    valid (2 * half) (next half f) := by
  rcases f with ⟨word, carry, tail⟩
  rcases hf with ⟨hc, ht⟩
  change carry ≤ 1 at hc
  change tail < 2 * half at ht
  have hd : word % 2 = 0 ∨ word % 2 = 1 := by omega
  rcases (show carry = 0 ∨ carry = 1 by omega) with rfl | rfl <;>
    rcases hd with h | h <;> simp [valid, next, h] <;> omega

theorem next_weight {half : Nat} {f : Frame} (hf : f.carry ≤ 1) :
    weight (2 * half) (next half f) = weight (2 * half) f / 2 := by
  rcases f with ⟨word, carry, tail⟩
  change carry ≤ 1 at hf
  have hcarry : carry = 0 ∨ carry = 1 := by omega
  rcases hcarry with rfl | rfl
  · simp only [weight, next, add_zero, mul_zero, ite_true, Nat.mod_mod]
    have hdiv : (2 * half * word + tail) / 2 = half * word + tail / 2 := by
      rw [show 2 * half * word + tail = tail + 2 * (half * word) by ring,
        Nat.add_mul_div_left _ _ (by decide), add_comm]
    have hfold : 2 * half * (word / 2) + half * (word % 2) = half * word := by
      calc
        _ = half * (2 * (word / 2) + word % 2) := by ring
        _ = half * word := by rw [show 2 * (word / 2) + word % 2 = word by omega]
    rw [hdiv, ← add_assoc, hfold]
  · have hd : word % 2 = 0 ∨ word % 2 = 1 := by omega
    have hdiv : (2 * half * (word + 1)) / 2 = half * (word + 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rcases hd with h | h
    · simp [weight, next, h]
      rw [hdiv, show word + 1 = 2 * (word / 2) + 1 by omega]
      ring
    · simp [weight, next, h]
      rw [hdiv, show word + 1 = 2 * (word / 2 + 1) by omega]
      ring

def sweep (half : Nat) : Nat → Frame → Frame
  | 0, f => f
  | steps + 1, f => sweep half steps (next half f)

theorem sweep_weight {half : Nat} (steps : Nat) {f : Frame} (hf : valid (2 * half) f) :
    weight (2 * half) (sweep half steps f) = weight (2 * half) f / 2 ^ steps := by
  induction steps generalizing f with
  | zero => simp [sweep]
  | succ steps ih =>
    rw [sweep, ih (valid_next hf), next_weight hf.1, Nat.div_div_eq_div_mul,
      pow_succ, mul_comm (2 : Nat) (2 ^ steps)]

theorem sweep_word (half steps : Nat) (f : Frame) :
    (sweep half steps f).word = f.word / 2 ^ steps := by
  induction steps generalizing f with
  | zero => simp [sweep]
  | succ steps ih =>
    rw [sweep, ih]
    change f.word / 2 / 2 ^ steps = _
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm (2 : Nat) (2 ^ steps)]

theorem sweep_valid {half : Nat} (steps : Nat) {f : Frame} (hf : valid (2 * half) f) :
    valid (2 * half) (sweep half steps f) := by
  induction steps generalizing f with
  | zero => exact hf
  | succ steps ih => exact ih (valid_next hf)

theorem code_of_small_weight {place : Nat} {f : Frame} (h : weight place f < place) :
    code place f = weight place f := by
  have hzero : f.word + f.carry = 0 := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left place (show 1 ≤ f.word + f.carry by omega)
    simp only [mul_one] at hm
    unfold weight at h
    omega
  have hw : f.word = 0 := by omega
  have hc : f.carry = 0 := by omega
  simp [code, weight, hw, hc]

theorem exact_carry_sweep {half steps : Nat} {f : Frame}
    (hplace : 2 ^ steps = 2 * half) (hf : valid (2 * half) f)
    (hfit : f.word + f.carry < 2 * half) :
    code (2 * half) (sweep half steps f) = f.word + f.carry := by
  have hn : 0 < 2 * half := by have := hf.2; omega
  have hrem : (if f.carry = 0 then f.tail else 0) < 2 * half := by
    split
    · exact hf.2
    · exact hn
  have hw : weight (2 * half) (sweep half steps f) = f.word + f.carry := by
    rw [sweep_weight steps hf, hplace]
    unfold weight
    rw [add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hrem, zero_add]
  rw [code_of_small_weight (hw ▸ hfit), hw]

theorem exact_overflow_sweep {half steps offset carry tail : Nat}
    (hplace : 2 ^ steps = 2 * half) (ht : tail < 2 * half) (hb : carry ≤ 1)
    (hfit : offset + carry < 2 * half) :
    code (2 * half) (sweep half steps ⟨2 * half + offset, carry, tail⟩) =
      4 * half + offset + carry := by
  let place := 2 * half
  let f : Frame := ⟨place + offset, carry, tail⟩
  let final := sweep half steps f
  have hf : valid place f := ⟨hb, ht⟩
  have hn : 0 < place := by omega
  have hrem : (if carry = 0 then tail else 0) < place := by split <;> omega
  have hw : weight place final = place + offset + carry := by
    unfold final
    rw [sweep_weight steps hf, hplace]
    change (place * (place + offset + carry) + (if carry = 0 then tail else 0)) / place = _
    rw [add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hrem, zero_add]
  have hv : final.word = 1 := by
    unfold final
    rw [sweep_word, hplace]
    change (place + offset) / place = 1
    rw [show place + offset = offset + place * 1 by ring,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), zero_add]
  have hc : final.carry = 0 := by
    by_contra! hnonzero
    have hmul := Nat.mul_le_mul_left place (show 2 ≤ final.word + final.carry by omega)
    unfold weight at hw
    omega
  have htail : final.tail = offset + carry := by
    unfold weight at hw
    simp [hv, hc] at hw
    omega
  change code place final = 4 * half + offset + carry
  simp [code, hv, hc, htail, place]
  omega

def right (half x : Nat) : Nat := code (2 * half) (next half (decode (2 * half) x))

private def digit (f : Frame) : Nat := 2 * (f.word % 2) + f.carry

private def localRight (half d tail : Nat) : Nat :=
  half * ((d + 1) / 2) + if d % 2 = 0 then tail / 2 else 0

private theorem code_grouped (half : Nat) (f : Frame) :
    code (2 * half) f = 8 * half * (f.word / 2) + 2 * half * digit f + f.tail := by
  unfold code digit
  calc
    _ = 2 * (2 * half) * (2 * (f.word / 2) + f.word % 2) + 2 * half * f.carry + f.tail := by
      rw [show 2 * (f.word / 2) + f.word % 2 = f.word by omega]
    _ = _ := by ring

private theorem next_grouped {half : Nat} {f : Frame} (hf : valid (2 * half) f) :
    code (2 * half) (next half f) =
      4 * half * (f.word / 2) + localRight half (digit f) f.tail := by
  rcases f with ⟨word, carry, tail⟩
  have hc : carry ≤ 1 := hf.1
  have hd : word % 2 = 0 ∨ word % 2 = 1 := by omega
  rcases (show carry = 0 ∨ carry = 1 by omega) with rfl | rfl <;>
    rcases hd with h | h <;> simp [code, next, digit, localRight, h] <;> ring_nf <;> simp

private theorem block_order {base a b u v : Nat} (_hu : u < base)
    (h : base * a + u ≤ base * b + v) (hv : v < base) :
    a < b ∨ (a = b ∧ u ≤ v) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact Or.inl hab
  · exact Or.inr ⟨rfl, by omega⟩
  · have hm := Nat.mul_le_mul_left base (show b + 1 ≤ a by omega)
    rw [Nat.mul_succ] at hm
    omega

private theorem localRight_ordered {half a b u v : Nat} (ha : a < 4) (hb : b < 4)
    (hu : u < 2 * half) (_hv : v < 2 * half) (h : a < b ∨ (a = b ∧ u ≤ v)) :
    localRight half a u ≤ localRight half b v := by
  interval_cases a <;> interval_cases b <;> simp_all [localRight] <;> omega

private theorem localRight_bound {half d tail : Nat} (hd : d < 4) (ht : tail < 2 * half) :
    localRight half d tail < 4 * half := by
  interval_cases d <;> simp [localRight] <;> omega

theorem right_ordered {half : Nat} (hpos : 0 < half) : Monotone (right half) := by
  intro x y hxy
  let f := decode (2 * half) x
  let g := decode (2 * half) y
  have hv (z : Nat) : valid (2 * half) (decode (2 * half) z) := by
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    change z / (2 * half) % 2 ≤ 1
    omega
  have hfg : code (2 * half) f ≤ code (2 * half) g := by
    dsimp [f, g]
    rwa [code_decode, code_decode]
  have hd (z : Frame) (hz : valid (2 * half) z) : digit z < 4 := by
    have hb := hz.1
    unfold digit
    omega
  have hgroup (z : Frame) (hz : valid (2 * half) z) :
      2 * half * digit z + z.tail < 8 * half := by
    have hh := hd z hz
    have ht := hz.2
    interval_cases hdz : digit z <;> omega
  rw [code_grouped, code_grouped] at hfg
  simp only [Nat.add_assoc] at hfg
  rw [right, right, next_grouped (hv x), next_grouped (hv y)]
  change 4 * half * (f.word / 2) + localRight half (digit f) f.tail ≤
    4 * half * (g.word / 2) + localRight half (digit g) g.tail
  rcases block_order (hgroup f (hv x)) hfg (hgroup g (hv y)) with hlt | ⟨heq, hlocal⟩
  · have hstep := Nat.mul_le_mul_left (4 * half) (show f.word / 2 + 1 ≤ g.word / 2 by omega)
    rw [Nat.mul_succ] at hstep
    have hbound : localRight half (digit f) f.tail < 4 * half :=
      localRight_bound (hd f (hv x)) (hv x).2
    omega
  · rw [heq]
    exact Nat.add_le_add_left
      (localRight_ordered (hd f (hv x)) (hd g (hv y)) (hv x).2 (hv y).2
        (block_order (hv x).2 hlocal (hv y).2)) _

def rightRun (half : Nat) : Nat → Nat → Nat
  | 0, x => x
  | steps + 1, x => rightRun half steps (right half x)

theorem rightRun_code {half : Nat} (steps : Nat) {f : Frame} (hf : valid (2 * half) f) :
    rightRun half steps (code (2 * half) f) = code (2 * half) (sweep half steps f) := by
  induction steps generalizing f with
  | zero => rfl
  | succ steps ih =>
    rw [rightRun, right, decode_code hf, ih (valid_next hf), sweep]

def defer (half : Nat) (f : Frame) : Frame :=
  ⟨f.word - 2 * half, max (f.word % 2) f.carry,
    half * f.carry + if f.carry = 0 then f.tail / 2 else 0⟩

theorem defer_valid {half : Nat} {f : Frame} (hf : valid (2 * half) f) :
    valid (2 * half) (defer half f) := by
  obtain ⟨hb, ht⟩ := hf
  have hfbit : f.carry = 0 ∨ f.carry = 1 := by omega
  have hn : 0 < half := by omega
  refine ⟨max_le (by omega) hb, ?_⟩
  change half * f.carry + (if f.carry = 0 then f.tail / 2 else 0) < 2 * half
  rcases hfbit with hz | hz <;> simp [hz] <;> omega

def denseRight (half x : Nat) : Nat :=
  let f := decode (2 * half) x
  if f.word < 4 * half then right half x else code (2 * half) (defer half f)

private theorem frame_tail_bound {place : Nat} {f : Frame} (hf : valid place f) :
    place * f.carry + f.tail < 2 * place := by
  have hb := Nat.mul_le_mul_left place hf.1
  have ht := hf.2
  simp only [mul_one] at hb
  omega

private theorem frame_order {place : Nat} {f g : Frame}
    (hf : valid place f) (hg : valid place g) (h : code place f ≤ code place g) :
    f.word < g.word ∨ (f.word = g.word ∧ place * f.carry + f.tail ≤ place * g.carry + g.tail) := by
  simp only [code, add_assoc] at h
  exact block_order (frame_tail_bound hf) h (frame_tail_bound hg)

private theorem code_le_of_word_lt {place : Nat} {f g : Frame} (hf : valid place f)
    (hh : f.word < g.word) : code place f ≤ code place g := by
  have hstep := Nat.mul_le_mul_left (2 * place) (show f.word + 1 ≤ g.word by omega)
  rw [Nat.mul_succ] at hstep
  have htail := frame_tail_bound hf
  unfold code
  omega

private theorem defer_code_le {half : Nat} {f g : Frame}
    (hf : valid (2 * half) f) (hg : valid (2 * half) g) (hhigh : 4 * half ≤ f.word)
    (h : code (2 * half) f ≤ code (2 * half) g) :
    code (2 * half) (defer half f) ≤ code (2 * half) (defer half g) := by
  rcases frame_order hf hg h with hword | ⟨hw, hrest⟩
  · apply code_le_of_word_lt (defer_valid hf)
    change f.word - 2 * half < g.word - 2 * half
    omega
  · have hcf := hf.1
    have hcg := hg.1
    have htf := hf.2
    have htg := hg.2
    rcases block_order htf hrest htg with hc | ⟨hbc, htail⟩
    · have hcf₀ : f.carry = 0 := by omega
      have hcg₁ : g.carry = 1 := by omega
      have hmon := Nat.mul_le_mul_left (2 * half) (show f.word % 2 ≤ 1 by omega)
      simp only [code, defer, hw, hcf₀, hcg₁, max_zero, max_eq_right (show g.word % 2 ≤ 1 by omega),
        mul_zero, mul_one, add_zero, zero_add, ite_true, one_ne_zero, ite_false] at hmon ⊢
      omega
    · have hdiv : f.tail / 2 ≤ g.tail / 2 := Nat.div_le_div_right htail
      simp only [code, defer, hw, hbc]
      split <;> omega

theorem denseRight_ordered {half : Nat} (hpos : 0 < half) : Monotone (denseRight half) := by
  intro x y hxy
  let f := decode (2 * half) x
  let g := decode (2 * half) y
  have hv (z : Nat) : valid (2 * half) (decode (2 * half) z) := by
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    change z / (2 * half) % 2 ≤ 1
    omega
  have heqf : code (2 * half) f = x := code_decode _ _
  have heqg : code (2 * half) g = y := code_decode _ _
  have hfg : code (2 * half) f ≤ code (2 * half) g := by rwa [heqf, heqg]
  change (if f.word < 4 * half then right half x else code (2 * half) (defer half f)) ≤
    (if g.word < 4 * half then right half y else code (2 * half) (defer half g))
  by_cases hf : f.word < 4 * half <;> by_cases hg : g.word < 4 * half <;>
    simp only [hf, hg, ite_true, ite_false]
  · exact right_ordered hpos hxy
  · apply code_le_of_word_lt (valid_next (hv x))
    change f.word / 2 < g.word - 2 * half
    omega
  · have hwords : f.word < g.word ∨
        (f.word = g.word ∧ 2 * half * f.carry + f.tail ≤ 2 * half * g.carry + g.tail) :=
      frame_order (hv x) (hv y) hfg
    rcases hwords with h | ⟨h, _⟩ <;> omega
  · exact defer_code_le (hv x) (hv y) (by omega) hfg

def denseRightRun (half : Nat) : Nat → Nat → Nat
  | 0, x => x
  | steps + 1, x => denseRightRun half steps (denseRight half x)

theorem denseRightRun_low {half : Nat} (steps : Nat) {f : Frame}
    (hf : valid (2 * half) f) (hlo : f.word < 4 * half) :
    denseRightRun half steps (code (2 * half) f) = code (2 * half) (sweep half steps f) := by
  induction steps generalizing f with
  | zero => rfl
  | succ steps ih =>
    have hnext : (next half f).word < 4 * half := by
      change f.word / 2 < 4 * half
      omega
    simp only [denseRightRun, denseRight, decode_code hf, hlo, ite_true, right]
    rw [ih (valid_next hf) hnext, sweep]

theorem denseRight_overflow {half steps offset carry tail : Nat}
    (hplace : 2 ^ steps = 2 * half) (ht : tail < 2 * half) (hb : carry ≤ 1)
    (hfit : offset + max (offset % 2) carry < 2 * half) :
    denseRightRun half (steps + 1) (code (2 * half) ⟨4 * half + offset, carry, tail⟩) =
      4 * half + offset + max (offset % 2) carry := by
  let f : Frame := ⟨4 * half + offset, carry, tail⟩
  have hf : valid (2 * half) f := ⟨hb, ht⟩
  have hhigh : ¬ f.word < 4 * half := by change ¬ 4 * half + offset < _; omega
  have hword : (defer half f).word = 2 * half + offset := by
    change 4 * half + offset - 2 * half = _
    omega
  have hcb : (defer half f).carry = max (offset % 2) carry := by
    change max ((4 * half + offset) % 2) carry = _
    rw [show (4 * half + offset) % 2 = offset % 2 by omega]
  have hlo : (defer half f).word < 4 * half := by rw [hword]; omega
  have hdefer : defer half f = ⟨2 * half + offset, max (offset % 2) carry, (defer half f).tail⟩ := by
    cases he : defer half f
    simp [he] at hword hcb ⊢
    exact ⟨hword, hcb⟩
  change denseRightRun half (steps + 1) (code (2 * half) f) = _
  simp only [denseRightRun, denseRight, decode_code hf, hhigh, ite_false]
  rw [denseRightRun_low steps (defer_valid hf) hlo, hdefer]
  exact exact_overflow_sweep hplace (defer_valid hf).2 (max_le (by omega) hb) hfit

def compactResidual (offset : Nat) (carry : Bool) : Nat :=
  offset + max (offset % 2) carry.toNat

theorem equal_fresh_pair (work : Nat) (carry : Bool) :
    compactResidual (compactResidual (2 * work) carry) carry = 2 * (work + carry.toNat) := by
  cases carry
  · simp [compactResidual]
  · have h₀ : (2 * work) % 2 = 0 := by omega
    have h₁ : (2 * work + 1) % 2 = 1 := by omega
    simp [compactResidual, h₀, h₁]
    omega

def appendLeft (cap x : Nat) (bit : Bool) : Nat := min (2 * x + bit.toNat) cap

def appendRun (cap : Nat) : List Bool → Nat → Nat
  | [], x => x
  | bit :: rest, x => appendRun cap rest (appendLeft cap x bit)

private theorem appendLeft_room {cap x : Nat} (bit : Bool) (bits : List Bool)
    (hroom : 2 ^ (bits.length + 1) * (x + 1) ≤ cap + 1) :
    appendLeft cap x bit = 2 * x + bit.toNat ∧
      2 ^ bits.length * (2 * x + bit.toNat + 1) ≤ cap + 1 := by
  have hbit : bit.toNat ≤ 1 := by cases bit <;> decide
  have htail : 2 ^ bits.length * (2 * x + bit.toNat + 1) ≤ cap + 1 := by
    rw [pow_succ, mul_assoc] at hroom
    exact (Nat.mul_le_mul_left _ (show 2 * x + bit.toNat + 1 ≤ 2 * (x + 1) by omega)).trans hroom
  have hpositive : 0 < (2 : Nat) ^ bits.length := by positivity
  have hscale : 1 ≤ 2 ^ bits.length := by omega
  have hz := (Nat.mul_le_mul_right (2 * x + bit.toNat + 1) hscale).trans htail
  simp only [one_mul] at hz
  exact ⟨min_eq_left (by omega), htail⟩

theorem appendRun_bound {cap x : Nat} (bits : List Bool)
    (hroom : 2 ^ bits.length * (x + 1) ≤ cap + 1) :
    2 ^ bits.length * x ≤ appendRun cap bits x ∧
      appendRun cap bits x < 2 ^ bits.length * (x + 1) := by
  induction bits generalizing x with
  | nil => simp [appendRun]
  | cons bit bits ih =>
    simp only [List.length_cons] at hroom ⊢
    rcases appendLeft_room bit bits hroom with ⟨hfirst, hrest⟩
    have hbit : bit.toNat ≤ 1 := by cases bit <;> decide
    rw [appendRun, hfirst, pow_succ, mul_assoc, mul_assoc]
    obtain ⟨hl, hr⟩ := ih hrest
    exact ⟨(Nat.mul_le_mul_left _ (by omega)).trans hl,
      hr.trans_le (Nat.mul_le_mul_left _ (by omega))⟩

theorem appendRun_frame {cap x : Nat} (bit : Bool) (bits : List Bool)
    (hroom : 2 ^ (bits.length + 1) * (x + 1) ≤ cap + 1) :
    ∃ tail < 2 ^ bits.length,
      appendRun cap (bit :: bits) x = code (2 ^ bits.length) ⟨x, bit.toNat, tail⟩ := by
  rcases appendLeft_room bit bits hroom with ⟨hfirst, hrest⟩
  obtain ⟨hl, hr⟩ := appendRun_bound bits hrest
  let tail := appendRun cap bits (2 * x + bit.toNat) - 2 ^ bits.length * (2 * x + bit.toNat)
  refine ⟨tail, ?_, ?_⟩
  · dsimp [tail]
    rw [Nat.mul_add, mul_one] at hr
    omega
  · rw [appendRun, hfirst]
    have hbase : 2 ^ bits.length * (2 * x + bit.toNat) = 2 * 2 ^ bits.length * x +
        2 ^ bits.length * bit.toNat := by ring
    simp only [code, tail, ← hbase]
    omega

theorem dense_scratch_block {half cap residual : Nat} (bit : Bool) (bits : List Bool)
    (hplace : 2 ^ bits.length = 2 * half)
    (hroom : 2 ^ (bits.length + 1) * (4 * half + residual + 1) ≤ cap + 1)
    (hfit : compactResidual residual bit < 2 * half) :
    denseRightRun half (bits.length + 1) (appendRun cap (bit :: bits) (4 * half + residual)) =
      4 * half + compactResidual residual bit := by
  obtain ⟨tail, ht, he⟩ := appendRun_frame bit bits hroom
  rw [hplace] at ht he
  rw [he]
  have hb : bit.toNat ≤ 1 := by cases bit <;> decide
  rw [denseRight_overflow hplace ht hb hfit]
  simp only [compactResidual, add_assoc]

def left (cap x : Nat) : Nat := min (2 * x + x % 2) cap

theorem left_ordered (cap : Nat) : Monotone (left cap) := by
  intro x y hxy
  apply min_le_min_right
  rcases eq_or_lt_of_le hxy with rfl | h
  · rfl
  · omega

def leftRun (cap : Nat) : Nat → Nat → Nat
  | 0, x => x
  | steps + 1, x => left cap (leftRun cap steps x)

theorem leftRun_alias {cap w bit : Nat} (steps : Nat) (hb : bit ≤ 1)
    (hroom : 2 ^ steps * (2 * w + 2 * bit) ≤ cap) :
    leftRun cap steps (2 * w + bit) + bit = 2 ^ steps * (2 * w + 2 * bit) ∧
      leftRun cap steps (2 * w + bit) % 2 = bit := by
  induction steps with
  | zero => simp [leftRun]; omega
  | succ steps ih =>
    rw [pow_succ, mul_assoc, show 2 * (2 * w + 2 * bit) = (2 * w + 2 * bit) * 2 by ring,
      ← mul_assoc] at hroom ⊢
    have hprev : 2 ^ steps * (2 * w + 2 * bit) ≤ cap := by omega
    obtain ⟨hsum, hbit⟩ := ih hprev
    rw [leftRun, left, hbit, min_eq_left (by omega)]
    omega

theorem conditional_increment_packet {cap w bit : Nat} (digitSteps : Nat) (hb : bit ≤ 1)
    (hroom : 2 ^ (digitSteps + 2) * (2 * w + 2 * bit) ≤ cap)
    (hfit : 2 * w + 2 * bit < 2 * 2 ^ digitSteps) :
    rightRun (2 ^ digitSteps) (digitSteps + 1)
      (leftRun cap (digitSteps + 2) (2 * w + bit)) = 2 * (w + bit) := by
  let place : Nat := 2 * 2 ^ digitSteps
  have hpos : 0 < place := by dsimp [place]; positivity
  have hpow : 2 ^ (digitSteps + 1) = place := by dsimp [place]; rw [pow_succ, mul_comm]
  have hshift : 2 ^ (digitSteps + 2) = 2 * place := by
    change 2 ^ ((digitSteps + 1) + 1) = 2 * place
    rw [pow_succ, hpow, mul_comm]
  let f : Frame := ⟨2 * w + bit, bit, (place - 1) * bit⟩
  have hvalid : valid place f := by
    refine ⟨hb, ?_⟩
    change (place - 1) * bit < place
    rcases (show bit = 0 ∨ bit = 1 by omega) with rfl | rfl <;> simp <;> omega
  have heq : leftRun cap (digitSteps + 2) (2 * w + bit) = code place f := by
    have h := (leftRun_alias (digitSteps + 2) hb hroom).1
    rw [hshift] at h
    unfold code f
    have htail : (place - 1) * bit + bit = place * bit := by
      rcases (show bit = 0 ∨ bit = 1 by omega) with rfl | rfl
      · simp
      · simp; omega
    have hweights : 2 * place * (2 * w + bit) + place * bit + ((place - 1) * bit + bit) =
        2 * place * (2 * w + 2 * bit) := by rw [htail]; ring
    simp only at hweights ⊢
    omega
  have hsmall : f.word + f.carry < place := by change 2 * w + bit + bit < _; omega
  rw [heq, rightRun_code (digitSteps + 1) hvalid, exact_carry_sweep hpow hvalid hsmall]
  change 2 * w + bit + bit = 2 * (w + bit)
  omega

#print axioms decode_code
#print axioms next_weight
#print axioms exact_carry_sweep
#print axioms exact_overflow_sweep
#print axioms denseRight_overflow
#print axioms denseRight_ordered
#print axioms equal_fresh_pair
#print axioms dense_scratch_block
#print axioms left_ordered
#print axioms right_ordered
#print axioms conditional_increment_packet

end PEqualNP.Research.CubicLiveTransport
