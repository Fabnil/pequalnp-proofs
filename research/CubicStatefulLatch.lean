import CubicLiveTransport

namespace PEqualNP.Research.CubicStatefulLatch

open CubicLiveTransport

def latchDefer (half : Nat) (f : Frame) : Frame :=
  ⟨2 * (f.word / 2) - 2 * half, (f.word % 2) * f.carry,
    half * (f.word % 2) + if f.carry = 0 then f.tail / 2 else half - 1⟩

theorem latchDefer_valid {half : Nat} {f : Frame} (hf : valid (2 * half) f) :
    valid (2 * half) (latchDefer half f) := by
  have hb := hf.1
  have ht := hf.2
  have hp : 0 < half := by omega
  rcases (show f.word % 2 = 0 ∨ f.word % 2 = 1 by omega) with ha | ha <;>
    rcases (show f.carry = 0 ∨ f.carry = 1 by omega) with hc | hc <;>
    simp [valid, latchDefer, ha, hc] <;> omega

private def inputDigit (f : Frame) : Nat := 2 * (f.word % 2) + f.carry

private def localLatch (half digit tail : Nat) : Nat :=
  match digit with
  | 0 => tail / 2
  | 1 => half - 1
  | 2 => half + tail / 2
  | _ => 4 * half - 1

private theorem inputDigit_lt_four {place : Nat} {f : Frame} (hf : valid place f) : inputDigit f < 4 := by
  have hb := hf.1
  unfold inputDigit
  omega

private theorem inputCode_grouped (half : Nat) (f : Frame) :
    CubicLiveTransport.code (2 * half) f = 8 * half * (f.word / 2) + (2 * half * inputDigit f + f.tail) := by
  unfold CubicLiveTransport.code inputDigit
  calc
    _ = 2 * (2 * half) * (2 * (f.word / 2) + f.word % 2) + 2 * half * f.carry + f.tail := by
      rw [show 2 * (f.word / 2) + f.word % 2 = f.word by omega]
    _ = _ := by ring

private theorem outputCode_grouped {half : Nat} {f : Frame} (hf : valid (2 * half) f) :
    CubicLiveTransport.code (2 * half) (latchDefer half f) =
      4 * half * (2 * (f.word / 2) - 2 * half) + localLatch half (inputDigit f) f.tail := by
  have hb := hf.1
  have ht := hf.2
  have hscale : 2 * (2 * half) = 4 * half := by ring
  rcases (show f.word % 2 = 0 ∨ f.word % 2 = 1 by omega) with ha | ha <;>
    rcases (show f.carry = 0 ∨ f.carry = 1 by omega) with hc | hc
  all_goals simp [CubicLiveTransport.code, latchDefer, inputDigit, localLatch, ha, hc, hscale]
  omega

private theorem localLatch_ordered {half d e a b : Nat} (hd : d < 4) (he : e < 4)
    (ha : a < 2 * half) (hb : b < 2 * half) (h : d < e ∨ (d = e ∧ a ≤ b)) :
    localLatch half d a ≤ localLatch half e b := by
  interval_cases d <;> interval_cases e <;> simp_all [localLatch] <;> omega

private theorem localLatch_bound {half d t : Nat} (hd : d < 4) (ht : t < 2 * half) :
    localLatch half d t < 4 * half := by
  interval_cases d <;> simp [localLatch] <;> omega

private theorem digitsWithin_group {half : Nat} {f : Frame} (hf : valid (2 * half) f) :
    2 * half * inputDigit f + f.tail < 8 * half := by
  have h := inputDigit_lt_four hf
  have ht := hf.2
  interval_cases hd : inputDigit f <;> omega

private theorem orderedBlocks {base i j a b : Nat} (hb : b < base)
    (h : base * i + a ≤ base * j + b) : i < j ∨ (i = j ∧ a ≤ b) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact Or.inl hlt
  · exact Or.inr ⟨rfl, by omega⟩
  · have hstep := Nat.mul_le_mul_left base (show j + 1 ≤ i by omega)
    rw [Nat.mul_succ] at hstep
    omega

private theorem code_le_of_word_lt {place : Nat} {f g : Frame} (hf : valid place f)
    (hword : f.word < g.word) : CubicLiveTransport.code place f ≤ CubicLiveTransport.code place g := by
  have hb := Nat.mul_le_mul_left place hf.1
  have ht := hf.2
  have hstep := Nat.mul_le_mul_left (2 * place) (show f.word + 1 ≤ g.word by omega)
  rw [Nat.mul_succ] at hstep
  simp only [mul_one] at hb
  unfold CubicLiveTransport.code
  omega

theorem latchDefer_ordered_on_upper {half : Nat} {f g : Frame}
    (hf : valid (2 * half) f) (hg : valid (2 * half) g) (hupper : 4 * half ≤ f.word)
    (h : CubicLiveTransport.code (2 * half) f ≤ CubicLiveTransport.code (2 * half) g) :
    CubicLiveTransport.code (2 * half) (latchDefer half f) ≤ CubicLiveTransport.code (2 * half) (latchDefer half g) := by
  rw [inputCode_grouped, inputCode_grouped] at h
  rw [outputCode_grouped hf, outputCode_grouped hg]
  rcases orderedBlocks (digitsWithin_group hg) h with hword | ⟨hword, hrest⟩
  · have hnext : 2 * (f.word / 2) - 2 * half + 1 ≤ 2 * (g.word / 2) - 2 * half := by omega
    have hstep := Nat.mul_le_mul_left (4 * half) hnext
    have hbound := localLatch_bound (inputDigit_lt_four hf) hf.2
    rw [Nat.mul_succ] at hstep
    omega
  · rw [hword]
    exact Nat.add_le_add_left
      (localLatch_ordered (inputDigit_lt_four hf) (inputDigit_lt_four hg) hf.2 hg.2
        (orderedBlocks hg.2 hrest)) _

def latchRight (half x : Nat) : Nat :=
  let f := decode (2 * half) x
  if f.word < 4 * half then right half x else CubicLiveTransport.code (2 * half) (latchDefer half f)

theorem latchRight_ordered {half : Nat} (hpos : 0 < half) : Monotone (latchRight half) := by
  intro x y hxy
  let f := decode (2 * half) x
  let g := decode (2 * half) y
  have hv (z : Nat) : valid (2 * half) (decode (2 * half) z) := by
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    change z / (2 * half) % 2 ≤ 1
    omega
  have hfg : CubicLiveTransport.code (2 * half) f ≤ CubicLiveTransport.code (2 * half) g := by
    change CubicLiveTransport.code (2 * half) (decode (2 * half) x) ≤ CubicLiveTransport.code (2 * half) (decode (2 * half) y)
    rwa [code_decode, code_decode]
  change (if f.word < 4 * half then right half x else CubicLiveTransport.code (2 * half) (latchDefer half f)) ≤
    (if g.word < 4 * half then right half y else CubicLiveTransport.code (2 * half) (latchDefer half g))
  by_cases hf : f.word < 4 * half <;> by_cases hg : g.word < 4 * half <;>
    simp only [hf, hg, ite_true, ite_false]
  · exact right_ordered hpos hxy
  · apply code_le_of_word_lt (valid_next (hv x))
    change f.word / 2 < 2 * (g.word / 2) - 2 * half
    omega
  · exfalso
    have hwords : f.word / 2 < g.word / 2 ∨ (f.word / 2 = g.word / 2 ∧
        2 * half * inputDigit f + f.tail ≤ 2 * half * inputDigit g + g.tail) := by
      rw [inputCode_grouped, inputCode_grouped] at hfg
      exact orderedBlocks (digitsWithin_group (hv y)) hfg
    rcases hwords with h | ⟨h, _⟩ <;> omega
  · exact latchDefer_ordered_on_upper (hv x) (hv y) (by omega) hfg

def latchRightRun (half : Nat) : Nat → Nat → Nat
  | 0, x => x
  | steps + 1, x => latchRightRun half steps (latchRight half x)

theorem latchRightRun_low {half : Nat} (steps : Nat) {f : Frame}
    (hf : valid (2 * half) f) (hlo : f.word < 4 * half) :
    latchRightRun half steps (CubicLiveTransport.code (2 * half) f) = CubicLiveTransport.code (2 * half) (sweep half steps f) := by
  induction steps generalizing f with
  | zero => rfl
  | succ steps ih =>
    have hnext : (next half f).word < 4 * half := by
      change f.word / 2 < 4 * half
      omega
    simp only [latchRightRun, latchRight, decode_code hf, hlo, ite_true, right]
    rw [ih (valid_next hf) hnext, sweep]

theorem latch_scratch_block {half cap work : Nat} (oldGood freshGood : Bool) (bits : List Bool)
    (hplace : 2 ^ bits.length = 2 * half)
    (hroom : 2 ^ (bits.length + 1) * (4 * half + 2 * work + oldGood.toNat + 1) ≤ cap + 1)
    (hfit : 2 * work + 1 < 2 * half) :
    latchRightRun half (bits.length + 1)
        (appendRun cap (freshGood :: bits) (4 * half + 2 * work + oldGood.toNat)) =
      4 * half + 2 * work + (oldGood && freshGood).toNat := by
  obtain ⟨tail, ht, he⟩ := appendRun_frame freshGood bits hroom
  rw [hplace] at ht he
  rw [he]
  let f : Frame := ⟨4 * half + 2 * work + oldGood.toNat, freshGood.toNat, tail⟩
  have hb : freshGood.toNat ≤ 1 := by cases freshGood <;> decide
  have ha : oldGood.toNat ≤ 1 := by cases oldGood <;> decide
  have hf : valid (2 * half) f := ⟨hb, ht⟩
  have hhigh : ¬ f.word < 4 * half := by change ¬ 4 * half + 2 * work + oldGood.toNat < _; omega
  have hv : (latchDefer half f).word = 2 * half + 2 * work := by
    change 2 * ((4 * half + 2 * work + oldGood.toNat) / 2) - 2 * half = _
    omega
  have hc : (latchDefer half f).carry = (oldGood && freshGood).toNat := by
    change ((4 * half + 2 * work + oldGood.toNat) % 2) * freshGood.toNat = _
    rw [show (4 * half + 2 * work + oldGood.toNat) % 2 = oldGood.toNat by omega]
    cases oldGood <;> cases freshGood <;> decide
  have hlo : (latchDefer half f).word < 4 * half := by rw [hv]; omega
  have hcb : (oldGood && freshGood).toNat ≤ 1 := by cases (oldGood && freshGood) <;> decide
  have hdf : latchDefer half f = ⟨2 * half + 2 * work, (oldGood && freshGood).toNat,
      (latchDefer half f).tail⟩ := by
    cases e : latchDefer half f
    simp [e] at hv hc ⊢
    exact ⟨hv, hc⟩
  change latchRightRun half (bits.length + 1) (CubicLiveTransport.code (2 * half) f) = _
  simp only [latchRightRun, latchRight, decode_code hf, hhigh, ite_false]
  rw [latchRightRun_low bits.length (latchDefer_valid hf) hlo, hdf]
  exact exact_overflow_sweep hplace (latchDefer_valid hf).2 hcb (by omega)

def modeDefer (half : Nat) (execute : Bool) (f : Frame) : Frame :=
  let reduced := latchDefer half f
  { reduced with word := reduced.word + execute.toNat }

private theorem modeDefer_valid {half : Nat} {f : Frame} (execute : Bool) (hf : valid (2 * half) f) :
    valid (2 * half) (modeDefer half execute f) := latchDefer_valid hf

private theorem code_modeDefer (half : Nat) (execute : Bool) (f : Frame) :
    CubicLiveTransport.code (2 * half) (modeDefer half execute f) =
      CubicLiveTransport.code (2 * half) (latchDefer half f) + 4 * half * execute.toNat := by
  unfold CubicLiveTransport.code modeDefer
  simp only
  ring

def modeRight (half : Nat) (execute : Bool) (x : Nat) : Nat :=
  let f := decode (2 * half) x
  if f.word < 4 * half then right half x else CubicLiveTransport.code (2 * half) (modeDefer half execute f)

theorem modeRight_ordered {half : Nat} (hpos : 0 < half) (execute : Bool) :
    Monotone (modeRight half execute) := by
  intro x y hxy
  let f := decode (2 * half) x
  let g := decode (2 * half) y
  have hv (z : Nat) : valid (2 * half) (decode (2 * half) z) := by
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    change z / (2 * half) % 2 ≤ 1
    omega
  have hfg : CubicLiveTransport.code (2 * half) f ≤ CubicLiveTransport.code (2 * half) g := by
    change CubicLiveTransport.code (2 * half) (decode (2 * half) x) ≤
      CubicLiveTransport.code (2 * half) (decode (2 * half) y)
    rwa [code_decode, code_decode]
  change (if f.word < 4 * half then right half x else
      CubicLiveTransport.code (2 * half) (modeDefer half execute f)) ≤
    (if g.word < 4 * half then right half y else
      CubicLiveTransport.code (2 * half) (modeDefer half execute g))
  by_cases hf : f.word < 4 * half <;> by_cases hg : g.word < 4 * half <;>
    simp only [hf, hg, ite_true, ite_false]
  · exact right_ordered hpos hxy
  · apply code_le_of_word_lt (valid_next (hv x))
    change f.word / 2 < 2 * (g.word / 2) - 2 * half + execute.toNat
    omega
  · exfalso
    have hwords : f.word / 2 < g.word / 2 ∨ (f.word / 2 = g.word / 2 ∧
        2 * half * inputDigit f + f.tail ≤ 2 * half * inputDigit g + g.tail) := by
      rw [inputCode_grouped, inputCode_grouped] at hfg
      exact orderedBlocks (digitsWithin_group (hv y)) hfg
    rcases hwords with h | ⟨h, _⟩ <;> omega
  · rw [code_modeDefer, code_modeDefer]
    have hupper : 4 * half ≤ f.word := by omega
    have hdefer := latchDefer_ordered_on_upper (hv x) (hv y) hupper hfg
    exact Nat.add_le_add_right hdefer _

def modeRightRun (half : Nat) (execute : Bool) : Nat → Nat → Nat
  | 0, x => x
  | steps + 1, x => modeRightRun half execute steps (modeRight half execute x)

theorem modeRightRun_low {half : Nat} (execute : Bool) (steps : Nat) {f : Frame}
    (hf : valid (2 * half) f) (hlo : f.word < 4 * half) :
    modeRightRun half execute steps (CubicLiveTransport.code (2 * half) f) =
      CubicLiveTransport.code (2 * half) (sweep half steps f) := by
  induction steps generalizing f with
  | zero => rfl
  | succ steps ih =>
    have hnext : (next half f).word < 4 * half := by
      change f.word / 2 < 4 * half
      omega
    simp only [modeRightRun, modeRight, decode_code hf, hlo, ite_true, right]
    rw [ih (valid_next hf) hnext, sweep]

theorem guarded_scratch_block {half cap work : Nat} (execute oldGood freshGood : Bool) (bits : List Bool)
    (hplace : 2 ^ bits.length = 2 * half)
    (hroom : 2 ^ (bits.length + 1) * (4 * half + 2 * work + oldGood.toNat + 1) ≤ cap + 1)
    (hfit : 2 * work + execute.toNat + (oldGood && freshGood).toNat < 2 * half) :
    modeRightRun half execute (bits.length + 1)
        (appendRun cap (freshGood :: bits) (4 * half + 2 * work + oldGood.toNat)) =
      4 * half + 2 * work + execute.toNat + (oldGood && freshGood).toNat := by
  obtain ⟨tail, ht, he⟩ := appendRun_frame freshGood bits hroom
  rw [hplace] at ht he
  rw [he]
  let f : Frame := ⟨4 * half + 2 * work + oldGood.toNat, freshGood.toNat, tail⟩
  have hb : freshGood.toNat ≤ 1 := by cases freshGood <;> decide
  have ha : oldGood.toNat ≤ 1 := by cases oldGood <;> decide
  have hf : valid (2 * half) f := ⟨hb, ht⟩
  have hhigh : ¬ f.word < 4 * half := by change ¬ 4 * half + 2 * work + oldGood.toNat < _; omega
  have hv : (modeDefer half execute f).word = 2 * half + 2 * work + execute.toNat := by
    change 2 * ((4 * half + 2 * work + oldGood.toNat) / 2) - 2 * half + execute.toNat = _
    omega
  have hc : (modeDefer half execute f).carry = (oldGood && freshGood).toNat := by
    change ((4 * half + 2 * work + oldGood.toNat) % 2) * freshGood.toNat = _
    rw [show (4 * half + 2 * work + oldGood.toNat) % 2 = oldGood.toNat by omega]
    cases oldGood <;> cases freshGood <;> decide
  have hlo : (modeDefer half execute f).word < 4 * half := by rw [hv]; omega
  have hcb : (oldGood && freshGood).toNat ≤ 1 := by cases (oldGood && freshGood) <;> decide
  have hdf : modeDefer half execute f = ⟨2 * half + (2 * work + execute.toNat),
      (oldGood && freshGood).toNat, (modeDefer half execute f).tail⟩ := by
    cases e : modeDefer half execute f
    simp [e] at hv hc ⊢
    exact ⟨by omega, hc⟩
  change modeRightRun half execute (bits.length + 1) (CubicLiveTransport.code (2 * half) f) = _
  simp only [modeRightRun, modeRight, decode_code hf, hhigh, ite_false]
  rw [modeRightRun_low execute bits.length (modeDefer_valid execute hf) hlo, hdf,
    exact_overflow_sweep hplace (modeDefer_valid execute hf).2 hcb hfit]
  omega

def residualAction (execute freshGood : Bool) (residual : Nat) : Nat :=
  2 * (residual / 2) + execute.toNat + (decide (residual % 2 = 1) && freshGood).toNat

theorem execute_then_reset (good : Bool) (work : Nat) :
    residualAction true false (residualAction true true (2 * work + good.toNat)) =
      2 * (work + good.toNat) + 1 := by
  cases good <;> simp [residualAction] <;> omega

#print axioms latchDefer_ordered_on_upper
#print axioms latchRight_ordered
#print axioms latch_scratch_block
#print axioms modeRight_ordered
#print axioms guarded_scratch_block
#print axioms execute_then_reset

end PEqualNP.Research.CubicStatefulLatch
