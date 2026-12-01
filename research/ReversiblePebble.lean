import Mathlib.Data.List.FinRange
import Mathlib.Logic.Function.Iterate

namespace PEqualNP.ReversiblePebble

abbrev Word (w : ℕ) := Fin w → Bool
abbrev Registers (ι : Type*) (w : ℕ) := ι → Word w

def zeroWord (w : ℕ) : Word w := fun _ => false

def wordXor {w : ℕ} (x y : Word w) : Word w := fun i => x i ^^ y i

@[simp] theorem zero_wordXor {w : ℕ} (x : Word w) : wordXor (zeroWord w) x = x := by
  funext i
  exact Bool.false_xor _

@[simp] theorem wordXor_self {w : ℕ} (x : Word w) : wordXor x x = zeroWord w := by
  funext i
  exact Bool.xor_self _

@[simp] theorem wordXor_cancel {w : ℕ} (x y : Word w) : wordXor (wordXor x y) y = x := by
  funext i
  change ((x i ^^ y i) ^^ y i) = x i
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- One reversible call evaluates `g` on `src` and adds its result into `dst`. -/
def addTo {ι : Type*} [DecidableEq ι] {w : ℕ} (g : Word w → Word w)
    (src dst : ι) (R : Registers ι w) : Registers ι w :=
  Function.update R dst (wordXor (R dst) (g (R src)))

@[simp] theorem addTo_apply_dst {ι : Type*} [DecidableEq ι] {w : ℕ}
    {g : Word w → Word w} {src dst : ι} {R : Registers ι w} :
    addTo g src dst R dst = wordXor (R dst) (g (R src)) := by
  simp [addTo]

theorem addTo_apply_of_ne {ι : Type*} [DecidableEq ι] {w : ℕ}
    {g : Word w → Word w} {src dst i : ι} {R : Registers ι w} (h : i ≠ dst) :
    addTo g src dst R i = R i := by
  simp [addTo, Function.update_of_ne h]

theorem addTo_involutive {ι : Type*} [DecidableEq ι] {w : ℕ}
    (g : Word w → Word w) {src dst : ι} (h : src ≠ dst) :
    Function.Involutive (addTo g src dst) := by
  intro R
  funext i
  by_cases hi : i = dst
  · subst i
    rw [addTo_apply_dst, addTo_apply_of_ne h, addTo_apply_dst, wordXor_cancel]
  · rw [addTo_apply_of_ne hi, addTo_apply_of_ne hi]

abbrev Command (ι : Type*) := ι × ι

/-- Compute the midpoint in `z`, use it, then undo its computation. The
three recursive calls use the same list of lower scratch registers. -/
def schedule {ι : Type*} (src dst : ι) : List ι → List (Command ι)
  | [] => [(src, dst)]
  | z :: scratch =>
    let midpoint := schedule src z scratch
    midpoint ++ schedule z dst scratch ++ midpoint

def run {ι : Type*} [DecidableEq ι] {w : ℕ} (f : Word w → Word w)
    (code : List (Command ι)) (R : Registers ι w) : Registers ι w :=
  code.foldl (fun S command => addTo f command.1 command.2 S) R

@[simp] theorem run_singleton {ι : Type*} [DecidableEq ι] {w : ℕ}
    (f : Word w → Word w) (src dst : ι) (R : Registers ι w) :
    run f [(src, dst)] R = addTo f src dst R := rfl

theorem run_append {ι : Type*} [DecidableEq ι] {w : ℕ} (f : Word w → Word w)
    (left right : List (Command ι)) (R : Registers ι w) :
    run f (left ++ right) R = run f right (run f left R) := by
  simp [run]

theorem schedule_length {ι : Type*} (src dst : ι) (scratch : List ι) :
    (schedule src dst scratch).length = 3 ^ scratch.length := by
  induction scratch generalizing src dst with
  | nil => simp [schedule]
  | cons z scratch ih =>
    simp only [schedule, List.length_append, List.length_cons, ih, Nat.pow_succ]
    omega

@[simp] theorem schedule_reverse {ι : Type*} (src dst : ι) (scratch : List ι) :
    (schedule src dst scratch).reverse = schedule src dst scratch := by
  induction scratch generalizing src dst with
  | nil => rfl
  | cons z scratch ih => simp [schedule, List.reverse_append, List.append_assoc, ih]

private theorem child_nodup {ι : Type*} {src dst z : ι} {scratch : List ι}
    (h : (src :: dst :: z :: scratch).Nodup) :
    (src :: z :: scratch).Nodup ∧ (z :: dst :: scratch).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
  rcases h with ⟨⟨_, hSrcZ, hSrc⟩, ⟨hDstZ, hDst⟩, hZ, hScratch⟩
  exact ⟨⟨⟨hSrcZ, hSrc⟩, hZ, hScratch⟩, ⟨⟨fun heq => hDstZ heq.symm, hZ⟩, hDst, hScratch⟩⟩

theorem schedule_command_ne {ι : Type*} {src dst : ι} {scratch : List ι} {p : Command ι}
    (h : (src :: dst :: scratch).Nodup) (hp : p ∈ schedule src dst scratch) : p.1 ≠ p.2 := by
  induction scratch generalizing src dst with
  | nil =>
    have hp' : p = (src, dst) := by simpa [schedule] using hp
    subst p
    change src ≠ dst
    exact fun heq => (List.nodup_cons.mp h).1 (by simp [heq])
  | cons z scratch ih =>
    obtain ⟨hMid, hOut⟩ := child_nodup h
    simp only [schedule, List.mem_append, or_assoc] at hp
    rcases hp with hp | hp | hp
    · exact ih hMid hp
    · exact ih hOut hp
    · exact ih hMid hp

/-- The whole schedule is an involution on the full register state. -/
theorem run_schedule_involutive {ι : Type*} [DecidableEq ι] {w : ℕ}
    (f : Word w → Word w) {src dst : ι} {scratch : List ι}
    (h : (src :: dst :: scratch).Nodup) :
    Function.Involutive (run f (schedule src dst scratch)) := by
  induction scratch generalizing src dst with
  | nil =>
    intro R
    simpa only [schedule, run_singleton] using
      addTo_involutive f (fun heq => (List.nodup_cons.mp h).1 (by simp [heq])) R
  | cons z scratch ih =>
    obtain ⟨hMid, hOut⟩ := child_nodup h
    have mid := ih hMid
    have out := ih hOut
    intro R
    simp only [schedule, run_append]
    rw [mid, out, mid]

def Clean {ι : Type*} {w : ℕ} (R : Registers ι w) (scratch : List ι) : Prop :=
  ∀ r ∈ scratch, R r = zeroWord w

private theorem clean_addTo {ι : Type*} [DecidableEq ι] {w : ℕ}
    {g : Word w → Word w} {src dst : ι} {R : Registers ι w} {scratch : List ι}
    (hdst : dst ∉ scratch) (hclean : Clean R scratch) : Clean (addTo g src dst R) scratch := by
  intro r hr
  have hrdst : r ≠ dst := fun h => hdst (h ▸ hr)
  rw [addTo_apply_of_ne hrdst]
  exact hclean r hr

open Function in
/-- Clean scratch is restored, and the output is XORed with the state after
exactly `2 ^ scratch.length` iterations of `f` from the input register. -/
theorem run_schedule_clean {ι : Type*} [DecidableEq ι] {w : ℕ}
    (f : Word w → Word w) {src dst : ι} {scratch : List ι} {R : Registers ι w}
    (h : (src :: dst :: scratch).Nodup) (hclean : Clean R scratch) :
    run f (schedule src dst scratch) R = addTo (f^[2 ^ scratch.length]) src dst R := by
  induction scratch generalizing src dst R with
  | nil => simp [schedule, run_singleton]
  | cons z scratch ih =>
    obtain ⟨hMid, hOut⟩ := child_nodup h
    have hsrcdst : src ≠ dst := fun heq => (List.nodup_cons.mp h).1 (by simp [heq])
    have hsrcz : src ≠ z := fun heq => (List.nodup_cons.mp hMid).1 (by simp [heq])
    have hzdst : z ≠ dst := fun heq => (List.nodup_cons.mp hOut).1 (by simp [heq])
    have hzscratch : z ∉ scratch := (List.nodup_cons.mp (List.nodup_cons.mp hMid).2).1
    have hdscratch : dst ∉ scratch := (List.nodup_cons.mp (List.nodup_cons.mp hOut).2).1
    let g := f^[2 ^ scratch.length]
    let R₁ := addTo g src z R
    let R₂ := addTo g z dst R₁
    have hclean₀ : Clean R scratch := fun r hr => hclean r (List.mem_cons_of_mem z hr)
    have hclean₁ : Clean R₁ scratch := clean_addTo hzscratch hclean₀
    have hclean₂ : Clean R₂ scratch := clean_addTo hdscratch hclean₁
    have hr₁ : run f (schedule src z scratch) R = R₁ := ih hMid hclean₀
    have hr₂ : run f (schedule z dst scratch) R₁ = R₂ := ih hOut hclean₁
    have hr₃ : run f (schedule src z scratch) R₂ = addTo g src z R₂ := ih hMid hclean₂
    have hz : R z = zeroWord w := hclean z (by simp)
    have hR₁z : R₁ z = g (R src) := by simp [R₁, hz]
    have hR₂z : R₂ z = g (R src) := by simpa only [R₂, addTo_apply_of_ne hzdst] using hR₁z
    have hR₂src : R₂ src = R src := by
      simp only [R₂, R₁, addTo_apply_of_ne hsrcdst, addTo_apply_of_ne hsrcz]
    have hR₂dst : R₂ dst = wordXor (R dst) (g (g (R src))) := by
      simp only [R₂, addTo_apply_dst, R₁, addTo_apply_of_ne hzdst.symm, hz, zero_wordXor]
    have hiter (x : Word w) : (f^[2 ^ (z :: scratch).length]) x = g (g x) := by
      simp only [List.length_cons, Nat.pow_succ, Nat.mul_two, Function.iterate_add_apply, g]
    simp only [schedule, run_append, hr₁, hr₂, hr₃]
    funext r
    by_cases hrz : r = z
    · subst r
      rw [addTo_apply_dst, hR₂z, hR₂src, wordXor_self, addTo_apply_of_ne hzdst, hz]
    · by_cases hrd : r = dst
      · subst r
        rw [addTo_apply_of_ne hzdst.symm, hR₂dst, addTo_apply_dst, hiter]
      · simp only [addTo_apply_of_ne hrz, addTo_apply_of_ne hrd, R₂, R₁]

def inputSlot (k : ℕ) : Fin (k + 2) := ⟨0, by omega⟩
def outputSlot (k : ℕ) : Fin (k + 2) := ⟨1, by omega⟩
def scratchSlots (k : ℕ) : List (Fin (k + 2)) := List.ofFn fun i : Fin k => ⟨i + 2, by omega⟩

@[simp] theorem scratchSlots_length (k : ℕ) : (scratchSlots k).length = k := by
  simp [scratchSlots]

theorem slots_nodup (k : ℕ) : (inputSlot k :: outputSlot k :: scratchSlots k).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, not_or, scratchSlots, List.mem_ofFn, List.nodup_ofFn]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    simp [inputSlot, outputSlot] at hv
  · rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    simp [inputSlot] at hv
  · rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    simp [outputSlot] at hv
  · intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp at hv
    omega

/-- Version with exactly `k + 2` addressable word registers. -/
def program (k : ℕ) : List (Command (Fin (k + 2))) :=
  schedule (inputSlot k) (outputSlot k) (scratchSlots k)

@[simp] theorem program_length (k : ℕ) : (program k).length = 3 ^ k := by
  simp [program, schedule_length]

@[simp] theorem program_reverse (k : ℕ) : (program k).reverse = program k :=
  schedule_reverse _ _ _

theorem program_command_ne (k : ℕ) {p : Command (Fin (k + 2))} (hp : p ∈ program k) :
    p.1 ≠ p.2 := schedule_command_ne (slots_nodup k) hp

theorem run_program_involutive {w : ℕ} (f : Word w → Word w) (k : ℕ) :
    Function.Involutive (run f (program k)) := run_schedule_involutive f (slots_nodup k)

open Function in
theorem run_program_clean {w : ℕ} (f : Word w → Word w) (k : ℕ)
    (R : Registers (Fin (k + 2)) w) (hclean : Clean R (scratchSlots k)) :
    run f (program k) R = addTo (f^[2 ^ k]) (inputSlot k) (outputSlot k) R := by
  simpa only [program, scratchSlots_length] using run_schedule_clean f (slots_nodup k) hclean

/-- The numeric value of a ternary word, with the most significant digit first. -/
def ternaryValue : (k : ℕ) → (Fin k → Fin 3) → ℕ
  | 0, _ => 0
  | k + 1, digits => (digits 0).val * 3 ^ k + ternaryValue k (fun i => digits i.succ)

private theorem ternary_digit_cases (d : Fin 3) : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by
  have hd := d.isLt
  omega

theorem ternaryValue_lt (k : ℕ) (digits : Fin k → Fin 3) : ternaryValue k digits < 3 ^ k := by
  induction k with
  | zero => simp [ternaryValue]
  | succ k ih =>
    have hTail := ih (fun i => digits i.succ)
    rcases ternary_digit_cases (digits 0) with hd | hd | hd <;>
      simp only [ternaryValue, Nat.pow_succ, hd, Nat.zero_mul, Nat.zero_add, Nat.one_mul] <;>
      omega

def ternaryDigits : (k : ℕ) → Fin (3 ^ k) → Fin k → Fin 3
  | 0, _ => Fin.elim0
  | k + 1, i =>
    have positive : 0 < 3 ^ k := Nat.pow_pos (by decide)
    Fin.cons ⟨i.val / 3 ^ k, (Nat.div_lt_iff_lt_mul positive).mpr (by
        simpa only [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3] using i.isLt)⟩
      (ternaryDigits k ⟨i.val % 3 ^ k, Nat.mod_lt _ positive⟩)

theorem ternaryValue_digits (k : ℕ) (i : Fin (3 ^ k)) : ternaryValue k (ternaryDigits k i) = i.val := by
  induction k with
  | zero => exact (Fin.val_eq_zero i).symm
  | succ k ih =>
    simp only [ternaryValue, ternaryDigits, Fin.cons_zero, Fin.cons_succ, ih]
    exact Nat.div_add_mod' _ _

/-- Read one ternary digit per level. The first and third blocks use the
same command list, so only the test for the middle digit is needed. -/
def commandWithDigits {ι : Type*} (src dst : ι) :
    (scratch : List ι) → (Fin scratch.length → Fin 3) → Command ι
  | [], _ => (src, dst)
  | z :: scratch, digits =>
    let tail := fun i : Fin scratch.length => digits i.succ
    if (digits 0).val = 1 then commandWithDigits z dst scratch tail
    else commandWithDigits src z scratch tail

theorem schedule_getElem?_ternaryValue {ι : Type*} (src dst : ι) (scratch : List ι)
    (digits : Fin scratch.length → Fin 3) :
    (schedule src dst scratch)[ternaryValue scratch.length digits]? =
      some (commandWithDigits src dst scratch digits) := by
  induction scratch generalizing src dst with
  | nil => rfl
  | cons z scratch ih =>
    let radix := 3 ^ scratch.length
    let tail := fun i : Fin scratch.length => digits i.succ
    let offset := ternaryValue scratch.length tail
    let left := schedule src z scratch
    let middle := schedule z dst scratch
    have hOffset : offset < radix := ternaryValue_lt _ _
    have hLeft : left.length = radix := schedule_length _ _ _
    have hMiddle : middle.length = radix := schedule_length _ _ _
    have hLeftOffset : offset < left.length := by omega
    have hMiddleOffset : offset < middle.length := by omega
    change (left ++ middle ++ left)[(digits 0).val * radix + offset]? =
      some (if (digits 0).val = 1 then commandWithDigits z dst scratch tail
        else commandWithDigits src z scratch tail)
    simp only [List.append_assoc]
    rcases ternary_digit_cases (digits 0) with hd | hd | hd
    · simp only [hd, Nat.zero_mul, Nat.zero_add, Nat.zero_ne_one, ite_false]
      rw [List.getElem?_append_left hLeftOffset]
      exact ih src z tail
    · simp only [hd, Nat.one_mul, ite_true]
      rw [List.getElem?_append_right (show left.length ≤ radix + offset by omega), hLeft,
        Nat.add_sub_cancel_left, List.getElem?_append_left hMiddleOffset]
      exact ih z dst tail
    · have hIndex : 2 * radix + offset = radix + (radix + offset) := by omega
      simp only [hd, show (2 : ℕ) ≠ 1 by decide, ite_false]
      rw [hIndex, List.getElem?_append_right (show left.length ≤ radix + (radix + offset) by omega),
        hLeft, Nat.add_sub_cancel_left,
        List.getElem?_append_right (show middle.length ≤ radix + offset by omega), hMiddle,
        Nat.add_sub_cancel_left]
      exact ih src z tail

/-- Random access to the schedule by the numeric step index. -/
def commandAt {ι : Type*} (src dst : ι) (scratch : List ι) (i : Fin (3 ^ scratch.length)) :
    Command ι := commandWithDigits src dst scratch (ternaryDigits scratch.length i)

theorem commandAt_eq_getElem {ι : Type*} (src dst : ι) (scratch : List ι)
    (i : Fin (3 ^ scratch.length)) :
    commandAt src dst scratch i = (schedule src dst scratch)[i.val]'(by
      rw [schedule_length]
      exact i.isLt) := by
  have h := schedule_getElem?_ternaryValue src dst scratch (ternaryDigits scratch.length i)
  rw [ternaryValue_digits, List.getElem?_eq_getElem (by simp [schedule_length])] at h
  exact (Option.some.inj h).symm

def programAt (k : ℕ) (i : Fin (3 ^ k)) : Command (Fin (k + 2)) :=
  commandAt (inputSlot k) (outputSlot k) (scratchSlots k)
    (Fin.cast (congrArg (3 ^ ·) (scratchSlots_length k).symm) i)

theorem programAt_eq_getElem (k : ℕ) (i : Fin (3 ^ k)) :
    programAt k i = (program k)[i.val]'(by simp) :=
  commandAt_eq_getElem (inputSlot k) (outputSlot k) (scratchSlots k) _

end PEqualNP.ReversiblePebble
