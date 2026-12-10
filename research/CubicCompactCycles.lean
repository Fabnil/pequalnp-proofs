import Mathlib

namespace PEqualNP.Research.CubicCompactCycles

open scoped BigOperators

structure Boundary where
  work : Nat
  good : Bool
  scratch : Bool
  deriving DecidableEq

/-- Exact packet action on the compact boundary; the supplied bit is written for the next packet. -/
def packet (mode fresh : Bool) (s : Boundary) : Boundary :=
  let fired := s.good && s.scratch
  ⟨s.work + (mode && fired).toNat, mode ^^ fired, fresh⟩

def ready (s : Boundary) : Prop := (s.good && s.scratch) = false

def parityPacket (tap : Nat → Bool) (mode colour : Bool) (s : Boundary) : Boundary :=
  let t := packet mode false s
  { t with scratch := colour ^^ tap t.work }

/-- The raw order of the mode bits for slot addresses `00, 01, 10, 11` is `1,0,0,1`. -/
def candidateCycle (tap : Nat → Bool) (colour : Bool) (s : Boundary) : Boundary :=
  parityPacket tap true colour
    (parityPacket tap false colour
      (parityPacket tap false colour (parityPacket tap true colour s)))

theorem candidateCycle_exact (tap : Nat → Bool) (colour : Bool) {s : Boundary} (hs : ready s) :
    let passed := colour ^^ tap s.work
    let target := s.work + passed.toNat
    candidateCycle tap colour s = ⟨target, !passed, colour ^^ tap target⟩ := by
  unfold ready at hs
  simp only [candidateCycle, parityPacket, packet, hs, Bool.and_false, Bool.toNat_false,
    add_zero, Bool.true_xor, Bool.false_xor, Bool.not_false, Bool.true_and, Bool.false_and]
  cases colour <;> cases h : tap s.work <;> simp [h]

theorem candidateCycle_ready (tap : Nat → Bool) (colour : Bool) {s : Boundary} (hs : ready s) :
    ready (candidateCycle tap colour s) := by
  rw [candidateCycle_exact tap colour hs]
  unfold ready
  cases colour <;> cases h : tap s.work <;> simp [h]

def runCandidates (tap : Nat → Bool) : List Bool → Boundary → Boundary
  | [], s => s
  | c :: cs, s => runCandidates tap cs (candidateCycle tap c s)

def logicalRun (tap : Nat → Bool) : List Bool → Nat → Nat
  | [], w => w
  | c :: cs, w => logicalRun tap cs (w + (c ^^ tap w).toNat)

theorem runCandidates_agrees (tap : Nat → Bool) (colours : List Bool) {s : Boundary} (hs : ready s) :
    (runCandidates tap colours s).work = logicalRun tap colours s.work ∧
      ready (runCandidates tap colours s) := by
  induction colours generalizing s with
  | nil => exact ⟨rfl, hs⟩
  | cons colour colours ih =>
    rw [runCandidates, logicalRun]
    have hc := candidateCycle_ready tap colour hs
    obtain ⟨hw, hr⟩ := ih hc
    refine ⟨hw.trans ?_, hr⟩
    rw [candidateCycle_exact tap colour hs]

/-- Two challenges, with scratch colours `[a,b,b,0]` on those same four slots. -/
def twoTestCycle (a b : Bool) (s : Boundary) : Boundary :=
  packet true false (packet false b (packet false b (packet true a s)))

theorem twoTestCycle_exact (a b : Bool) {s : Boundary} (hs : ready s) :
    twoTestCycle a b s = ⟨s.work + (a && b).toNat, !(a && b), false⟩ ∧ ready (twoTestCycle a b s) := by
  unfold ready at hs
  unfold twoTestCycle packet
  cases a <;> cases b <;> simp [hs, ready]

def runPackets : List (Bool × Bool) → Boundary → Boundary
  | [], s => s
  | (mode, fresh) :: rest, s => runPackets rest (packet mode fresh s)

/-- The mode and fresh scratch are evaluated at the current challenge address.
The scratch consumed by the packet was written at the previous address. -/
def twoQuadraticChallengeWord (p₁ p₂ : Bool) : List (Bool × Bool) :=
  [(true, false), (false, !(p₁ ^^ p₂)), (true, !p₁), (false, !p₂),
    (false, !p₂), (true, !p₁), (false, !(p₁ ^^ p₂)), (true, false)]

theorem twoQuadraticChallengeWord_exact (p₁ p₂ : Bool) {s : Boundary} (hs : s.scratch = false) :
    runPackets (twoQuadraticChallengeWord p₁ p₂) s =
      ⟨s.work + ((!p₁) && (!p₂)).toNat, true, false⟩ := by
  cases p₁ <;> cases p₂ <;> simp [runPackets, twoQuadraticChallengeWord, packet, hs]

/-- With complementary scratch inputs, two packets rearm without moving the work.
The second consumed bit is the complement of the first, not of its own fresh output. -/
theorem safe_padding_pair (colour last : Bool) (s : Boundary) :
    packet true last (packet false (!colour) {s with scratch := colour}) =
      ⟨s.work, true, last⟩ := by
  cases colour <;> simp [packet]

theorem affine_mode_constant_on_parallel_face {Stage Slot : Type}
    (offset : Stage → Bool) (free : Slot → Bool) (validation padding : Stage)
    (hzero : ∀ slot, (offset validation ^^ free slot) = false) :
    ∀ slot, (offset padding ^^ free slot) = (offset padding ^^ offset validation) := by
  intro slot
  have h := hzero slot
  cases hav : offset validation <;> cases hfree : free slot <;> simp_all

theorem execution_merges_if_work_preserved {w : Nat} (b₀ b₁ fresh : Bool)
    (hs : (packet true fresh ⟨w, true, b₁⟩).work = w) :
    packet true fresh ⟨w, false, b₀⟩ = packet true fresh ⟨w, true, b₁⟩ := by
  cases b₁
  · simp [packet]
  · simp [packet] at hs

theorem second_execution_can_move (s : Boundary) (fresh : Bool)
    (hs : (packet true true s).work = s.work) :
    (packet true fresh (packet true true s)).work = s.work + 1 := by
  have hb : (s.good && s.scratch) = false := by
    cases h : (s.good && s.scratch)
    · rfl
    · simp [packet, h] at hs
  simp [packet, hb]

def residual (tap : Nat → Bool) (mode colour : Bool) (r : Nat) : Nat :=
  2 * (r / 2) + mode.toNat + (decide (r % 2 = 1) && (colour ^^ tap (r / 2))).toNat

theorem residual_ordered (tap : Nat → Bool) (mode colour : Bool) :
    Monotone (residual tap mode colour) := by
  intro r t hrt
  unfold residual
  by_cases hq : r / 2 = t / 2
  · rw [hq]
    have hp : r % 2 ≤ t % 2 := by omega
    by_cases hr : r % 2 = 1
    · have ht : t % 2 = 1 := by omega
      simp [hr, ht]
    · simp [hr]
  · have hn : r / 2 < t / 2 := by omega
    have hb (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
    have h := hb (decide (r % 2 = 1) && (colour ^^ tap (r / 2)))
    omega

theorem residual_shift_complement (tap : Nat → Bool) (halfPeriod : Nat)
    (hperiod : ∀ w, tap (w + halfPeriod) = !tap w) (mode colour : Bool) (r : Nat) :
    residual tap mode (!colour) (r + 2 * halfPeriod) = residual tap mode colour r + 2 * halfPeriod := by
  unfold residual
  rw [show (r + 2 * halfPeriod) / 2 = r / 2 + halfPeriod by omega,
    show (r + 2 * halfPeriod) % 2 = r % 2 by omega, hperiod]
  have hx : (!colour ^^ !tap (r / 2)) = (colour ^^ tap (r / 2)) := by
    cases colour <;> cases tap (r / 2) <;> decide
  rw [hx]
  omega

def opposite (word : List (Bool × Bool)) : List (Bool × Bool) :=
  word.map fun (mode, colour) => (mode, !colour)

def runResidual (tap : Nat → Bool) : List (Bool × Bool) → Nat → Nat
  | [], r => r
  | (mode, colour) :: rest, r => runResidual tap rest (residual tap mode colour r)

theorem runResidual_ordered (tap : Nat → Bool) (word : List (Bool × Bool)) :
    Monotone (runResidual tap word) := by
  induction word with
  | nil => exact monotone_id
  | cons pair word ih => exact ih.comp (residual_ordered tap pair.1 pair.2)

theorem runResidual_shift_complement (tap : Nat → Bool) (halfPeriod : Nat)
    (hperiod : ∀ w, tap (w + halfPeriod) = !tap w) (word : List (Bool × Bool)) (r : Nat) :
    runResidual tap (opposite word) (r + 2 * halfPeriod) = runResidual tap word r + 2 * halfPeriod := by
  induction word generalizing r with
  | nil => rfl
  | cons head word ih =>
    rcases head with ⟨mode, colour⟩
    simp only [opposite, List.map_cons, runResidual]
    rw [residual_shift_complement tap halfPeriod hperiod]
    exact ih _

theorem no_reset_across_halfPeriod (tap : Nat → Bool) (halfPeriod : Nat) (hpos : 0 < halfPeriod)
    (hperiod : ∀ w, tap (w + halfPeriod) = !tap w) (word : List (Bool × Bool))
    (lo hi target : Nat) (hgap : lo + 2 * halfPeriod ≤ hi) :
    ¬ (runResidual tap word lo = target ∧ runResidual tap (opposite word) hi = target) := by
  rintro ⟨hlo, hhi⟩
  have hc := runResidual_shift_complement tap halfPeriod hperiod word lo
  have horder := runResidual_ordered tap (opposite word) hgap
  rw [hc, hlo, hhi] at horder
  omega

private def probeDot {dimension : Nat} (row point : Fin dimension → ZMod 2) : ZMod 2 :=
  ∑ i, row i * point i

private theorem probeDot_sub {dimension : Nat} (u v z : Fin dimension → ZMod 2) :
    probeDot (u - v) z = probeDot u z - probeDot v z := by
  simp [probeDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem fewer_probes_miss_a_nonzero_linear_form {dimension count : Nat} (hd : count < dimension)
    (point : Fin count → Fin dimension → ZMod 2) :
    ∃ row : Fin dimension → ZMod 2, row ≠ 0 ∧ ∀ i, probeDot row (point i) = 0 := by
  let read (row : Fin dimension → ZMod 2) : Fin count → ZMod 2 := fun i => probeDot row (point i)
  have hno : ¬ Function.Injective read := by
    intro hinj
    have hcard := Fintype.card_le_of_injective read hinj
    have hcount : (2 : Nat) ^ dimension ≤ 2 ^ count := by
      simpa [Fintype.card_fun, ZMod.card] using hcard
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide) hd)) hcount
  rw [Function.Injective] at hno
  push Not at hno
  obtain ⟨u, v, he, hne⟩ := hno
  refine ⟨u - v, sub_ne_zero.mpr hne, fun i => ?_⟩
  rw [probeDot_sub]
  exact sub_eq_zero.mpr (congrFun he i)

#print axioms candidateCycle_exact
#print axioms runCandidates_agrees
#print axioms twoTestCycle_exact
#print axioms twoQuadraticChallengeWord_exact
#print axioms safe_padding_pair
#print axioms affine_mode_constant_on_parallel_face
#print axioms execution_merges_if_work_preserved
#print axioms second_execution_can_move
#print axioms no_reset_across_halfPeriod
#print axioms fewer_probes_miss_a_nonzero_linear_form

end PEqualNP.Research.CubicCompactCycles
