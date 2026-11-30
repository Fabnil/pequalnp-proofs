import RoundedBandPadding
import RoundedBandNegationLower
import HammingBandMonotoneCompiler
import NegationBudget
import MonotoneThresholdComposition

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.Outside.L_lib_1196
open PEqualNP.Outside.L_lib_1196.DervishBuild1196 (Build)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196.Build (Read)
open MinPlus (build_hamming_thresholds shared_read_variable shared_read_constant attach_monotone)

variable {m k r : ℕ}

private theorem weight_le (X : Fin m → Bool) : hammingWeight X ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Ignore the added inputs with a change of wires of zero gate cost. -/
def roundedBandLift (k : ℕ) (f : (Fin m → Bool) → Bool)
    (Y : Fin (roundedBandSize m k) → Bool) : Bool :=
  f (fun i => Y (i.castAdd _))

theorem roundedBandLift_monotone (k : ℕ) {f : (Fin m → Bool) → Bool}
    (mono : Monotone f) : Monotone (roundedBandLift k f) :=
  fun _ _ le => mono (fun i => le (i.castAdd _))

theorem roundedBandLift_cb (k : ℕ) {f : (Fin m → Bool) → Bool} {g : ℕ}
    (compiled : Cb (Fin m) g f) : Cb (Fin (roundedBandSize m k)) g (roundedBandLift k f) := by
  let wire (i : Fin m) : Fin (roundedBandSize m k) := i.castAdd _
  have built := Cb.comp (Cmp.wire wire) compiled
  change Cb (Fin (roundedBandSize m k)) g (fun v => f (fun i => v (wire i)))
  exact Cb.mono built (by simp)

@[simp] theorem roundedBandLift_value (k : ℕ) (f : (Fin m → Bool) → Bool)
    (X : Fin m → Bool) : roundedBandLift k f (roundedBandInput k X) = f X := by
  rw [roundedBandLift,roundedBandInput_recover]

/-- Build the padded word using shared complements of the thresholds of
the quotient of the original weight by k. Repetitions are wires. -/
theorem build_rounded_band_ports (positive : 0 < k) (budget : m/k < 2^r) :
    ∃ (s : Build (m+2)) (tap : Fin (roundedBandSize m k) → ℕ),
      s.cost ≤ m*(m-1)+4*(m/k) ∧ s.nots ≤ r ∧
      ∀ i, Read input s (tap i) (fun X => roundedBandInput k X i) := by
  obtain ⟨s,taps,sSize,sNots,reads⟩ := build_hamming_thresholds m
  let rank (X : Fin m → Bool) := hammingWeight X/k
  have rank_le (X : Fin m → Bool) : rank X ≤ m/k := Nat.div_le_div_right (weight_le X)
  let threshold (j : ℕ) := k*(j+1)-1
  have actual (j : ℕ) : threshold j+1 = k*(j+1) := by
    have h : 0 < k*(j+1) := Nat.mul_pos positive (Nat.zero_lt_succ _)
    exact Nat.sub_add_cancel h
  have weighted (j : ℕ) (live : j < m/k) :
      Read input s (taps (threshold j)) (fun X => Unary1196Fold.thresh (rank X) j) := by
    have within : k*(j+1) ≤ m :=
      (Nat.mul_le_mul_left k (Nat.succ_le_of_lt live)).trans (by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self _ _)
    have lt : threshold j < m := by have := actual j; omega
    have test := reads (threshold j) lt
    convert test using 1
    funext X
    apply Bool.eq_iff_iff.mpr
    change decide (j+1 ≤ rank X) = true ↔ decide (threshold j+1 ≤ hammingWeight X) = true
    simp only [decide_eq_true_eq,actual]
    change j+1 ≤ hammingWeight X/k ↔ k*(j+1) ≤ hammingWeight X
    rw [Nat.le_div_iff_mul_le positive, Nat.mul_comm (j+1) k]
  have length (X : Fin m → Bool) : (input X).length = m+2 := by simp [input]
  have zero : Read input s m (fun _ : Fin m → Bool => false) := by
    simpa using shared_read_constant s false
  obtain ⟨t,neg,_,tSize,tNots,inv⟩ := Unary1196Fold.invert length r (m/k) budget
    rank rank_le s m zero (taps ∘ threshold) weighted
  let j (a : Fin ((m/k)*k)) : Fin (m/k) :=
    (finProdFinEquiv.symm a : Fin (m/k) × Fin k).1
  let tap : Fin (roundedBandSize m k) → ℕ :=
    Fin.addCases Fin.val (Fin.addCases (fun a => neg (j a).val) (fun _ => m))
  refine ⟨t,tap,by omega,by omega,?_⟩
  intro i
  refine Fin.addCases (motive := fun i => Read input t (tap i) (fun X => roundedBandInput k X i))
    ?_ ?_ i
  · intro a
    simpa only [tap,Fin.addCases_left,roundedBandInput_raw] using shared_read_variable t a
  · intro a
    refine Fin.addCases (motive := fun a => Read input t (tap (Fin.natAdd m a))
      (fun X => roundedBandInput k X (Fin.natAdd m a))) ?_ ?_ a
    · intro b
      simp only [tap,Fin.addCases_right,Fin.addCases_left,roundedBandInput_block]
      convert inv (j b).val (j b).isLt using 1
      funext X
      change decide (hammingWeight X < k*((j b).val+1)) = !decide ((j b).val+1 ≤ rank X)
      have equivalent : hammingWeight X < k*((j b).val+1) ↔ ¬ ((j b).val+1 ≤ rank X) := by
        change hammingWeight X < k*((j b).val+1) ↔ ¬ ((j b).val+1 ≤ hammingWeight X/k)
        rw [Nat.not_le,Nat.div_lt_iff_lt_mul positive,Nat.mul_comm k]
      by_cases inside : (j b).val+1 ≤ rank X <;> simp [equivalent,inside]
    · intro b
      simpa only [tap,Fin.addCases_right,roundedBandInput_zero,Nat.add_zero,Bool.toNat_false] using
        shared_read_constant t false

/-- The negation budget for an encoder that keeps its original bits is
optimal, even when the gate budget of a competing encoder is unrestricted. -/
theorem rounded_band_encoder_exact_negations (positive : 0 < k) :
    (∃ (C : Circuit) (tap : Fin (roundedBandSize m k) → ℕ),
      Admissible m (m*(m-1)+4*(m/k)) C ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
      (∀ j, tap j < m+2+C.size) ∧
      ∀ X j, (C.wires (input X)).getD (tap j) false = roundedBandInput k X j) ↔
      m/k < 2^r := by
  constructor
  · rintro ⟨C,tap,fit,nots,_,correct⟩
    let raw : Fin m ↪ Fin (roundedBandSize m k) :=
      ⟨fun i => i.castAdd _, fun _ _ eq =>
        Fin.ext (congrArg (fun a : Fin (roundedBandSize m k) => a.val) eq)⟩
    have values (X : Fin m → Bool) :
        (fun j => (C.wires (input X)).getD (tap j) false) = roundedBandInput k X :=
      funext (correct X)
    have lower := band_padding_negation_lower positive C fit.1 tap raw
      (fun X i => (correct X (raw i)).trans (roundedBandInput_raw k X i))
      (fun X => values X ▸ roundedBandInput_inside positive X)
    exact lower.trans_le (Nat.pow_le_pow_right (by decide) nots)
  · intro cap
    obtain ⟨t,tap,small,nots,correct⟩ := build_rounded_band_ports positive cap
    have valid : t.circ.output < m+2+t.circ.size := by
      change 0 < m+2+t.gates.length
      omega
    exact ⟨t.circ,tap,⟨t.fan,t.back,valid,small⟩,nots,fun j => (correct j).1,
      fun X j => (correct j).2 X⟩

/-- A monotone circuit on the padded band transfers to a circuit on the
original inputs with at most r NOT gates. -/
theorem negation_compiles_of_rounded_band {a : ℕ} {f : (Fin m → Bool) → Bool}
    {F : (Fin (roundedBandSize m k) → Bool) → Bool}
    (positive : 0 < k) (budget : m/k < 2^r) (compiled : MonotoneComputes a F)
    (correct : ∀ Y, OnHammingBand (k*(m/k)) (k-1) Y → F Y = roundedBandLift k f Y) :
    NegationComputes (m*(m-1)+4*(m/k)+a) r f := by
  obtain ⟨A,fit,mono,meaning⟩ := compiled
  obtain ⟨s,tap,small,nots,wires⟩ := build_rounded_band_ports positive budget
  let port : Fin (roundedBandSize m k+2) → ℕ :=
    Fin.addCases tap (fun j => m+j.val)
  have readConst (j : Fin 2) :
      Read (input (v:=m)) s (m+j.val) (fun _ => decide (j.val=1)) := by
    fin_cases j
    · exact shared_read_constant s false
    · exact shared_read_constant s true
  have read (j : Fin (roundedBandSize m k+2)) :
      Read input s (port j) (fun (X : Fin m → Bool) =>
        Fin.addCases (roundedBandInput k X) (fun b : Fin 2 => decide (b.val=1)) j) := by
    refine Fin.addCases (motive := fun j => Read input s (port j) (fun X =>
      Fin.addCases (roundedBandInput k X) (fun b : Fin 2 => decide (b.val=1)) j)) ?_ ?_ j
    · intro i
      simpa only [port,Fin.addCases_left] using wires i
    · intro b
      simpa only [port,Fin.addCases_right] using readConst b
  obtain ⟨t,out,_,size,neg,answer⟩ := attach_monotone s port (fun j => (read j).1) A mono
  let C : Circuit := ⟨t.gates,out⟩
  have cap : t.cost ≤ m*(m-1)+4*(m/k)+a := by have := fit.2.2.2; omega
  refine ⟨C,⟨t.fan,t.back,answer.1,cap⟩,neg.trans_le nots,?_⟩
  intro X
  have ports :
      (List.ofFn fun j => (s.circ.wires (input X)).getD (port j) false) =
      input (roundedBandInput k X) := by
    rw [show (fun j => (s.circ.wires (input X)).getD (port j) false) =
      Fin.addCases (roundedBandInput k X) (fun b : Fin 2 => decide (b.val=1)) from
        funext (fun j => (read j).2 X), ofFn_addCases, input]
    rfl
  change (t.circ.wires (input X)).getD out false = f X
  rw [answer.2 X]
  change A.eval (List.ofFn fun j => (s.circ.wires (input X)).getD (port j) false) = f X
  rw [ports]
  have h := meaning (roundedBandInput k X)
  change A.eval (input (roundedBandInput k X)) = true ↔ F (roundedBandInput k X) = true at h
  rw [correct _ (roundedBandInput_inside positive X),roundedBandLift_value] at h
  cases aVal : A.eval (input (roundedBandInput k X)) <;> cases fVal : f X <;> simp_all

/-- A monotone ordinary function can trade circuit size for fewer NOT gates
by compiling its rounded-band lift. -/
theorem negation_compiles_monotone_via_band {g : ℕ} {f : (Fin m → Bool) → Bool}
    (positive : 0 < k) (budget : m/k < 2^r) (source : Cb (Fin m) g f) (mono : Monotone f) :
    NegationComputes (m*(m-1)+4*(m/k)+bandGateBudget (roundedBandSize m k) (k-1) g) r f := by
  have room : k*(m/k)+(k-1) ≤ roundedBandSize m k := by
    rw [roundedBandSize_eq m k positive]
    omega
  have monotone : HammingBandMonotone (k*(m/k)) (k-1) (roundedBandLift k f) :=
    fun _ _ _ _ le => roundedBandLift_monotone k mono le
  exact negation_compiles_of_rounded_band positive budget
    (monotone_compiles_hamming_band room (roundedBandLift_cb k source) monotone)
    (fun _ legal => bandExtension_eq_of_inside legal)

/-- A lower bound at a fixed NOT budget survives on the corresponding
central band, up to the cost of the rounding encoder. -/
theorem rounded_band_monotone_lower {a L : ℕ} {f : (Fin m → Bool) → Bool}
    {F : (Fin (roundedBandSize m k) → Bool) → Bool}
    (positive : 0 < k) (budget : m/k < 2^r)
    (hard : ∀ s, NegationComputes s r f → L ≤ s) (compiled : MonotoneComputes a F)
    (correct : ∀ Y, OnHammingBand (k*(m/k)) (k-1) Y → F Y = roundedBandLift k f Y) :
    L ≤ a+m*(m-1)+4*(m/k) := by
  have lower := hard _ (negation_compiles_of_rounded_band positive budget compiled correct)
  omega

end PEqualNP.ResolutionCover.SliceComparator
