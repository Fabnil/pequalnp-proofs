import RationalThresholdCompiler
import IntegerCliqueProbe

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.MetaComplexity (HasCircuitSize)
open PEqualNP.MonotoneMatching (Edge)
open PerfectCover (Triple perfectCNF)
open ExplicitReal BinaryWeights

/-- A size bound for an explicit listing of sparse rational gates.
Charging for indices can only enlarge this bound on the actual encoding. -/
structure DescriptionBound {V : Type} {s : ℕ} (C : ExplicitReal.Circuit V s) (S : ℕ) : Prop where
  gates : s≤S
  references : C.readCount≤S
  denominatorBits : (C.parameters.map (fun a => a.den.log2+1)).sum≤S
  numeratorAbs : ∀ a ∈ C.parameters, a.num.natAbs≤2^S

/-- A description bound S yields a quadratic word-width bound. -/
theorem DescriptionBound.wordWidth_le {V : Type} {s S : ℕ} {C : ExplicitReal.Circuit V s}
    (size : DescriptionBound C S) (t : ℕ) :
    fractionMagnitudeBits s S (2*S+1) 1 t+1≤(3*S+1)*S+t+3 := by
  unfold fractionMagnitudeBits rationalMagnitudeBits
  have mult := Nat.mul_le_mul_left (S+(2*S+1)) size.gates
  have sum : S+(2*S+1) = 3*S+1 := by omega
  rw [sum] at mult ⊢
  omega

private theorem DescriptionBound.denom_pow {V : Type} {s S : ℕ} {C : ExplicitReal.Circuit V s}
    (size : DescriptionBound C S) : C.commonDenom ≤ 2^S := by
  exact (denominators_prod_le_two_pow C.parameters (fun a => a.den.log2+1)
    (fun a _ => Nat.le_of_lt Nat.lt_log2_self)).trans
    (Nat.pow_le_pow_right (by decide : 0<2) size.denominatorBits)

private theorem DescriptionBound.coeff_pow {V : Type} {s S : ℕ} {C : ExplicitReal.Circuit V s}
    (size : DescriptionBound C S) : C.CoeffBound ((2^S:ℕ):ℝ) := by
  intro g bias terms form
  have bound {a : ℚ} (member : a ∈ (C.gates g).parameters) : |(a:ℝ)| ≤ ((2^S:ℕ):ℝ) :=
    (abs_ratCast_le_num_natAbs a).trans (by exact_mod_cast size.numeratorAbs a (C.mem_parameters g member))
  constructor
  · exact bound (by simp [form, Gate.parameters])
  · intro a member
    apply bound
    rw [form, Gate.parameters]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,member,rfl⟩)

private theorem DescriptionBound.base_pow {V : Type} {s S : ℕ} {C : ExplicitReal.Circuit V s}
    (size : DescriptionBound C S) :
    magnitudeBase C (2^S)≤2^(2*S+1) := by
  have small : C.readCount+2 ≤ 2^(S+1) := by
    have hs : S+2 ≤ 2^(S+1) := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=S+1))
    exact (Nat.add_le_add_right size.references 2).trans hs
  unfold magnitudeBase
  rw [show 2*S+1 = S+(S+1) by omega, pow_add]
  exact Nat.mul_le_mul_left _ small

/-- The word encoding of a weight 1 or 2 reads a constant or one edge bit. -/
theorem cmp_encode_oneTwoProbe {V U : Type} [Fintype V] (w : ℕ)
    (wires : V → Bool ⊕ U) :
    Cmp U (InputBits V w) (Fintype.card V*(w+1)*6)
      (fun x => encodeIntInput w (oneTwoIntProbe wires x)) := by
  have localBit (p : InputBits V w) :
      Cb U 6 (fun x => encodeIntInput w (oneTwoIntProbe wires x) p) := by
    cases form : wires p.1 with
    | inl flag =>
      apply Cb.congr (Cb.mono (Cb.const (ι:=U)
        ((BitVec.ofInt (w+1) (if flag then 2 else 1)).getLsbD p.2.val)) (by decide))
      intro x
      simp [encodeIntInput, oneTwoIntProbe, enabled, form]
    | inr e =>
      have read := Cb.mux (Cb.var (ι:=U) e)
        (Cb.const ((BitVec.ofInt (w+1) 2).getLsbD p.2.val))
        (Cb.const ((BitVec.ofInt (w+1) 1).getLsbD p.2.val))
      apply Cb.congr read
      intro x
      cases hx : x e <;> simp [encodeIntInput, oneTwoIntProbe, enabled, form, hx]
  simpa only [InputBits, Fintype.card_prod, Fintype.card_fin] using Cmp.ofBits localBit

/-- Extract a circuit when the typed Boolean inputs have fixed raw addresses. -/
theorem hasCircuitSize_of_bit_taps {ι : Type} {m size : ℕ} {test : (ι → Bool) → Bool}
    (address : ι → Fin m) (compiled : Cb ι size test) :
    HasCircuitSize m (fun x => test (fun i => x (address i))) (size+1) := by
  obtain ⟨gates, outs, legal, _, count, _, reads⟩ :=
    Cmp.extract compiled m (fun i => (address i).val) (fun i => (address i).isLt.trans (Nat.lt_succ_self _))
  refine ⟨⟨gates,outs ()⟩, legal, count, ?_⟩
  intro x
  change ((⟨gates,outs ()⟩ : PEqualNP.CircuitLowerBounds.Circuit).wires (List.ofFn x)).getD (outs ()) false = _
  rw [reads (outs ()) (List.ofFn x) (by simp) ()]
  have same : (fun i => (List.ofFn x ++ [false]).getD (address i).val false) =
      fun i => x (address i) := by
    funext i
    have before : (address i).val < (List.ofFn x).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left before]
    simp [(address i).isLt]
  rw [same]

/-- Bind the optimizer's inputs to constants or Boolean input wires and test
its output against an explicitly described rational threshold. -/
theorem cb_oneTwo_fraction {V U : Type} [Fintype V] {s : ℕ}
    (wires : V → Bool ⊕ U) (C : ExplicitReal.Circuit V s) (S t : ℕ)
    (size : DescriptionBound C S) (p : ℤ) (q : ℕ) (pos : 0<q)
    (num : p.natAbs≤2^t) (den : q≤2^t) :
    let w := fractionMagnitudeBits s S (2*S+1) 1 t
    ∃ test, Cb U (Fintype.card V*(w+1)*6+wordThresholdCost (C.integerize C.commonDenom) w) test ∧
      ∀ x, test x = true ↔ (p:ℝ)/(q:ℝ) ≤ eval C (oneTwoProbe wires x) C.output := by
  let w := fractionMagnitudeBits s S (2*S+1) 1 t
  obtain ⟨test, compiled, agreement⟩ := compile_fraction_threshold C (2^S) 2 S (2*S+1) 1 t
    (Nat.succ_le_of_lt (Nat.two_pow_pos _)) (by decide) size.coeff_pow
    size.denom_pow size.base_pow (by decide) C.output p q pos num den
  refine ⟨_, Cb.comp (cmp_encode_oneTwoProbe w wires) compiled, ?_⟩
  intro x
  have bounded (i : V) : (oneTwoIntProbe wires x i).natAbs≤2 := by
    cases hv : enabled wires x i <;> simp [oneTwoIntProbe, hv]
  rw [agreement (oneTwoIntProbe wires x) bounded, cast_oneTwoIntProbe, decide_eq_true_eq]

/-- On the fixed high-girth boards, an explicit rational optimizer yields
a Boolean circuit for the corresponding clique slice, ready for composition
with an edge encoder. -/
theorem clique_one_two_cb_transfer {n : ℕ} (k : Fin (n+1)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (q : ℕ),
      Fintype.card (Edge n)≤B.card ∧ B.card≤5880*2^h*(n+1)^2 ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card≤3) ∧
      Satisfiable (perfectCNF B) ∧ 0<q ∧ q≤B.card ∧
      ∀ (s : ℕ) (C : ExplicitReal.Circuit ↥B s) (S t : ℕ), DescriptionBound C S →
        (4*(q:ℤ)-1).natAbs≤2^t → 2≤2^t → ∀ ε : ℝ, ε<1/2 →
        ApproximatesOneTwo B (fun w => eval C w C.output) ε →
        let w := fractionMagnitudeBits s S (2*S+1) 1 t
        Cb (Edge n) (B.card*(w+1)*6+wordThresholdCost (C.integerize C.commonDenom) w)
          (cliqueDecision k) := by
  classical
  obtain ⟨B, wires, q, lower, upper, girth, degree, possible, qPos, balanced, reads⟩ :=
    clique_one_two_threshold_board k h hTwo
  have cover_le : q≤B.card := (balanced 0).symm ▸ Finset.card_image_le
  refine ⟨B, q, lower, upper, girth, degree, possible, qPos, cover_le, ?_⟩
  intro s C S t size pWidth qWidth ε small approx
  let p : ℤ := 4*(q:ℤ)-1
  obtain ⟨test, wired, agreement⟩ :=
    cb_oneTwo_fraction wires C S t size p 2 (by decide) pWidth qWidth
  have decision : Cb (Edge n) _ (cliqueDecision k) := Cb.congr wired (by
    intro x
    have threshold : (p:ℝ)/((2:ℕ):ℝ) = 2*(q:ℝ)-1/2 := by
      dsimp [p]
      push_cast
      ring
    rw [Bool.eq_iff_iff, agreement, threshold, cliqueDecision_true]
    exact reads (fun w => eval C w C.output) ε small approx x)
  simpa only [Fintype.card_coe] using decision

/-- Extract a raw fan-in-two witness for a clique slice with fixed edge addresses. -/
theorem clique_one_two_boolean_transfer {n : ℕ} (k : Fin (n+1)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (q : ℕ),
      Fintype.card (Edge n)≤B.card ∧ B.card≤5880*2^h*(n+1)^2 ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card≤3) ∧
      Satisfiable (perfectCNF B) ∧ 0<q ∧ q≤B.card ∧
      ∀ (s : ℕ) (C : ExplicitReal.Circuit ↥B s) (S t : ℕ), DescriptionBound C S →
        (4*(q:ℤ)-1).natAbs≤2^t → 2≤2^t → ∀ ε : ℝ, ε<1/2 →
        ApproximatesOneTwo B (fun w => eval C w C.output) ε →
        ∀ (m : ℕ) (inputAt : Edge n → Fin m),
          let w := fractionMagnitudeBits s S (2*S+1) 1 t
          HasCircuitSize m (fun x => cliqueDecision k (fun e => x (inputAt e)))
            (B.card*(w+1)*6+wordThresholdCost (C.integerize C.commonDenom) w+1) := by
  obtain ⟨B, q, lower, upper, girth, degree, possible, qPos, qLe, transfer⟩ :=
    clique_one_two_cb_transfer k h hTwo
  refine ⟨B, q, lower, upper, girth, degree, possible, qPos, qLe, ?_⟩
  intro s C S t size pWidth qWidth ε small approx m inputAt
  exact hasCircuitSize_of_bit_taps inputAt (transfer s C S t size pWidth qWidth ε small approx)

end PEqualNP.ResolutionCover.RationalSimulation
