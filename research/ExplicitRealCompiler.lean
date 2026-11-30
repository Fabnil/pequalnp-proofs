import SparseRealInverter
import ExplicitSuffix
import PEqualNP.Outside.L_meta_9022

namespace PEqualNP.ResolutionCover.ExplicitReal.DualRail

open PEqualNP.MetaComplexity (HasCircuitSize)
open PEqualNP.Outside.L_meta_9022_aux.DualB (dualRail)
open MonotoneReal (bitValue)

private theorem initialValues_of_rails {n s : ℕ} {V : Type}
    (P : Circuit V s) (bit dual : Fin n → Fin s) (w : V → ℝ) (b : Fin n → Bool)
    (rails : ∀ i, eval P w (bit i) = bitValue (b i) ∧ eval P w (dual i) = bitValue (!(b i))) :
    initialValues P (Fin.addCases bit dual : Fin (n+n) → Fin s) w =
      (List.ofFn b ++ List.ofFn fun i => !b i).map bitValue := by
  unfold initialValues
  rw [List.ofFn_add]
  simp only [List.map_append, List.map_ofFn]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext i
    change eval P w (Fin.addCases bit dual (i.castAdd n)) = bitValue (b i)
    rw [Fin.addCases_left]
    exact (rails i).1
  · apply congrArg List.ofFn
    funext i
    rw [Fin.addCases_right]
    exact (rails i).2

/-- A given Boolean evaluator on n selectors compiles to a sparse explicit
real circuit on the two-choice weights. It uses all its NOTs in the shared
inverter prefix, and two fixed-operation suffix gates per Boolean gate. -/
theorem exists_explicit_two_choice_circuit (n d g : ℕ) (span : Fin n → ℕ)
    (positive : ∀ i, 0 < span i) (enough : n+1≤2^d)
    (f : (Fin n → Bool) → Bool) (small : HasCircuitSize n f g) :
    ∃ (s : ℕ) (C : Circuit (Fin n) s),
      s ≤ 5*n+4*d+2*g+5 ∧ C.readCount ≤ 9*n+9*d+4*g+4 ∧ C.notGates.card = d ∧
      (∀ (b : Fin n → Bool) a, a ∈ C.notGates →
        eval C (twoChoiceInput span b) a = 0 ∨ eval C (twoChoiceInput span b) a = 1) ∧
      ∀ b : Fin n → Bool, eval C (twoChoiceInput span b) C.output = bitValue (f b) := by
  obtain ⟨s, P, bit, dual, size, refs, notCount, _, _, boolNots, rails⟩ :=
    exists_sparse_two_choice_inverter n d span positive enough
  obtain ⟨code, out, len, output⟩ :=
    exists_minMax_suffix_of_hasLitSize (dualRail n g f small)
  let taps : Fin (n+n) → Fin s := Fin.addCases bit dual
  have refBound := readCount_graft_le P taps code out
  have notBound := card_notGates_graft P taps code out
  refine ⟨s+1+code.length, graft P taps code out, by omega, by omega,
    notBound.trans notCount, ?_, ?_⟩
  · intro b a member
    rw [notGates_graft P taps code out] at member
    obtain ⟨old, oldMem, rfl⟩ := Finset.mem_map.mp member
    change eval (graft P taps code out) (twoChoiceInput span b) (prefixLoc code.length old) = 0 ∨
      eval (graft P taps code out) (twoChoiceInput span b) (prefixLoc code.length old) = 1
    simpa only [eval_graft_prefix] using boolNots b old oldMem
  · intro b
    rw [eval_graft_output, initialValues_of_rails P bit dual _ b (rails b)]
    exact output b

end PEqualNP.ResolutionCover.ExplicitReal.DualRail
