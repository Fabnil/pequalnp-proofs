import MinPlusBooleanWireLift

namespace PEqualNP.ResolutionCover.MinPlus

open MonotoneReal (bitValue)

noncomputable def littleEndian (bits : List ℝ) : ℝ :=
  bits.foldr (fun digit rest => 2*rest+digit) 0

private theorem littleEndian_nat {width : ℕ} (n : ℕ) (fits : n < 2^width) :
    littleEndian (List.ofFn fun i : Fin width => bitValue (n.testBit i.val)) = (n:ℝ) := by
  induction width generalizing n with
  | zero =>
    have h : n = 0 := by simpa using fits
    simp [h,littleEndian]
  | succ width ih =>
    have small : n/2 < 2^width := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa only [pow_succ] using fits)
    have low : bitValue (n.testBit 0) = ((n%2 : ℕ):ℝ) := by
      have digit : (n.testBit 0).toNat = n%2 := by
        rw [Nat.toNat_testBit]
        simp
      rw [← digit]
      cases n.testBit 0 <;> simp [bitValue]
    rw [List.ofFn_succ]
    change 2 * littleEndian (List.ofFn (fun i : Fin width => bitValue (n.testBit i.val.succ))) +
      bitValue (n.testBit 0) = _
    simp only [Nat.testBit_succ, ih (n/2) small, low]
    exact_mod_cast (show 2*(n/2)+n%2 = n by omega)

theorem littleEndian_bitVec {width : ℕ} (v : BitVec width) :
    littleEndian (List.ofFn fun i : Fin width => bitValue (v.getLsbD i.val)) = (v.toNat : ℝ) :=
  littleEndian_nat v.toNat v.isLt

variable {V : Type} {s : ℕ}

/-- Read a word in least-significant-bit order with two additions per bit.
The prefix is shared by all of the bit taps. -/
theorem exists_min_plus_binary_value (P : Circuit V s) (digits : List (Fin s))
    (bounded : P.BoundedConstants 1) :
    ∃ (t : ℕ) (Q : Circuit V t) (embed : Fin s → Fin t),
      t = s+1+2*digits.length ∧ Q.BoundedConstants 1 ∧
      (∀ w i, Q.eval w (embed i) = P.eval w i) ∧
      ∀ w, Q.eval w Q.output = littleEndian (digits.map (P.eval w)) := by
  induction digits with
  | nil =>
    refine ⟨s+1,P.appendGate (.constant 0),Fin.castSucc,by simp,?_,?_,?_⟩
    · apply P.boundedConstants_appendGate _ bounded
      simp
    · intro w i
      simp
    · intro w
      change (P.appendGate (.constant 0)).eval w (Fin.last s) = littleEndian []
      simp [littleEndian]
  | cons digit rest ih =>
    obtain ⟨t,R,embed,size,bound,same,correct⟩ := ih
    let twice := R.appendGate (.add R.output R.output)
    let Q := twice.appendGate (.add (Fin.last t) (embed digit).castSucc)
    have twiceBound : twice.BoundedConstants 1 := by
      apply R.boundedConstants_appendGate _ bound
      simp
    refine ⟨t+2,Q,fun i => (embed i).castSucc.castSucc,?_,?_,?_,?_⟩
    · simp only [List.length_cons]
      omega
    · apply twice.boundedConstants_appendGate _ twiceBound
      simp
    · intro w i
      simpa only [Q,twice,Circuit.eval_appendGate_previous] using same w i
    · intro w
      change Q.eval w (Fin.last (t+1)) = _
      simp only [Q,twice,Circuit.eval_appendGate_last,Circuit.eval_appendGate_previous,
        same,correct,List.map_cons,littleEndian,List.foldr_cons]
      ring

end PEqualNP.ResolutionCover.MinPlus
