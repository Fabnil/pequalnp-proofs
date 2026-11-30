import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {ι κ : Type}

/-- The extra wires record whether the count has reached one or two. -/
private def scanFlags (count : ℕ) (x : ι → Bool) : ι ⊕ Bool → Bool :=
  Sum.elim x (fun duplicate => if duplicate then decide (2 ≤ count) else decide (1 ≤ count))

private def scanStep (wire : κ → ι) (j : κ) (state : ι ⊕ Bool → Bool) : ι ⊕ Bool → Bool :=
  let bit := state (.inl (wire j))
  let seen := state (.inr false)
  let dupe := state (.inr true)
  Sum.elim (fun i => state (.inl i)) (fun duplicate =>
    if duplicate then dupe || (seen && bit) else seen || bit)

private theorem scanStep_flags (wire : κ → ι) (j : κ) (count : ℕ) (x : ι → Bool) :
    scanStep wire j (scanFlags count x) = scanFlags (count + (x (wire j)).toNat) x := by
  funext i
  cases i with
  | inl i => rfl
  | inr flag =>
    cases flag <;> cases bit : x (wire j) <;> apply Bool.eq_iff_iff.mpr
    all_goals simp [scanStep,scanFlags,bit,Bool.toNat,Bool.or_eq_true]
    omega

private theorem scanFlags_fold (ports : List κ) (wire : κ → ι) (x : ι → Bool) (count : ℕ) :
    ports.foldl (fun acc j => scanStep wire j acc) (scanFlags count x) =
      scanFlags (count + (ports.filter (fun j => x (wire j))).length) x := by
  induction ports generalizing count with
  | nil => simp
  | cons j rest ih =>
    rw [List.foldl_cons,scanStep_flags,ih]
    congr 1
    cases bit : x (wire j) <;> simp [bit,Bool.toNat,Nat.add_assoc,Nat.add_comm]

private theorem cmp_scanStep (wire : κ → ι) (j : κ) :
    Cmp (ι ⊕ Bool) (ι ⊕ Bool) 3 (scanStep wire j) := by
  have keep := Cmp.wire (Sum.inl : ι → ι ⊕ Bool)
  have bit := Cb.var (.inl (wire j) : ι ⊕ Bool)
  have seen := Cb.var (.inr false : ι ⊕ Bool)
  have dupe := Cb.var (.inr true : ι ⊕ Bool)
  have combined := Cmp.pair (Cmp.pair keep (seen.or bit)) (dupe.or (seen.and bit))
  let out : ι ⊕ Bool → (ι ⊕ Unit) ⊕ Unit :=
    Sum.elim (fun i => .inl (.inl i)) (fun flag => if flag then .inr () else .inl (.inr ()))
  refine (combined.comp (Cmp.wire out)).congr ?_
  intro state i
  cases i with
  | inl i => rfl
  | inr flag => cases flag <;> rfl

private theorem cmp_scanFlags_zero : Cmp ι (ι ⊕ Bool) 1 (fun x => scanFlags 0 x) := by
  let out : ι ⊕ Bool → ι ⊕ Unit := Sum.map id (fun _ => ())
  have passFalse := Cmp.keep (Cb.const (ι := ι) false)
  refine (passFalse.comp (Cmp.wire out)).congr ?_
  intro x i
  cases i with
  | inl i => rfl
  | inr flag => cases flag <;> rfl

/-- Check that exactly one list occurrence is high. Repeated ports are counted as written. -/
theorem cb_exactlyOneList (ports : List κ) (wire : κ → ι) :
    Cb ι (4*ports.length+4) (fun x => decide ((ports.filter (fun j => x (wire j))).length = 1)) := by
  have scanned := cmp_scanFlags_zero.comp (Cmp.foldl ports (scanStep wire) (fun j _ => cmp_scanStep wire j))
  have accept := (Cb.var (.inr false : ι ⊕ Bool)).and (Cb.var (.inr true : ι ⊕ Bool)).not
  refine (Cb.comp scanned accept).mono (by omega) |>.congr ?_
  intro x
  let final := ports.foldl (fun acc j => scanStep wire j acc) (scanFlags 0 x)
  change (final (.inr false) && !(final (.inr true))) = _
  dsimp only [final]
  rw [scanFlags_fold,Nat.zero_add]
  let count := (ports.filter (fun j => x (wire j))).length
  change (decide (1 ≤ count) && !(decide (2 ≤ count))) = decide (count = 1)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
