import SignedWireCopyLower

namespace PEqualNP.ResolutionCover.SliceComparator.IntervalSeparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

private def someTrue {n : ℕ} (x : Word (Fin n)) : Bool := decide (∃ i, x i = true)

private theorem cb_someTrue (n : ℕ) : Cb (Fin (n+1)) n someTrue := by
  induction n with
  | zero =>
    have raw : Cb (Fin (0+1)) 0 (fun x => x 0) := Cb.var 0
    apply Cb.congr raw
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [someTrue, decide_eq_true_eq]
    exact ⟨fun h => ⟨0,h⟩, fun ⟨i,hi⟩ => by fin_cases i; exact hi⟩
  | succ n ih =>
    have previous : Cb (Fin (n+1+1)) n (fun x => someTrue (fun i => x i.castSucc)) :=
      Cmp.sel (fun i : Fin (n+1) => i.castSucc) ih
    have latest : Cb (Fin (n+1+1)) 0 (fun x => x (Fin.last (n+1))) := Cb.var _
    apply Cb.congr (previous.or latest)
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [someTrue, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi⟩ | h)
      · exact ⟨i.castSucc,hi⟩
      · exact ⟨Fin.last _,h⟩
    · rintro ⟨i,hi⟩
      refine Fin.lastCases (motive := fun j => x j = true → _) ?_ (fun j => ?_) i hi
      · exact Or.inr
      · exact fun h => Or.inl ⟨j,h⟩

/-- One bit toggles the disjunction of all remaining bits. -/
def xorOr (n : ℕ) (x : Word (Fin (n+1) ⊕ Unit)) : Bool :=
  xor (x (.inr ())) (someTrue (fun i => x (.inl i)))

theorem cb_xorOr (n : ℕ) : Cb (Fin (n+1) ⊕ Unit) (n+4) (xorOr n) := by
  have toggle : Cb (Fin (n+1) ⊕ Unit) 0 (fun x => x (.inr ())) := Cb.var _
  have rest : Cb (Fin (n+1) ⊕ Unit) n (fun x => someTrue (fun i => x (.inl i))) :=
    Cmp.sel Sum.inl (cb_someTrue n)
  apply Cb.congr ((toggle.xor rest).mono (by omega))
  intro x
  rfl

private def testWord {n : ℕ} (toggle : Bool) (on : Option (Fin (n+1))) : Word (Fin (n+1) ⊕ Unit) :=
  Sum.elim (fun i => decide (on = some i)) (fun _ => toggle)

@[simp] private theorem xorOr_testWord_none {n : ℕ} (b : Bool) :
    xorOr n (testWord b none) = b := by
  cases b <;> simp [xorOr, someTrue, testWord]

@[simp] private theorem xorOr_testWord_some {n : ℕ} (b : Bool) (i : Fin (n+1)) :
    xorOr n (testWord b (some i)) = !b := by
  have witness : ∃ j : Fin (n+1), i = j := ⟨i,rfl⟩
  cases b <;> simp [xorOr, someTrue, testWord, witness]

private theorem testWord_bitStep {n : ℕ} (b : Bool) (i : Fin (n+1)) :
    BitStep (.inl i) (testWord b none) (testWord b (some i)) := by
  constructor
  · simp [testWord]
  · simp [testWord]
  · intro j different
    cases j with
    | inl k =>
      have h : i ≠ k := fun eq => different (congrArg Sum.inl eq.symm)
      simp [testWord, h]
    | inr _ => rfl

private theorem testWord_toggleStep {n : ℕ} (on : Option (Fin (n+1))) (u : Unit) :
    BitStep (.inr u) (testWord false on) (testWord true on) := by
  constructor
  · rfl
  · rfl
  · intro j different
    cases j with
    | inl _ => rfl
    | inr v => cases v; cases u; exact (different rfl).elim

theorem xorOr_binate (n : ℕ) : Binate (xorOr n) := by
  intro i
  cases i with
  | inl j => exact ⟨⟨_, _, testWord_bitStep false j, by simp, by simp⟩,
      ⟨_, _, testWord_bitStep true j, by simp, by simp⟩⟩
  | inr u => exact ⟨⟨_, _, testWord_toggleStep none u, by simp, by simp⟩,
      ⟨_, _, testWord_toggleStep (some 0) u, by simp, by simp⟩⟩

theorem xorOr_intervals_require {n s : ℕ} {D : Ports (Fin (n+1) ⊕ Unit) → Bool}
    (valid : Separates (Positive fun x => xorOr n x = true)
      (Negative fun x => xorOr n x = false) D)
    (compiled : Cb ((Fin (n+1) ⊕ Unit) ⊕ (Fin (n+1) ⊕ Unit)) s D) :
    2*(n+2) ≤ s+1 := by
  simpa [Fintype.card_sum] using cb_budget_ge_of_binate (xorOr_binate n) valid compiled

end PEqualNP.ResolutionCover.SliceComparator.IntervalSeparator
