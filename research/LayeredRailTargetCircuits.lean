import LayeredRailTarget
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp cmp_counter cnt)

variable {n m L p : ℕ}

private abbrev CounterInput (n : ℕ) := Fin n ⊕ (Fin (n+1) × Fin (n+1))

private def countedInput (X : Fin n → Bool) : CounterInput n → Bool :=
  Sum.elim X (fun ij => decide (cnt X ij.1.val = ij.2.val))

private theorem countedInput_raw (X : Fin n → Bool) : countedInput X ∘ Sum.inl = X := rfl

private def weightMaskBudget (n : ℕ) : ℕ := (n+1)*2+1

private def weightMask (keep : ℕ → Bool) (u : CounterInput n → Bool) : Bool :=
  decide (∃ j : Fin (n+1), keep j.val = true ∧ u (.inr (Fin.last n,j)) = true)

/-- The counter is one-hot and the mask selects any fixed set of weights. -/
private theorem weightMask_countedInput (keep : ℕ → Bool) (X : Fin n → Bool) :
    weightMask keep (countedInput X) = keep (hammingWeight X) := by
  have count : cnt X (Fin.last n).val = hammingWeight X := by
    unfold cnt hammingWeight
    congr 1
    ext i
    simp
  apply Bool.eq_iff_iff.mpr
  simp only [weightMask,countedInput,Sum.elim_inr,count,decide_eq_true_eq]
  constructor
  · rintro ⟨j,kept,atWeight⟩
    simpa only [atWeight] using kept
  · intro kept
    have bound : hammingWeight X ≤ n := by
      simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => X i = true)
    exact ⟨⟨hammingWeight X,by omega⟩,kept,rfl⟩

private theorem cb_weightMask (keep : ℕ → Bool) :
    Cb (CounterInput n) (weightMaskBudget n) (weightMask keep) := by
  let branch (j : Fin (n+1)) (u : CounterInput n → Bool) : Bool :=
    if keep j.val = true then u (.inr (Fin.last n,j)) else false
  have compiled (j : Fin (n+1)) : Cb (CounterInput n) 1 (branch j) := by
    by_cases kept : keep j.val = true
    · simpa only [branch,ite_eq_left kept] using
        (Cb.var (ι:=CounterInput n) (.inr (Fin.last n,j))).mono (Nat.zero_le 1)
    · simpa only [branch,ite_eq_right kept] using Cb.const (ι:=CounterInput n) false
  have joined := Cb.bigOr compiled
  rw [Fintype.card_fin] at joined
  apply joined.congr
  intro u
  apply Bool.eq_iff_iff.mpr
  simp only [weightMask,decide_eq_true_eq]
  constructor
  · rintro ⟨j,accepted⟩
    by_cases kept : keep j.val = true
    · exact ⟨j,kept,by simpa [branch,kept] using accepted⟩
    · simp [branch,kept] at accepted
  · rintro ⟨j,kept,accepted⟩
    exact ⟨j,by simpa [branch,kept] using accepted⟩

private def guardedCheckBudget (n g : ℕ) : ℕ := weightMaskBudget n+g+2

private def guardedCheck (keep : ℕ → Bool) (check : (CounterInput n → Bool) → Bool)
    (u : CounterInput n → Bool) : Bool :=
  !(weightMask keep u) || check u

private theorem cb_guardedCheck (keep : ℕ → Bool) {g : ℕ}
    {check : (CounterInput n → Bool) → Bool} (compiled : Cb (CounterInput n) g check) :
    Cb (CounterInput n) (guardedCheckBudget n g) (guardedCheck keep check) :=
  ((cb_weightMask keep).not.or compiled).mono (by unfold guardedCheckBudget; omega)

private theorem guardedCheck_countedInput (keep : ℕ → Bool)
    (check : (CounterInput n → Bool) → Bool) (X : Fin n → Bool) :
    guardedCheck keep check (countedInput X) = true ↔
      (keep (hammingWeight X) = true → check (countedInput X) = true) := by
  rw [guardedCheck,weightMask_countedInput]
  cases keep (hammingWeight X) <;> simp

theorem cb_layerOneHot (j : Fin (L+1)) :
    Cb (Fin (2*m*(L+1)+p)) (5*m+1) (fun X => decide (layerOneHot (m:=m) (p:=p) j X)) := by
  let opposed (i : Fin m) (X : LayerRailWord m L p) : Bool :=
    xor (X (layerDataPort j i 0)) (X (layerDataPort j i 1))
  have wires (i : Fin m) : Cb (Fin (2*m*(L+1)+p)) 4 (opposed i) :=
    (Cb.var (layerDataPort j i 0)).xor (Cb.var (layerDataPort j i 1))
  have compiled := Cb.bigAnd wires
  rw [Fintype.card_fin] at compiled
  apply (compiled.mono (by omega)).congr
  intro X
  have opposite (a b : Bool) : xor a b = true ↔ a = !b := by cases a <;> cases b <;> decide
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro accepted
    have each := @of_decide_eq_true (∀ i : Fin m, opposed i X = true)
      Fintype.decidableForallFintype accepted
    exact decide_eq_true (fun i => (opposite _ _).mp (each i))
  · intro accepted
    have each : layerOneHot j X := of_decide_eq_true accepted
    exact @decide_eq_true (∀ i : Fin m, opposed i X = true)
      Fintype.decidableForallFintype (fun i => (opposite _ _).mpr (each i))

private def liveBankMask (m L j w : ℕ) : Bool :=
  decide (m ≤ w ∧ w ≤ railStateWeight m L ∧ (2*m)*j ≤ w ∧ w ≤ railEdgeWeight m j)

private def layerRailChecksBudget (n m L g h e : ℕ) : ℕ :=
  guardedCheckBudget n g+guardedCheckBudget n h+
    ((L+1)*(guardedCheckBudget n (5*m+1)+1)+1)+
    (L*(guardedCheckBudget n e+1)+1)+3

def layerRailTargetBudget (m L p g h e : ℕ) : ℕ :=
  let n := 2*m*(L+1)+p
  (n+1)*((n+1)*6)+(layerRailChecksBudget n m L g h e+weightMaskBudget n+4)

/-- Share one counter among the endpoint, live-bank, transition and parity checks. -/
theorem cb_layerRailTarget (G : LayeredCutGraph m L) {g h e : ℕ}
    (start : Cb (Fin m) g G.start) (finish : Cb (Fin m) h G.finish)
    (edges : ∀ i : Fin L, Cb (Fin m ⊕ Fin m) e
      (fun X => G.edge i (X ∘ Sum.inl) (X ∘ Sum.inr))) :
    Cb (Fin (2*m*(L+1)+p)) (layerRailTargetBudget m L p g h e) (layerRailTarget (p:=p) G) := by
  classical
  let n := 2*m*(L+1)+p
  let startTest := guardedCheck (fun w => decide (w = m))
    (fun u : CounterInput n → Bool => G.start (layerDecode (p:=p) (0 : Fin (L+1)) (u ∘ Sum.inl)))
  let finishTest := guardedCheck (fun w => decide (w = railStateWeight m L))
    (fun u : CounterInput n → Bool => G.finish (layerDecode (p:=p) (Fin.last L) (u ∘ Sum.inl)))
  let bankTest (j : Fin (L+1)) := guardedCheck (liveBankMask m L j.val)
    (fun u : CounterInput n → Bool => decide (layerOneHot (m:=m) (p:=p) j (u ∘ Sum.inl)))
  let edgeTest (i : Fin L) := guardedCheck (fun w => decide (w = railEdgeWeight m i.val))
    (fun u : CounterInput n → Bool =>
      G.edge i (layerDecode (p:=p) i.castSucc (u ∘ Sum.inl)) (layerDecode (p:=p) i.succ (u ∘ Sum.inl)))
  have startGate : Cb (CounterInput n) (guardedCheckBudget n g) startTest :=
    cb_guardedCheck _ (Cmp.sel (ι:=CounterInput n)
      (fun j => Sum.inl (layerDataPort (p:=p) (0 : Fin (L+1)) j 1)) start)
  have finishGate : Cb (CounterInput n) (guardedCheckBudget n h) finishTest :=
    cb_guardedCheck _ (Cmp.sel (ι:=CounterInput n)
      (fun j => Sum.inl (layerDataPort (p:=p) (Fin.last L) j 1)) finish)
  have bankGate (j : Fin (L+1)) : Cb (CounterInput n) (guardedCheckBudget n (5*m+1)) (bankTest j) :=
    cb_guardedCheck _ (Cmp.sel Sum.inl (cb_layerOneHot (p:=p) (m:=m) j))
  have edgeGate (i : Fin L) : Cb (CounterInput n) (guardedCheckBudget n e) (edgeTest i) := by
    let wire : Fin m ⊕ Fin m → CounterInput n :=
      Sum.elim (fun j => .inl (layerDataPort i.castSucc j 1)) (fun j => .inl (layerDataPort i.succ j 1))
    exact cb_guardedCheck _ (Cmp.sel wire (edges i))
  let checks (u : CounterInput n → Bool) : Bool :=
    ((startTest u && finishTest u) && decide (∀ j, bankTest j u = true)) &&
      decide (∀ i, edgeTest i u = true)
  have tape : Cb (CounterInput n) (layerRailChecksBudget n m L g h e) checks := by
    have banks := Cb.bigAnd bankGate
    have transitions := Cb.bigAnd edgeGate
    rw [Fintype.card_fin] at banks transitions
    have joined := ((startGate.and finishGate).and banks).and transitions
    apply (joined.mono (S':=layerRailChecksBudget n m L g h e) (by unfold layerRailChecksBudget; omega)).congr
    intro u
    apply Bool.eq_iff_iff.mpr
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq]
  have odd := cb_weightMask (n:=n) (fun w => decide (w%2=1))
  apply (Cb.comp ((cmp_counter n n).keep) (tape.xor odd)).congr
  intro X
  change xor (checks (countedInput X)) (weightMask (fun w => decide (w%2=1)) (countedInput X)) =
    layerRailTarget G X
  rw [weightMask_countedInput]
  have agreement : checks (countedInput X) = true ↔ layerRailLegal G X := by
    simp only [checks,startTest,finishTest,bankTest,edgeTest,Bool.and_eq_true,decide_eq_true_eq,
      guardedCheck_countedInput,liveBankMask,layerRailLegal,railBankLive,and_assoc,and_imp]
    simp only [countedInput_raw]
  have checked : checks (countedInput X) = decide (layerRailLegal G X) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using agreement)
  rw [checked]
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight X) with even | odd
  · by_cases legal : layerRailLegal G X <;> simp [layerRailTarget,legal,even]
  · by_cases legal : layerRailLegal G X <;> simp [layerRailTarget,legal,odd]

end PEqualNP.ResolutionCover.SliceComparator
