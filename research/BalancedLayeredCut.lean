import LayeredIntervalVerifier

namespace PEqualNP.ResolutionCover.SliceComparator.LayeredCutGraph

open PEqualNP.Outside.L_lib_823 (Cb)

variable {m L e : ℕ} (G : LayeredCutGraph m L)

/-- Reserve one NOT to use the middle separator at the left terminal. -/
def nextIntervalBudget (bound : ℕ → ℕ) (m L e g : ℕ) : ℕ :=
  max g (bound (intervalPairBudget m L e g)+1)

def iteratedIntervalBudget (bound : ℕ → ℕ) (m L e : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | rounds+1, g =>
      iteratedIntervalBudget bound m L e rounds (nextIntervalBudget bound m L e g)

theorem endpointBudget_le_iterated (bound : ℕ → ℕ) (m L e rounds g : ℕ) :
    g ≤ iteratedIntervalBudget bound m L e rounds g := by
  induction rounds generalizing g with
  | zero => exact le_rfl
  | succ rounds ih =>
    exact (le_max_left _ _).trans (ih (nextIntervalBudget bound m L e g))

theorem intervalPairBudget_add_endpoints (m L e g : ℕ) :
    intervalPairBudget m L e g = intervalPairBudget m L e 0 + 2*g := by
  unfold intervalPairBudget intervalVerifierGateBudget
  omega

/-- With a linear separator bound the recurrence grows by only a
constant factor per split round. -/
theorem iteratedIntervalBudget_of_linear (bound : ℕ → ℕ) (C m L e rounds g : ℕ)
    (linear : ∀ u, bound u ≤ C*u) :
    intervalPairBudget m L e 0 + iteratedIntervalBudget bound m L e rounds g + 1 ≤
      (2*C+2)^rounds * (intervalPairBudget m L e 0+g+1) := by
  let D := intervalPairBudget m L e 0
  change D + iteratedIntervalBudget bound m L e rounds g + 1 ≤
    (2*C+2)^rounds * (D+g+1)
  induction rounds generalizing g with
  | zero => simp [iteratedIntervalBudget]
  | succ rounds ih =>
    let next := nextIntervalBudget bound m L e g
    have boundAt := linear (intervalPairBudget m L e g)
    rw [intervalPairBudget_add_endpoints] at boundAt
    change bound (D+2*g) ≤ C*(D+2*g) at boundAt
    have next_le : next ≤ C*(D+2*g)+g+1 := by
      unfold next nextIntervalBudget
      rw [intervalPairBudget_add_endpoints]
      change max g (bound (D+2*g)+1) ≤ C*(D+2*g)+g+1
      exact max_le (by omega) (by omega)
    have step : D+next+1 ≤ (2*C+2)*(D+g+1) := by
      calc
        _ ≤ D+(C*(D+2*g)+g+1)+1 := Nat.add_le_add_right (Nat.add_le_add_left next_le D) 1
        _ ≤ _ := by nlinarith [Nat.zero_le (C*D),Nat.zero_le D,Nat.zero_le C,Nat.zero_le g]
    calc
      _ = D+iteratedIntervalBudget bound m L e rounds next+1 := rfl
      _ ≤ (2*C+2)^rounds*(D+next+1) := ih next
      _ ≤ (2*C+2)^rounds*((2*C+2)*(D+g+1)) := Nat.mul_le_mul_left _ step
      _ = _ := by rw [pow_succ,mul_assoc]

private theorem cb_intervalShortCut (lo j : Fin (L+1)) {p q : LayeredWord m → Bool} {g : ℕ}
    (first : Cb (Fin m) g p) (last : Cb (Fin m) g q) :
    Cb (Fin m) (g+1) (intervalShortCut lo p q j) := by
  by_cases atLo : j = lo
  · exact (first.mono (Nat.le_succ g)).congr (fun x => by simp [intervalShortCut,atLo])
  · exact last.not.congr (fun x => by simp [intervalShortCut,atLo])

private theorem cb_intervalCutGlue (mid j : Fin (L+1)) {s : LayeredWord m → Bool}
    {cL cR : Fin (L+1) → LayeredWord m → Bool} {g : ℕ}
    (chosen : Cb (Fin m) g s) (left : ∀ i, Cb (Fin m) g (cL i))
    (right : ∀ i, Cb (Fin m) g (cR i)) :
    Cb (Fin m) g (intervalCutGlue mid s cL cR j) := by
  rcases lt_trichotomy j mid with earlier | rfl | later
  · simpa [intervalCutGlue,earlier,ne_of_lt earlier] using left j
  · simpa [intervalCutGlue] using chosen
  · simpa [intervalCutGlue,not_lt_of_ge later.le,ne_of_gt later] using right j

/-- Each round cuts every remaining interval at its midpoint. Endpoints
already found are reused; gluing adds no gates to an individual layer. -/
theorem intervalCut_of_verifierBudget (bound : ℕ → ℕ)
    (oracle : HasVerifierSeparatorBudget bound)
    (edges : ∀ j : Fin L, Cb (Fin m ⊕ Fin m) e
      (fun X => G.edge j (X ∘ Sum.inl) (X ∘ Sum.inr)))
    (rounds : ℕ) {lo hi : Fin (L+1)} {p q : LayeredWord m → Bool} {g : ℕ}
    (order : lo ≤ hi) (gap : hi.val-lo.val ≤ 2^rounds)
    (safe : ¬ G.HasIntervalPath lo hi p q)
    (first : Cb (Fin m) g p) (last : Cb (Fin m) g q) :
    ∃ c, G.IntervalCut lo hi p q c ∧
      ∀ i, Cb (Fin m) (iteratedIntervalBudget bound m L e rounds g+1) (c i) := by
  have range : lo.val ≤ hi.val := order
  induction rounds generalizing lo hi p q g with
  | zero =>
    have short : hi.val ≤ lo.val+1 := by simp only [pow_zero] at gap; omega
    exact ⟨_,G.intervalShortCut_valid order short safe,fun i => cb_intervalShortCut lo i first last⟩
  | succ rounds ih =>
    by_cases short : hi.val ≤ lo.val+1
    · refine ⟨_,G.intervalShortCut_valid order short safe,fun i => ?_⟩
      exact (cb_intervalShortCut lo i first last).mono
        (Nat.add_le_add_right (endpointBudget_le_iterated bound m L e _ g) 1)
    · let mid : Fin (L+1) := ⟨(lo.val+hi.val)/2,by have := hi.isLt; omega⟩
      have left : lo ≤ mid := by change lo.val ≤ (lo.val+hi.val)/2; omega
      have right : mid ≤ hi := by change (lo.val+hi.val)/2 ≤ hi.val; omega
      have leftGap : mid.val-lo.val ≤ 2^rounds := by
        change (lo.val+hi.val)/2-lo.val ≤ 2^rounds
        rw [pow_succ] at gap
        omega
      have rightGap : hi.val-mid.val ≤ 2^rounds := by
        change hi.val-(lo.val+hi.val)/2 ≤ 2^rounds
        rw [pow_succ] at gap
        omega
      obtain ⟨s,accept,reject,compiled⟩ :=
        G.intervalSeparator_of_verifierBudget bound oracle left right safe first last edges
      obtain ⟨safeLeft,safeRight⟩ := G.intervalCut_split_safe accept reject
      let next := nextIntervalBudget bound m L e g
      have old_le : g ≤ next := le_max_left _ _
      have mid_le : bound (intervalPairBudget m L e g)+1 ≤ next := le_max_right _ _
      have nextS : Cb (Fin m) next s := compiled.mono (by omega)
      obtain ⟨cL,cutL,cbL⟩ := ih left leftGap safeLeft (first.mono old_le)
        (compiled.not.mono mid_le) (show lo.val ≤ mid.val from left)
      obtain ⟨cR,cutR,cbR⟩ := ih right rightGap safeRight nextS
        (last.mono old_le) (show mid.val ≤ hi.val from right)
      have enough : next ≤ iteratedIntervalBudget bound m L e rounds next+1 :=
        (endpointBudget_le_iterated bound m L e rounds next).trans (Nat.le_succ _)
      exact ⟨_,G.intervalCutGlue_valid left right cutL cutR,
        fun j => cb_intervalCutGlue mid j (nextS.mono enough) cbL cbR⟩

/-- The least number of split rounds needed for an explicit depth. -/
def roundsForDepth (L : ℕ) : ℕ :=
  if L ≤ 1 then 0 else (L-1).log2+1

theorem depth_le_pow_rounds (L : ℕ) : L ≤ 2^(roundsForDepth L) := by
  by_cases short : L ≤ 1
  · simp [roundsForDepth,short]
  · have below : L-1 < 2^((L-1).log2+1) := Nat.lt_log2_self
    rw [roundsForDepth,ite_eq_right short]
    omega

theorem layeredGraphCut_of_verifierBudget (bound : ℕ → ℕ)
    (oracle : HasVerifierSeparatorBudget bound) {g : ℕ}
    (first : Cb (Fin m) g G.start) (last : Cb (Fin m) g G.finish)
    (edges : ∀ j : Fin L, Cb (Fin m ⊕ Fin m) e
      (fun X => G.edge j (X ∘ Sum.inl) (X ∘ Sum.inr))) (safe : ¬ G.HasFullPath) :
    ∃ c, LayeredGraphCut G c ∧
      ∀ i, Cb (Fin m) (iteratedIntervalBudget bound m L e (roundsForDepth L) g+1) (c i) := by
  have noPath : ¬ G.HasIntervalPath 0 (Fin.last L) G.start G.finish :=
    fun witness => safe (G.hasIntervalPath_full_iff.mp witness)
  have gap : (Fin.last L).val - (0 : Fin (L+1)).val ≤ 2^(roundsForDepth L) := by
    simpa using depth_le_pow_rounds L
  obtain ⟨c,cut,compiled⟩ :=
    G.intervalCut_of_verifierBudget bound oracle edges _ (Fin.zero_le _) gap noPath first last
  exact ⟨c,G.intervalCut_full_iff.mp cut,compiled⟩

end PEqualNP.ResolutionCover.SliceComparator.LayeredCutGraph
