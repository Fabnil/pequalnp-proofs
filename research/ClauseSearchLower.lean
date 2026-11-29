namespace ClauseSearchLower

open PEqualNP.CircuitLowerBounds PEqualNP.ProofComplexity
open ClauseSearchCircuitCells ClauseSearchAffineMass

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def flat {b : ℕ} (S : Finset (Fin b → ZMod 2)) : ℕ :=
  sSup {d : ℕ | ∃ (U : Submodule (ZMod 2) (Fin b → ZMod 2)) (y : Fin b → ZMod 2),
    Module.finrank (ZMod 2) U = d ∧ ∀ u ∈ U, y + u ∈ S}

omit [Fintype V] [DecidableEq V] in
private theorem codeRank {b : ℕ} (S : Finset (Fin b → ZMod 2))
    (U : Submodule (ZMod 2) (V → ZMod 2)) (M : (V → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2))
    (y : Fin b → ZMod 2) (valid : ∀ u ∈ U, y + M u ∈ S) :
    Module.finrank (ZMod 2) (LinearMap.range (M.comp U.subtype)) ≤ flat S := by
  have bdd : BddAbove {d : ℕ | ∃ (W : Submodule (ZMod 2) (Fin b → ZMod 2)) (a : Fin b → ZMod 2),
      Module.finrank (ZMod 2) W = d ∧ ∀ u ∈ W, a + u ∈ S} := by
    refine ⟨b, ?_⟩
    rintro d ⟨W, _, rfl, _⟩
    simpa using Submodule.finrank_le W
  apply le_csSup bdd
  refine ⟨LinearMap.range (M.comp U.subtype), y, rfl, ?_⟩
  intro u hu
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hu
  exact valid v.val v.property

/-- The combined nonlinear, message-flat, and maximum-list budget controls
the accuracy exponent whenever the underlying CNF has the specified PC
degree lower bound. -/
theorem accuracyLeNonlinearBudget {n b : ℕ} (F : Set (Clause V)) (H : Circuit)
    (shape : ∀ g ∈ H.gates, Shape g) (order : Fin n → V) (pick : Fin b → ℕ) (T w : ℕ)
    (nonlinear : nl H.gates ≤ T) (S : Finset (Fin b → ZMod 2))
    (out : (Fin b → ZMod 2) → Finset (Clause V)) (cap : (Fin b → ZMod 2) → ℕ)
    (allowed : ∀ x, message H order pick x ∈ S)
    (lists : ∀ y ∈ S, (out y).card ≤ cap y ∧ ∀ cl ∈ out y, cl ∈ F ∧ cl.card ≤ w)
    (noRefutation : ¬ PCRefutable (cnfSystem F) (T + flat S + w * S.sup cap))
    (R h : ℕ) (ratio : 1 ≤ R) (μ : (V → Bool) → ℝ) (nonnegative : ∀ x, 0 ≤ μ x)
    (positive : 0 < ∑ x, μ x) (smooth : ∀ x v, μ x ≤ (R : ℝ) * μ (Function.update x v (!(x v))))
    (bad : Finset (V → Bool))
    (includes : ∀ x, (∀ cl ∈ out (message H order pick x), ClauseSat (asBools x) cl) → asBools x ∈ bad)
    (accurate : (2 : ℝ)^h * (∑ x ∈ bad, μ x) ≤ ∑ x, μ x) :
    h ≤ Nat.clog 2 (R+1) * (T + flat S + S.sup cap) := by
  classical
  obtain ⟨cells, origin, U, M, codim, partition, agrees⟩ := circuitPartition H shape order pick
  let offset i := message H order pick (origin i)
  let word i (x : V → ZMod 2) := offset i + M i (x-origin i)
  have rank (i) (hi : i ∈ cells) :
      Module.finrank (ZMod 2) (LinearMap.range ((M i).comp (U i).subtype)) ≤ flat S := by
    apply codeRank S (U i) (M i) (offset i)
    intro u hu
    have identity : origin i + u - origin i = u := by abel
    have fromCircuit := agrees i hi (origin i + u) (by rwa [identity])
    rw [identity] at fromCircuit
    rw [← fromCircuit]
    exact allowed _
  have codeAllowed i (hi : i ∈ cells) x (hx : x-origin i ∈ U i) : word i x ∈ S := by
    have eq : message H order pick x = word i x := agrees i hi x hx
    exact eq ▸ allowed x
  have width i (hi : i ∈ cells) x (hx : x-origin i ∈ U i) :
      ∀ cl ∈ out (word i x), cl ∈ F ∧ cl.card ≤ w := (lists _ (codeAllowed i hi x hx)).2
  have capacity i (hi : i ∈ cells) x (hx : x-origin i ∈ U i) : (out (word i x)).card ≤ S.sup cap :=
    (lists _ (codeAllowed i hi x hx)).1.trans (Finset.le_sup (codeAllowed i hi x hx))
  have fails : ¬ (∀ i ∈ cells, ∀ x, x-origin i ∈ U i →
      ∃ cl ∈ out (word i x), ¬ ClauseSat (asBools x) cl) := fun exactSearch =>
    noRefutation (ClauseSearchPC.refuteFromPiecewiseMessages F cells origin U offset M out
      T (flat S) w (S.sup cap) (fun i hi => (codim i hi).trans nonlinear) rank partition
        width capacity exactSearch)
  push Not at fails
  obtain ⟨i, hi, x, hx, sat⟩ := fails
  obtain ⟨W, dimension, staysBad⟩ :=
    ClauseSearchPC.cosetAroundFailure (origin i) x (U i) (M i) (out (word i x)) hx sat
  have allBad (z : V → ZMod 2) (hz : z-x ∈ W) : asBools z ∈ bad := by
    obtain ⟨inCell, wordSame, sat⟩ := staysBad z hz
    apply includes z
    rw [agrees i hi z inCell, wordSame]
    exact sat
  have estimate := accuracyLeCodimension W x R h ratio μ nonnegative positive smooth bad allBad accurate
  refine estimate.trans (Nat.mul_le_mul_left _ (dimension.trans ?_))
  exact Nat.add_le_add (Nat.add_le_add ((codim i hi).trans nonlinear) (rank i hi)) (capacity i hi x hx)

omit [Fintype V] [DecidableEq V] in
private theorem satisfiableSmallList (F : Set (Clause V)) (clauses : Finset (Clause V)) (w : ℕ)
    (width : ∀ cl ∈ clauses, cl ∈ F ∧ cl.card ≤ w)
    (noRefutation : ¬ PCRefutable (cnfSystem F) (w * clauses.card)) :
    ∃ x : V → Bool, ∀ cl ∈ clauses, ClauseSat x cl := by
  classical
  by_contra no
  have refuted := ClauseSearchPC.refuteFromIndicators F ({()} : Finset Unit)
    (fun _ => (1 : ClauseSearchPC.Poly V)) (fun _ => clauses) 0 w clauses.card
    (by simp) (fun _ _ => width) (fun _ _ => le_rfl) (by simp) (by
      intro _ _ x _
      have noInput : ¬ ∀ cl ∈ clauses, ClauseSat (asBools x) cl := fun yes => no ⟨_, yes⟩
      push Not at noInput
      obtain ⟨cl, mem, failed⟩ := noInput
      exact ⟨cl, mem, (ClauseSearchPC.clauseFalse cl x).mpr failed⟩)
  exact noRefutation (by simpa using refuted)

/-- Both list budgets give the lower half of the search tradeoff whenever
the CNF is known to have sufficiently high PC degree at small budgets. -/
theorem accuracyLeMinimumBudget {n b : ℕ} (F : Set (Clause V)) (H : Circuit)
    (shape : ∀ g ∈ H.gates, Shape g) (order : Fin n → V) (pick : Fin b → ℕ) (T w C size : ℕ)
    (widthPositive : 1 ≤ w) (constantPositive : 1 ≤ C) (nonlinear : nl H.gates ≤ T)
    (S : Finset (Fin b → ZMod 2)) (out : (Fin b → ZMod 2) → Finset (Clause V))
    (cap : (Fin b → ZMod 2) → ℕ) (allowed : ∀ x, message H order pick x ∈ S)
    (lists : ∀ y ∈ S, (out y).card ≤ cap y ∧ ∀ cl ∈ out y, cl ∈ F ∧ cl.card ≤ w)
    (degree : ∀ B, C*B < size → ¬ PCRefutable (cnfSystem F) (w*B))
    (R h : ℕ) (ratio : 1 ≤ R) (μ : (V → Bool) → ℝ) (nonnegative : ∀ x, 0 ≤ μ x)
    (positive : 0 < ∑ x, μ x) (smooth : ∀ x v, μ x ≤ (R : ℝ) * μ (Function.update x v (!(x v))))
    (bad : Finset (V → Bool))
    (includes : ∀ x, (∀ cl ∈ out (message H order pick (asField x)), ClauseSat x cl) → x ∈ bad)
    (accurate : (2 : ℝ)^h * (∑ x ∈ bad, μ x) ≤ ∑ x, μ x) :
    min (size * Nat.clog 2 (R+1)) h ≤ C * Nat.clog 2 (R+1) *
      min (∑ y ∈ S, cap y) (T + S.sup cap + flat S) := by
  classical
  let raw := ∑ y ∈ S, cap y
  let controlled := T + S.sup cap + flat S
  let B := min raw controlled
  let L := Nat.clog 2 (R+1)
  change min (size * L) h ≤ C * L * B
  by_cases large : size ≤ C * B
  · calc
      _ ≤ size * L := min_le_left _ _
      _ ≤ (C*B)*L := Nat.mul_le_mul_right _ large
      _ = _ := by ring
  have limited := degree B (Nat.lt_of_not_ge large)
  have hBudget : h ≤ L * B := by
    by_cases rawSmaller : raw ≤ controlled
    · have swap : B = raw := min_eq_left rawSmaller
      rw [swap] at limited ⊢
      let clauses := S.biUnion out
      have clauseWidth cl (mem : cl ∈ clauses) : cl ∈ F ∧ cl.card ≤ w := by
        obtain ⟨y, hy, hit⟩ := Finset.mem_biUnion.mp mem
        exact (lists y hy).2 cl hit
      have count : clauses.card ≤ raw := Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (fun y hy => (lists y hy).1))
      have noList : ¬ PCRefutable (cnfSystem F) (w*clauses.card) := fun ref =>
        limited (ClauseSearchPC.Toolkit.pcDerivable_mono ref (Nat.mul_le_mul_left w count) subset_rfl)
      obtain ⟨x, sat⟩ := satisfiableSmallList F clauses w clauseWidth noList
      have allBad y (holds : ∀ cl ∈ clauses, ClauseSat y cl) : y ∈ bad :=
        includes y (fun cl mem => holds cl (Finset.mem_biUnion.mpr ⟨_, allowed (asField y), mem⟩))
      have consistent : SmoothClauseSearch.Smooth μ R := ⟨nonnegative, positive, smooth⟩
      exact (SmoothClauseSearch.accuracyLeUnion μ R h consistent clauses x sat bad allBad accurate).trans
        (Nat.mul_le_mul_left _ count)
    · have swap : B = controlled := min_eq_right (le_of_not_ge rawSmaller)
      rw [swap] at limited ⊢
      have degreeBound : T + flat S + w * S.sup cap ≤ w * controlled := calc
        _ ≤ w*(T+flat S) + w*S.sup cap := Nat.add_le_add_right
          (by simpa using Nat.mul_le_mul_right (T+flat S) widthPositive) _
        _ = _ := by dsimp [controlled]; ring
      have noControlled : ¬ PCRefutable (cnfSystem F) (T + flat S + w*S.sup cap) := fun ref =>
        limited (ClauseSearchPC.Toolkit.pcDerivable_mono ref degreeBound subset_rfl)
      have allBad z (holds : ∀ cl ∈ out (message H order pick z), ClauseSat (asBools z) cl) :
          asBools z ∈ bad := by
        apply includes
        have roundTrip : asField (asBools z) = z := boolEquiv.left_inv z
        rwa [roundTrip]
      have bound := accuracyLeNonlinearBudget F H shape order pick T w nonlinear S out cap allowed lists
        noControlled R h ratio μ nonnegative positive smooth bad allBad accurate
      exact bound.trans (by dsimp [controlled, L]; rw [add_right_comm T (flat S)])
  calc
    _ ≤ h := min_le_right _ _
    _ ≤ L*B := hBudget
    _ ≤ C*(L*B) := by simpa using Nat.mul_le_mul_right (L*B) constantPositive
    _ = _ := by ring

end ClauseSearchLower

#print axioms ClauseSearchLower.accuracyLeMinimumBudget
