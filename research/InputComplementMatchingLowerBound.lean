import MinimumColorGapMatching

/-!
# Minimum perfect-cover bounds with complemented input coordinates

The wide board has `m+p` vertices available in each part and marks the
existing pick bits and test bits. For a given set of at most `p`
complemented input coordinates, discard the left endpoint of each
exceptional test. Each part still admits an injection of its `m` original
vertices. Consequently none of the active test weights is complemented.

The projection penalizes choosing a vertex outside the embedded
domain. A satisfying small transversal lifts to a zero-weight perfect
cover. Colored negative inputs force positive weight in every cover.
The complemented input copies are constants on this projection, so
the same affine compression, reflection and threshold apply. The
lower bound on the source separator is an explicit hypothesis.
-/

namespace PEqualNP.SparsePartite

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover (sourceCNF)
open PEqualNP.ResolutionCover.BinaryWeights (MarkedSourceBoard marked_source_board)
open PEqualNP.ResolutionCover.PerfectCover (perfectCNF)

variable {k m h : ℕ} {U : Type} [Fintype U]

/-- Each mark reads a vertex selection or an input-edge test. -/
abbrev MarkKind (k m : ℕ) (U : Type) := Vertex k m ⊕ U

theorem markKind_card (k m : ℕ) (U : Type) [Fintype U] :
    Fintype.card (MarkKind k m U) = k*m+Fintype.card U := by
  simp only [MarkKind, Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

noncomputable def pickTestVariable (k m : ℕ) (U : Type) [Fintype U] :
    MarkKind k m U ↪ Fin (Fintype.card (Var k m U)) where
  toFun z := encode k m U (z.elim (fun v => pick v.1 v.2) signal)
  inj' := by
    intro z z' eq
    have same := (encode k m U).injective eq
    rcases z with ⟨i,a⟩ | e <;> rcases z' with ⟨j,b⟩ | e' <;> simp_all [pick, signal]

abbrev PickTestBoard (pairs : TestPairs k m U) (h : ℕ) :=
  MarkedSourceBoard (formula pairs) (pickTestVariable k m U) h

private theorem source_satisfies_pick_test_fill (pairs : TestPairs k m U) (choice : Fin k → Fin m) :
    Satisfies (fill pairs choice ∘ (encode k m U).symm) (sourceCNF (formula pairs)) := by
  apply (source_holds_iff pairs _).mpr
  refine (holds_iff_fill pairs _).mpr ⟨choice, funext fun v => ?_⟩
  simp

theorem pick_test_board (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m) (h : ℕ) (hTwo : 2 ≤ h) :
    Nonempty (PickTestBoard pairs h) := by
  have positive : 0 < Fintype.card (Var k m U) := by
    rw [variable_count]
    omega
  exact marked_source_board (formula pairs) (pickTestVariable k m U) positive
    ⟨_, source_satisfies_pick_test_fill pairs (fun _ => ⟨0,mPos⟩)⟩ h hTwo

variable {pairs : TestPairs k m U}

theorem pick_test_lower (M : PickTestBoard pairs h) :
    2*k*m+k+Fintype.card U ≤ M.board.card := by
  simpa only [variable_count] using M.lower

theorem pick_test_size (M : PickTestBoard pairs h) :
    M.board.card ≤ 294*2^h*(11*k*m+3*k+8*Fintype.card U) := by
  simpa only [slot_count pairs] using M.size

theorem pick_test_reads (M : PickTestBoard pairs h) (b : ↥M.board → Bool)
    (valid : Satisfies b (perfectCNF M.board)) :
    ∃ choice : Fin k → Fin m,
      (∀ i a, b (M.mark (.inl (i,a))) = decide (a = choice i)) ∧
      (∀ e, b (M.mark (.inr e)) = fill pairs choice (signal e)) := by
  obtain ⟨α, sat, reads⟩ := M.reads b valid
  obtain ⟨choice, filled⟩ := (holds_iff_fill pairs _).mp ((source_holds_iff pairs α).mp sat)
  refine ⟨choice, ?_, ?_⟩
  · intro i a
    exact (reads (.inl (i,a))).trans (congrFun filled (pick i a))
  · intro e
    exact (reads (.inr e)).trans (congrFun filled (signal e))

theorem pick_test_lifts (M : PickTestBoard pairs h) (choice : Fin k → Fin m) :
    ∃ b : ↥M.board → Bool, Satisfies b (perfectCNF M.board) ∧
      (∀ i a, b (M.mark (.inl (i,a))) = decide (a = choice i)) ∧
      (∀ e, b (M.mark (.inr e)) = fill pairs choice (signal e)) := by
  let α := fill pairs choice ∘ (encode k m U).symm
  obtain ⟨b, valid, reads⟩ := M.lifts α (source_satisfies_pick_test_fill pairs choice)
  have filled (z : Var k m U) : α (encode k m U z) = fill pairs choice z := by simp [α]
  refine ⟨b, valid, ?_, ?_⟩
  · intro i a
    exact (reads (.inl (i,a))).trans (filled (pick i a))
  · intro e
    exact (reads (.inr e)).trans (filled (signal e))

end PEqualNP.SparsePartite

namespace PEqualNP.SparsePartite.Collision

variable {k c m M : ℕ}

/-- Map a test along a separate vertex embedding in each part. -/
def embedTests (N : Fin k → Finset (Fin c)) (j : Fin k → (Fin m ↪ Fin M)) :
    Test N m ↪ Test N M where
  toFun e := (e.1, (j e.1.val.1 e.2.1, j e.1.val.2 e.2.2))
  inj' := by
    rintro ⟨p,a,b⟩ ⟨q,a',b'⟩ same
    have part : p = q := congrArg (fun e : Test N M => e.1) same
    subst q
    have left : j p.val.1 a = j p.val.1 a' := congrArg (fun e : Test N M => e.2.1) same
    have right : j p.val.2 b = j p.val.2 b' := congrArg (fun e : Test N M => e.2.2) same
    exact Prod.ext rfl (Prod.ext ((j p.val.1).injective left) ((j p.val.2).injective right))

@[simp] theorem embedTests_parts (N : Fin k → Finset (Fin c))
    (j : Fin k → (Fin m ↪ Fin M)) (e : Test N m) :
    (embedTests N j e).1 = e.1 := rfl

@[simp] theorem embedTests_left (N : Fin k → Finset (Fin c))
    (j : Fin k → (Fin m ↪ Fin M)) (e : Test N m) :
    (embedTests N j e).2.1 = j e.1.val.1 e.2.1 := rfl

@[simp] theorem embedTests_right (N : Fin k → Finset (Fin c))
    (j : Fin k → (Fin m ↪ Fin M)) (e : Test N m) :
    (embedTests N j e).2.2 = j e.1.val.2 e.2.2 := rfl

theorem pairs_embedTests (N : Fin k → Finset (Fin c))
    (j : Fin k → (Fin m ↪ Fin M)) (e : Test N m) :
    pairs N M (embedTests N j e) =
      ((e.1.val.1, j e.1.val.1 e.2.1), (e.1.val.2, j e.1.val.2 e.2.2)) := rfl

/-- Excluding the left endpoints of the forbidden tests leaves a test copy. -/
theorem exists_embedding_avoiding_tests (N : Fin k → Finset (Fin c))
    {m M : ℕ} (bad : Finset (Test N M)) (room : m+bad.card ≤ M) :
    ∃ j : Fin k → (Fin m ↪ Fin M), ∀ e : Test N m, embedTests N j e ∉ bad := by
  let forbidden (i : Fin k) := (bad.filter (fun e => e.1.val.1 = i)).image (fun e => e.2.1)
  have forbidden_card (i : Fin k) : (forbidden i).card ≤ bad.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  let available (i : Fin k) := (Finset.univ : Finset (Fin M)) \ forbidden i
  have enough (i : Fin k) : m ≤ (available i).card := by
    change m ≤ ((Finset.univ : Finset (Fin M)) \ forbidden i).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have bound := forbidden_card i
    omega
  let j (i : Fin k) : Fin m ↪ Fin M :=
    (Fin.castLEEmb (enough i)).trans ((available i).orderEmbOfFin rfl).toEmbedding
  have stays (i : Fin k) (a : Fin m) : j i a ∈ available i := by
    exact (available i).orderEmbOfFin_mem rfl (Fin.castLEEmb (enough i) a)
  refine ⟨j, fun e hit => ?_⟩
  have existsEndpoint : (embedTests N j e).2.1 ∈ forbidden e.1.val.1 :=
    Finset.mem_image.mpr ⟨embedTests N j e, Finset.mem_filter.mpr ⟨hit,rfl⟩, rfl⟩
  exact (Finset.mem_sdiff.mp (stays e.1.val.1 e.2.1)).2 existsEndpoint

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open BinaryWeights (markedZeroProjection projected_zero_marked_score minimumProbe minimumProbe_levels)
open Polytope (point weightedScore)
open scoped BigOperators

variable {k c m M h : ℕ} {N : Fin k → Finset (Fin c)}

noncomputable def domainTagWires (j : Fin k → (Fin m ↪ Fin M)) :
    MarkKind k M (Test N M) → ℝ ⊕ Test N m := by
  classical
  exact fun tag => match tag with
  | .inl (i,a) => .inl (if ∃ b, j i b = a then 0 else 1)
  | .inr test =>
    if hit : ∃ e, embedTests N j e = test then .inr (Classical.choose hit) else .inl 0

@[simp] theorem domainTagWires_at_test (j : Fin k → (Fin m ↪ Fin M)) (e : Test N m) :
    domainTagWires (N := N) j (.inr (embedTests N j e)) = .inr e := by
  classical
  have hit : ∃ x, embedTests N j x = embedTests N j e := ⟨e,rfl⟩
  simp only [domainTagWires, dite_eq_left hit]
  exact congrArg Sum.inr ((embedTests N j).injective (Classical.choose_spec hit))

theorem domainTagWires_unmapped_test (j : Fin k → (Fin m ↪ Fin M)) (e : Test N M)
    (unmapped : ¬∃ x, embedTests N j x = e) : domainTagWires j (.inr e) = Sum.inl 0 := by
  classical
  simp [domainTagWires, unmapped]

noncomputable def domainBoardWires (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (v : ↥B.board) : ℝ ⊕ Test N m :=
  (markedZeroProjection B.mark v).elim Sum.inl (domainTagWires j)

noncomputable def domainTagWeight (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool)
    (t : MarkKind k M (Test N M)) : ℝ :=
  (domainTagWires j t).elim id (minimumProbe 0 1 x)

noncomputable def domainBoardWeight (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool) (v : ↥B.board) : ℝ :=
  (domainBoardWires B j v).elim id (minimumProbe 0 1 x)

theorem domainTagWeight_binary (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool)
    (t : MarkKind k M (Test N M)) : domainTagWeight j x t = 0 ∨ domainTagWeight j x t = 1 := by
  classical
  cases t with
  | inl v =>
    rcases v with ⟨i,a⟩
    by_cases inside : ∃ b, j i b = a <;> simp [domainTagWeight, domainTagWires, inside]
  | inr e =>
    by_cases hit : ∃ t, embedTests N j t = e
    · simpa [domainTagWeight, domainTagWires, hit] using minimumProbe_levels 0 1 x (Classical.choose hit)
    · simp [domainTagWeight, domainTagWires, hit]

private theorem domainBoardWeight_eq (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool) (v : ↥B.board) :
    domainBoardWeight B j x v = (markedZeroProjection B.mark v).elim id (domainTagWeight j x) := by
  unfold domainBoardWeight domainBoardWires domainTagWeight
  cases markedZeroProjection B.mark v <;> rfl

theorem domainBoardWeight_binary (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool) (v : ↥B.board) :
    domainBoardWeight B j x v = 0 ∨ domainBoardWeight B j x v = 1 := by
  rw [domainBoardWeight_eq]
  exact BinaryWeights.markedZeroProjection_binary B.mark (domainTagWeight j x)
    (domainTagWeight_binary j x) v

theorem domain_cover_score (B : PickTestBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (x : Test N m → Bool) (flags : ↥B.board → Bool) :
    weightedScore (domainBoardWeight B j x) (point flags) =
      ∑ t, domainTagWeight j x t * point flags (B.mark t) := by
  rw [show domainBoardWeight B j x = _ from funext (domainBoardWeight_eq B j x)]
  exact projected_zero_marked_score B.mark (domainTagWeight j x) flags

/-- If no active test mark is exceptional, every exceptional input is fixed. -/
theorem domainWires_constant_on (B : PickTestBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (bad : Finset ↥B.board)
    (avoids : ∀ e : Test N m, B.mark (.inr (embedTests N j e)) ∉ bad) :
    ∀ v ∈ bad, ∃ constant, domainBoardWires B j v = .inl constant := by
  classical
  intro v inBad
  by_cases marked : ∃ t, B.mark t = v
  · obtain ⟨t,rfl⟩ := marked
    rw [domainBoardWires, BinaryWeights.markedZeroProjection_at_mark, Sum.elim_inr]
    cases t with
    | inl i =>
      rcases i with ⟨p,a⟩
      exact ⟨_, rfl⟩
    | inr e =>
      have unmapped : ¬∃ t, embedTests N j t = e := by
        rintro ⟨t,rfl⟩
        exact avoids t inBad
      exact ⟨0, domainTagWires_unmapped_test j e unmapped⟩
  · exact ⟨0, by
      simp [domainBoardWires, markedZeroProjection, BinaryWeights.markedOneProjection, marked]⟩

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (perfectCNF)
open Polytope (point weightedScore)
open MonotoneReal (bitValue)
open BinaryWeights (minimumProbe)
open scoped BigOperators

variable {k c m M h : ℕ} {N : Fin k → Finset (Fin c)}

theorem fill_embedTests (j : Fin k → (Fin m ↪ Fin M)) (choice : Fin k → Fin m) (e : Test N m) :
    fill (pairs N M) (fun i => j i (choice i)) (signal (embedTests N j e)) =
      fill (pairs N m) choice (signal e) := by
  apply Bool.eq_iff_iff.mpr
  change positive N M (fun i => j i (choice i)) (embedTests N j e) = true ↔
    positive N m choice e = true
  simp only [positive_true_iff, pairs_embedTests]
  constructor
  · rintro ⟨left, right⟩
    exact ⟨(j e.1.val.1).injective left, (j e.1.val.2).injective right⟩
  · rintro ⟨left, right⟩
    exact ⟨congrArg (j e.1.val.1) left, congrArg (j e.1.val.2) right⟩

theorem domain_score_zero (B : PickTestBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (x : Test N m → Bool) (yes : Feasible (pairs N m) x) :
    ∃ b : ↥B.board → Bool, Satisfies b (perfectCNF B.board) ∧
      weightedScore (domainBoardWeight B j x) (point b) = 0 := by
  classical
  obtain ⟨choice, present⟩ := yes
  obtain ⟨b, valid, picks, tests⟩ := pick_test_lifts B (fun i => j i (choice i))
  refine ⟨b, valid, ?_⟩
  rw [domain_cover_score]
  apply Finset.sum_eq_zero
  rintro (⟨i,a⟩ | test) _
  · by_cases picked : a = j i (choice i)
    · have inside : ∃ u, j i u = a := ⟨choice i,picked.symm⟩
      simp [domainTagWeight, domainTagWires, inside]
    · simp [point, picks i a, picked]
  · by_cases mapped : ∃ e, embedTests N j e = test
    · obtain ⟨e,rfl⟩ := mapped
      have selected := (tests (embedTests N j e)).trans (fill_embedTests j choice e)
      by_cases chosen : fill (pairs N m) choice (signal e) = true
      · obtain ⟨left, right⟩ := (positive_true_iff N m choice e).mp chosen
        have bit := present e left right
        simp [domainTagWeight, minimumProbe, bitValue, bit]
      · have unused : fill (pairs N m) choice (signal e) = false := Bool.eq_false_iff.mpr chosen
        simp [point, selected, unused]
    · simp [domainTagWeight, domainTagWires_unmapped_test j test mapped]

private theorem domain_cover_score_ge_one_of_mark (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool) (b : ↥B.board → Bool)
    (t : MarkKind k M (Test N M)) (selected : b (B.mark t) = true) (weight : domainTagWeight j x t = 1) :
    1 ≤ weightedScore (domainBoardWeight B j x) (point b) := by
  rw [domain_cover_score]
  have nonneg (u : MarkKind k M (Test N M)) : 0 ≤ domainTagWeight j x u * point b (B.mark u) := by
    have tagNonneg : 0 ≤ domainTagWeight j x u := by
      rcases domainTagWeight_binary j x u with value | value <;> simp [value]
    have pointNonneg : 0 ≤ point b (B.mark u) := by
      cases flag : b (B.mark u) <;> simp [point, flag]
    exact mul_nonneg tagNonneg pointNonneg
  have bound := Finset.single_le_sum (fun u _ => nonneg u) (Finset.mem_univ t)
  simpa [point, selected, weight] using bound

theorem domain_score_ge_one (B : PickTestBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (x : Test N m → Bool) (b : ↥B.board → Bool) (valid : Satisfies b (perfectCNF B.board))
    (no : ColorObstruction (pairs N m) c x) (gap : 0 < CliqueValue.colorDeficit k c) :
    1 ≤ weightedScore (domainBoardWeight B j x) (point b) := by
  classical
  obtain ⟨large, picks, tests⟩ := pick_test_reads B b valid
  by_cases allInside : ∀ i, ∃ a, j i a = large i
  · choose choice maps using allInside
    have cPos : 0 < c := by
      by_contra notPos
      have zero := Nat.eq_zero_of_not_pos notPos
      simp only [CliqueValue.colorDeficit, zero, Nat.cast_zero, div_zero, zero_sub] at gap
      linarith only [gap, Nat.cast_nonneg (α := ℝ) k]
    have lower := color_lostTests_lower (pairs N m) x choice no cPos
    have positiveCard : 0 < ((lostTests (pairs N m) x choice).card : ℝ) := gap.trans_le lower
    have existsLost : 0 < (lostTests (pairs N m) x choice).card := by exact_mod_cast positiveCard
    obtain ⟨e, hit⟩ := Finset.card_pos.mp existsLost
    obtain ⟨selected, absent⟩ := mem_lostTests.mp hit
    apply domain_cover_score_ge_one_of_mark B j x b (.inr (embedTests N j e))
    · rw [tests, ← funext maps, fill_embedTests]
      exact selected
    · simp [domainTagWeight, minimumProbe, bitValue, absent]
  · obtain ⟨i, outside⟩ := not_forall.mp allInside
    apply domain_cover_score_ge_one_of_mark B j x b (.inl (i,large i))
    · simp [picks i (large i)]
    · simp [domainTagWeight, domainTagWires, outside]

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.ResolutionCover.BinaryWeights

variable {V U : Type}

/-- The circuit receives all weights and complemented copies at the designated coordinates. -/
def complementedInputs (bad : Finset V) (w : V → ℝ) : V ⊕ ↥bad → ℝ :=
  Sum.elim w (fun v => 1-w v.val)

def fixedComplementWires (σ : V → ℝ ⊕ U) (bad : Finset V) :
    V ⊕ ↥bad → ℝ ⊕ U :=
  Sum.elim σ (fun v => .inl (1-(σ v.val).elim id (fun _ => 0)))

theorem fixedComplementWires_eval (σ : V → ℝ ⊕ U) (bad : Finset V)
    (fixed : ∀ v ∈ bad, ∃ value, σ v = .inl value) (w : U → ℝ) :
    (fun j => (fixedComplementWires σ bad j).elim id w) =
      complementedInputs bad (fun v => (σ v).elim id w) := by
  funext j
  cases j with
  | inl v => rfl
  | inr v =>
    obtain ⟨value, same⟩ := fixed v.val v.property
    simp [fixedComplementWires, complementedInputs, same]

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open MonotoneReal (binary bitValue reflect_shifted_input)
open BinaryWeights (MinimumFactorApproximates minimumProbe complementedInputs
  fixedComplementWires fixedComplementWires_eval)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)

variable {k c m M h s : ℕ} {N : Fin k → Finset (Fin c)}

theorem restricted_minimum_caps (B : PickTestBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (F : (↥B.board → ℝ) → ℝ) (factor : ℝ) (gap : 0 < CliqueValue.colorDeficit k c)
    (approx : MinimumFactorApproximates B.board F 0 1 factor) (x : Test N m → Bool) :
    (Feasible (pairs N m) x → F (domainBoardWeight B j x) ≤ 0) ∧
    (ColorObstruction (pairs N m) c x → 1 ≤ F (domainBoardWeight B j x)) := by
  obtain ⟨upper, lower⟩ := approx (domainBoardWeight B j x) (by
    simpa only [zero_add] using domainBoardWeight_binary B j x)
  constructor
  · intro yes
    obtain ⟨b, valid, score⟩ := domain_score_zero B j x yes
    simpa only [score, mul_zero] using upper b valid
  · intro no
    obtain ⟨b, valid, bound⟩ := lower
    exact (domain_score_ge_one B j x b valid no gap).trans bound

/-- Marked tests in the restricted domain remain the only variable wires. -/
theorem restricted_minimum_color_separator (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (bad : Finset ↥B.board)
    (avoids : ∀ e : Test N m, B.mark (.inr (embedTests N j e)) ∉ bad)
    (gap : 0 < CliqueValue.colorDeficit k c)
    (C : AffineMonotone.Circuit (↥B.board ⊕ ↥bad) s) (factor : ℝ)
    (approx : MinimumFactorApproximates B.board
      (fun w => AffineMonotone.eval C (complementedInputs bad w) C.output) 0 1 factor) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c
      (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  let σ := domainBoardWires B j
  let τ := fixedComplementWires σ bad
  let C' := specializeAffine C τ
  let F := fun w => AffineMonotone.eval C (complementedInputs bad w) C.output
  obtain ⟨t,D,size,same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [C', specializeAffine_nonlinearGates] using size
  have projection (w : Test N m → ℝ) :
      D.eval w D.output = F (fun v => (σ v).elim id w) := by
    rw [same]
    have original := specializeAffine_eval C τ w C.output
    have sameWeights : (fun j => (τ j).elim id w) =
        complementedInputs bad (fun v => (σ v).elim id w) :=
      fixedComplementWires_eval σ bad (domainWires_constant_on B j bad avoids) w
    rw [sameWeights] at original
    simpa only [F, C', specializeAffine_output] using original
  obtain ⟨v,E,extra,reflects⟩ := reflect_shifted_input D 0 1 (by norm_num)
  have value (x : Test N m → Bool) :
      E.eval (binary x) E.output = -(F (domainBoardWeight B j x)) := by
    rw [reflects x]
    have inputs : (fun u => 0 + 1*bitValue (!(x u))) = minimumProbe 0 1 x := rfl
    rw [inputs, projection]
    rfl
  let θ := (-1/2 : ℝ)
  refine ⟨v+1,E.withThreshold θ,by omega,?_,?_⟩
  · intro x yes
    have upper := (restricted_minimum_caps B j F factor gap approx x).1 yes
    have accepts : θ ≤ E.eval (binary x) E.output := by
      rw [value x]
      dsimp only [θ]
      linarith only [upper]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left accepts]
  · intro x no
    have lower := (restricted_minimum_caps B j F factor gap approx x).2 no
    have rejects : E.eval (binary x) E.output < θ := by
      rw [value x]
      dsimp only [θ]
      linarith only [lower]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt rejects)]

private noncomputable def badTests (B : PickTestBoard (pairs N M) h) (bad : Finset ↥B.board) :
    Finset (Test N M) := by
  classical
  exact Finset.univ.filter (fun e => B.mark (.inr e) ∈ bad)

private theorem badTests_card (B : PickTestBoard (pairs N M) h) (bad : Finset ↥B.board) :
    (badTests B bad).card ≤ bad.card := by
  classical
  let into : ↥(badTests B bad) → ↥bad := fun e =>
    ⟨B.mark (.inr e.val), (Finset.mem_filter.mp e.property).2⟩
  have injective : Function.Injective into := by
    intro e f same
    apply Subtype.ext
    apply Sum.inr.inj
    exact B.mark.injective (congrArg Subtype.val same)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into injective

/-- A single fixed board tolerates every set of at most `p` complemented
input coordinates, and every finite minimum-value factor on binary weights. -/
theorem minimum_family_with_input_complements (N : Fin (2*c) → Finset (Fin c)) (m p h L : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    let wide := m+p
    let uWide := collisionPairCount N*wide*wide
    ∃ (B : Finset Triple) (q : ℕ),
      4*c*wide+2*c+uWide ≤ B.card ∧ B.card ≤ 294*2^h*(22*c*wide+6*c+8*uWide) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (bad : Finset ↥B), bad.card ≤ p →
        ∀ (s : ℕ) (C : AffineMonotone.Circuit (↥B ⊕ ↥bad) s) (factor : ℝ),
          MinimumFactorApproximates B (fun w => AffineMonotone.eval C (complementedInputs bad w) C.output)
            0 1 factor →
          L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2 := by
  classical
  let wide := m+p
  obtain ⟨B⟩ := pick_test_board (pairs N wide) (by omega) (by dsimp only [wide]; omega) h hTwo
  have source := list_lower_of_color_separator N m L lower
  have gap : 0 < CliqueValue.colorDeficit (2*c) c := by
    rw [balanced_color_deficit cPos]
    exact_mod_cast cPos
  refine ⟨B.board,B.q,?_,?_,B.girth,B.degree,B.satisfiable,B.qPos,B.balanced,?_⟩
  · simpa only [wide, card_test, ← Nat.mul_assoc] using pick_test_lower B
  · simpa only [wide, card_test, ← Nat.mul_assoc] using pick_test_size B
  · intro bad few _ C factor approx
    have atMost := (badTests_card B bad).trans few
    have room : m+(badTests B bad).card ≤ wide := by dsimp only [wide]; omega
    obtain ⟨j, unused⟩ := exists_embedding_avoiding_tests N (badTests B bad) room
    have avoids (e : Test N m) : B.mark (.inr (embedTests N j e)) ∉ bad := by
      intro marked
      exact unused e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, marked⟩)
    have bound := source _ (restricted_minimum_color_separator B j bad avoids gap C factor approx)
    simpa only [card_test] using bound

end PEqualNP.SparsePartite.Collision
