import InputComplementMatchingLowerBound

/-!
# Minimum perfect-cover bounds with many complemented weight coordinates

The wide board has twice the compact width. A part with more than
`m` forbidden tests starting in it is charged for the part pairs
that start there. All other parts have room to omit every forbidden
left endpoint. Ignored part pairs contribute only the base weight.
A retained test that uses an outside vertex pays the full penalty,
which permits repairing any wide selection to a compact selection
at no extra cost. The minimum is preserved for the benchmark with
the ignored pairs removed.

Each ignored pair can remove at most one selected missing test.
With `2*c` parts, `c` colors and `2*d*p ≤ c*(m+1)`, at least
`c-c/2` of the color deficit survives. The designated complemented
weights become constants. One fixed board and alphabet `1, 1+q`
then suffice for every factor less than `1+ceil(c/2)`, where
`q` is the size of each shore.

## Application

Take `c` divisible by four and put the colors in four disjoint palettes.
Independently assign the `2*c` parts in each palette to eight copies
of each of its colors by a uniform bijection. This gives exactly four
colors in each part and eight occurrences per color. For fixed sets
`S` of parts and `T` of colors, the probability that every list on
`S` is contained in `T` is at most `(|T|/c)^(4*|S|)` by the
without-replacement bound in each palette and AM–GM. For `b=5/2`,
the union bound over `|S|=s` and `|T|=floor(b*s)` is at most
`(K*sqrt(s/c))^s`, where `K=2*exp(1+b)*b^(4-b)`.
Summing over `1 ≤ s ≤ c/(16*K^2)` gives failure probability at most
`1/3`. Thus lists with the claimed degrees can also have linear-range
vertex expansion `|N(S)| ≥ (5/2)*|S|`.

Theorems 11 and 28 and Lemma 20 of de Rezende–Vinyals
(https://doi.org/10.4230/LIPIcs.CCC.2025.36) give `L=2^Ω(c)`
on such lists at `m=Θ(c log c)`. The counting lemmas below give
`d ≤ 28`, `p=floor(c*(m+1)/56)` and
`T ≤ 278124*2^h*c*m^2`. With `h=floor(log₂(c)/2)`, the counted
gate lower bound is `2^Ω(T^(2/7)/(log T)^(4/7))`. It holds at
factor `c/2` on the two positive levels, with complements permitted
on any set of order `T^(4/7)/(log T)^(1/7)` input weights.
The probabilistic construction and the source lower bound are
used externally.
-/

namespace PEqualNP.SparsePartite.Collision

open scoped BigOperators

variable {k c : ℕ}

/-- Parts with at most `m` bad outgoing tests keep a test copy of width `m`.
The remaining parts are charged by the number of pairs they start. -/
theorem exists_budgeted_embedding_avoiding_tests (N : Fin k → Finset (Fin c))
    (m d : ℕ) (bad : Finset (Test N (2*m)))
    (leftDegree : ∀ i : Fin k, (Finset.univ.filter (fun p : PartPair N => p.val.1 = i)).card ≤ d) :
    ∃ (ignored : Finset (PartPair N)) (j : Fin k → (Fin m ↪ Fin (2*m))),
      (m+1)*ignored.card ≤ d*bad.card ∧
      ∀ e : Test N m, e.1 ∉ ignored → embedTests N j e ∉ bad := by
  let leftTests (i : Fin k) := bad.filter (fun e => e.1.val.1 = i)
  let heavy := (Finset.univ : Finset (Fin k)).filter (fun i => m < (leftTests i).card)
  let ignored := (Finset.univ : Finset (PartPair N)).filter (fun p => p.val.1 ∈ heavy)
  have totalBad : bad.card = ∑ i : Fin k, (leftTests i).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun e : Test N (2*m) => e.1.val.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have heavyBound : (m+1)*heavy.card ≤ bad.card := by
    calc
      _ = ∑ _ ∈ heavy, (m+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ heavy, (leftTests i).card := by
        refine Finset.sum_le_sum (fun i member => ?_)
        exact Nat.succ_le_of_lt (Finset.mem_filter.mp member).2
      _ ≤ ∑ i : Fin k, (leftTests i).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := totalBad.symm
  have ignoredBound : ignored.card ≤ d*heavy.card := by
    calc
      _ = ∑ i ∈ heavy, (Finset.univ.filter (fun p : PartPair N => p.val.1 = i)).card :=
        (Finset.sum_card_fiberwise_eq_card_filter Finset.univ heavy
          (fun p : PartPair N => p.val.1)).symm
      _ ≤ ∑ _ ∈ heavy, d := Finset.sum_le_sum (fun i _ => leftDegree i)
      _ = _ := by simp [Nat.mul_comm]
  have charged : (m+1)*ignored.card ≤ d*bad.card := by
    calc
      _ ≤ (m+1)*(d*heavy.card) := Nat.mul_le_mul_left _ ignoredBound
      _ = d*((m+1)*heavy.card) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ heavyBound
  let blocked (i : Fin k) : Finset (Fin (2*m)) :=
    if i ∈ heavy then ∅ else (leftTests i).image (fun e => e.2.1)
  have blockedBound (i : Fin k) : (blocked i).card ≤ m := by
    by_cases many : i ∈ heavy
    · simp [blocked, many]
    · have small : (leftTests i).card ≤ m := Nat.le_of_not_gt fun excess =>
        many (Finset.mem_filter.mpr ⟨Finset.mem_univ _, excess⟩)
      simp only [blocked, ite_eq_right many]
      exact Finset.card_image_le.trans small
  let available (i : Fin k) := (Finset.univ : Finset (Fin (2*m))) \ blocked i
  have enough (i : Fin k) : m ≤ (available i).card := by
    change m ≤ ((Finset.univ : Finset (Fin (2*m))) \ blocked i).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have size := blockedBound i
    omega
  let j (i : Fin k) : Fin m ↪ Fin (2*m) :=
    (Fin.castLEEmb (enough i)).trans ((available i).orderEmbOfFin rfl).toEmbedding
  have stays (i : Fin k) (a : Fin m) : j i a ∈ available i :=
    (available i).orderEmbOfFin_mem rfl (Fin.castLEEmb (enough i) a)
  refine ⟨ignored, j, charged, fun e keep hit => ?_⟩
  have light : e.1.val.1 ∉ heavy := fun many =>
    keep (Finset.mem_filter.mpr ⟨Finset.mem_univ _, many⟩)
  have endpoint : (embedTests N j e).2.1 ∈ blocked e.1.val.1 := by
    simp only [blocked, ite_eq_right light]
    exact Finset.mem_image.mpr
      ⟨embedTests N j e, Finset.mem_filter.mpr ⟨hit,rfl⟩, rfl⟩
  exact (Finset.mem_sdiff.mp (stays e.1.val.1 e.2.1)).2 endpoint

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open BinaryWeights
  (markedZeroProjection minimumWeightWires minimumProbe minimumProbe_levels)

variable {k c m M h : ℕ} {N : Fin k → Finset (Fin c)}

/-- Ignore deleted part pairs and charge the full penalty outside the embedded domain. -/
noncomputable def retainedTestWires (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (e : Test N M) : ℝ ⊕ Test N m := by
  classical
  exact if e.1 ∈ ignored then .inl base
    else if hit : ∃ t, embedTests N j t = e then .inr (Classical.choose hit)
    else .inl (base+scale)

@[simp] theorem retainedTestWires_ignored (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (e : Test N M) (drop : e.1 ∈ ignored) :
    retainedTestWires j ignored base scale e = .inl base := by
  classical
  simp [retainedTestWires, drop]

theorem retainedTestWires_at_embed (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (e : Test N m) (keep : e.1 ∉ ignored) :
    retainedTestWires j ignored base scale (embedTests N j e) = .inr e := by
  classical
  have hit : ∃ t, embedTests N j t = embedTests N j e := ⟨e, rfl⟩
  simp only [retainedTestWires, embedTests_parts, ite_eq_right keep, dite_eq_left hit]
  exact congrArg Sum.inr ((embedTests N j).injective (Classical.choose_spec hit))

theorem retainedTestWires_unmapped (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (e : Test N M) (keep : e.1 ∉ ignored)
    (miss : ¬∃ t, embedTests N j t = e) :
    retainedTestWires j ignored base scale e = .inl (base+scale) := by
  classical
  simp [retainedTestWires, keep, miss]

noncomputable def retainedTestWeight (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (e : Test N M) : ℝ :=
  (retainedTestWires j ignored base scale e).elim id (minimumProbe base scale x)

theorem retainedTestWeight_ignored (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (e : Test N M)
    (drop : e.1 ∈ ignored) : retainedTestWeight j ignored base scale x e = base := by
  simp [retainedTestWeight, drop]

theorem retainedTestWeight_at_embed (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (e : Test N m)
    (keep : e.1 ∉ ignored) :
    retainedTestWeight j ignored base scale x (embedTests N j e) = minimumProbe base scale x e := by
  rw [retainedTestWeight, retainedTestWires_at_embed j ignored base scale e keep]
  rfl

theorem retainedTestWeight_unmapped (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (e : Test N M)
    (keep : e.1 ∉ ignored) (miss : ¬∃ t, embedTests N j t = e) :
    retainedTestWeight j ignored base scale x e = base+scale := by
  rw [retainedTestWeight, retainedTestWires_unmapped j ignored base scale e keep miss]
  rfl

noncomputable def retainedBoardWires (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N)) (base scale : ℝ)
    (v : ↥B.board) : ℝ ⊕ Test N m :=
  (minimumWeightWires B.mark base v).elim Sum.inl (retainedTestWires j ignored base scale)

noncomputable def retainedBoardWeight (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N)) (base scale : ℝ)
    (x : Test N m → Bool) (v : ↥B.board) : ℝ :=
  (retainedBoardWires B j ignored base scale v).elim id (minimumProbe base scale x)

theorem retainedBoardWeight_as_penalty (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N)) (base scale : ℝ)
    (x : Test N m → Bool) (v : ↥B.board) :
    retainedBoardWeight B j ignored base scale x v = base +
      (markedZeroProjection B.mark v).elim id
        (fun e => retainedTestWeight j ignored base scale x e - base) := by
  unfold retainedBoardWeight retainedBoardWires minimumWeightWires markedZeroProjection
  simp only [Function.comp_apply]
  cases BinaryWeights.markedOneProjection B.mark v with
  | inl _ => simp
  | inr e =>
    change retainedTestWeight j ignored base scale x e =
      base + (retainedTestWeight j ignored base scale x e - base)
    ring

theorem retainedBoardWeight_levels (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N)) (base scale : ℝ)
    (x : Test N m → Bool) (v : ↥B.board) :
    retainedBoardWeight B j ignored base scale x v = base ∨
      retainedBoardWeight B j ignored base scale x v = base+scale := by
  classical
  unfold retainedBoardWeight retainedBoardWires minimumWeightWires
  simp only [Function.comp_apply]
  cases markedZeroProjection B.mark v with
  | inl _ => exact Or.inl rfl
  | inr e =>
    by_cases drop : e.1 ∈ ignored
    · simp [retainedTestWires, drop]
    · by_cases hit : ∃ t, embedTests N j t = e
      · simpa [retainedTestWires, drop, hit] using
          minimumProbe_levels base scale x (Classical.choose hit)
      · simp [retainedTestWires, drop, hit]

/-- The designated ordinary inputs and their complemented copies are fixed. -/
theorem retainedBoardWires_constant_on (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N)) (base scale : ℝ)
    (bad : Finset ↥B.board)
    (avoids : ∀ e : Test N m, e.1 ∉ ignored → B.mark (embedTests N j e) ∉ bad) :
    ∀ v ∈ bad, ∃ constant, retainedBoardWires B j ignored base scale v = .inl constant := by
  classical
  intro v inBad
  by_cases marked : ∃ e, B.mark e = v
  · obtain ⟨e, rfl⟩ := marked
    rw [retainedBoardWires, BinaryWeights.minimumWeightWires_at_mark, Sum.elim_inr]
    by_cases drop : e.1 ∈ ignored
    · exact ⟨base, retainedTestWires_ignored j ignored base scale e drop⟩
    · have miss : ¬∃ t, embedTests N j t = e := by
        rintro ⟨t, rfl⟩
        exact avoids t drop inBad
      exact ⟨base+scale, retainedTestWires_unmapped j ignored base scale e drop miss⟩
  · exact ⟨base, by
      simp [retainedBoardWires, minimumWeightWires, markedZeroProjection,
        BinaryWeights.markedOneProjection, marked]⟩

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (perfectCNF)
open Polytope (point weightedScore selectedCoordinates)
open BinaryWeights (markedZeroProjection projected_zero_marked_score minimumProbe)
open MonotoneReal (bitValue)
open scoped BigOperators

variable {k c m M h : ℕ} {N : Fin k → Finset (Fin c)}

private def lostPartPairs (x : Test N m → Bool) (choice : Fin k → Fin m) : Finset (PartPair N) :=
  Finset.univ.filter fun p => x (testFor N m choice p) = false

/-- Part pairs whose selected test is absent and still carries a penalty. -/
def retainedLoss (ignored : Finset (PartPair N)) (x : Test N m → Bool)
    (choice : Fin k → Fin m) : Finset (PartPair N) :=
  lostPartPairs x choice \ ignored

@[simp] theorem mem_retainedLoss {ignored : Finset (PartPair N)} {x : Test N m → Bool}
    {choice : Fin k → Fin m} {p : PartPair N} :
    p ∈ retainedLoss ignored x choice ↔ p ∉ ignored ∧ x (testFor N m choice p) = false := by
  simp [retainedLoss, lostPartPairs, and_comm]

noncomputable def retainedPenalty (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (base scale : ℝ) (x : Test N m → Bool) (choice : Fin k → Fin M) : ℝ :=
  ∑ p : PartPair N, (retainedTestWeight j ignored base scale x (testFor N M choice p) - base)

theorem retained_cover_score (B : PartiteMarkedBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (b : ↥B.board → Bool)
    (valid : Satisfies b (perfectCNF B.board)) (choice : Fin k → Fin M)
    (reads : ∀ e, b (B.mark e) = fill (pairs N M) choice (signal e)) :
    weightedScore (retainedBoardWeight B j ignored base scale x) (point b) =
      base*(B.q : ℝ) + retainedPenalty j ignored base scale x choice := by
  classical
  let excess : Test N M → ℝ := fun e => retainedTestWeight j ignored base scale x e - base
  have selected : (selectedCoordinates b).card = B.q :=
    (card_selected_eq_of_perfect B.board b valid).trans (B.balanced 0)
  have total : (∑ v, point b v) = (B.q : ℝ) := by
    rw [← selected]
    unfold point selectedCoordinates
    rw [← Finset.sum_filter]
    simp
  have selectedTests : Finset.univ.filter (fun e => b (B.mark e) = true) =
      Finset.univ.map (testFor N M choice) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, reads]
    change positive N M choice e = true ↔ ∃ p, testFor N M choice p = e
    constructor
    · intro used
      exact ⟨e.1, ((positive_iff_testFor N M choice e).mp used).symm⟩
    · rintro ⟨p,rfl⟩
      exact (positive_iff_testFor N M choice _).mpr rfl
  have sumExcess : (∑ e, excess e * point b (B.mark e)) = retainedPenalty j ignored base scale x choice := by
    unfold retainedPenalty
    simp only [point, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, selectedTests, Finset.sum_map]
  have weights : retainedBoardWeight B j ignored base scale x =
      fun v => base + (markedZeroProjection B.mark v).elim id excess :=
    funext (retainedBoardWeight_as_penalty B j ignored base scale x)
  calc
    _ = base*(∑ v, point b v) +
        weightedScore (fun v => (markedZeroProjection B.mark v).elim id excess) (point b) := by
      rw [weights]
      simp only [weightedScore, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [total, projected_zero_marked_score, sumExcess]

private theorem embed_testFor (j : Fin k → (Fin m ↪ Fin M)) (choice : Fin k → Fin m) (p : PartPair N) :
    embedTests N j (testFor N m choice p) = testFor N M (fun i => j i (choice i)) p := rfl

private theorem retained_penalty_at_embed (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (base scale : ℝ) (x : Test N m → Bool) (e : Test N m) (kept : e.1 ∉ ignored) :
    retainedTestWeight j ignored base scale x (embedTests N j e) - base = scale*bitValue (!(x e)) := by
  rw [retainedTestWeight_at_embed j ignored base scale x e kept, minimumProbe]
  ring

theorem retained_penalty_embed (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (base scale : ℝ) (x : Test N m → Bool) (choice : Fin k → Fin m) :
    retainedPenalty j ignored base scale x (fun i => j i (choice i)) =
      scale*((retainedLoss ignored x choice).card : ℝ) := by
  classical
  have card_as_sum : (∑ p, if p ∈ retainedLoss ignored x choice then (1 : ℝ) else 0) =
      ((retainedLoss ignored x choice).card : ℝ) := by
    rw [← Finset.sum_filter]
    have filtered : Finset.univ.filter (fun p => p ∈ retainedLoss ignored x choice) =
        retainedLoss ignored x choice := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [filtered]
    simp
  rw [retainedPenalty, ← card_as_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases skipped : p ∈ ignored
  · rw [retainedTestWeight_ignored j ignored base scale x (testFor N M _ p) skipped]
    simp [skipped]
  · rw [← embed_testFor, retained_penalty_at_embed j ignored base scale x _ skipped]
    cases bit : x (testFor N m choice p) <;> simp [bitValue, skipped, bit]

/-- Repair a wide choice by inverting coordinates in the image and filling the rest. -/
theorem retained_penalty_repair (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (base scale : ℝ) (x : Test N m → Bool) (default : Fin m) (scaleNonneg : 0 ≤ scale)
    (wide : Fin k → Fin M) : ∃ choice : Fin k → Fin m,
      scale*((retainedLoss ignored x choice).card : ℝ) ≤ retainedPenalty j ignored base scale x wide := by
  classical
  let compact : Fin k → Fin m := fun i =>
    if hit : ∃ a, j i a = wide i then Classical.choose hit else default
  have recovered (i : Fin k) (a : Fin m) (maps : j i a = wide i) : compact i = a := by
    have hit : ∃ b, j i b = wide i := ⟨a,maps⟩
    change (if hit : ∃ b, j i b = wide i then Classical.choose hit else default) = a
    rw [dite_eq_left hit]
    exact (j i).injective ((Classical.choose_spec hit).trans maps.symm)
  refine ⟨compact, ?_⟩
  rw [← retained_penalty_embed j ignored base scale x compact]
  unfold retainedPenalty
  apply Finset.sum_le_sum
  intro p _
  by_cases skipped : p ∈ ignored
  · rw [retainedTestWeight_ignored j ignored base scale x (testFor N M (fun i => j i (compact i)) p) skipped,
        retainedTestWeight_ignored j ignored base scale x (testFor N M wide p) skipped]
  · by_cases mapped : ∃ e, embedTests N j e = testFor N M wide p
    · obtain ⟨e, same⟩ := mapped
      have part : e.1 = p := congrArg (fun t : Test N M => t.1) same
      subst p
      have left : j e.1.val.1 e.2.1 = wide e.1.val.1 := congrArg (fun t : Test N M => t.2.1) same
      have right : j e.1.val.2 e.2.2 = wide e.1.val.2 := congrArg (fun t : Test N M => t.2.2) same
      have compactTest : testFor N m compact e.1 = e :=
        Prod.ext rfl (Prod.ext (recovered _ _ left) (recovered _ _ right))
      rw [← embed_testFor, compactTest, same]
    · rw [← embed_testFor, retained_penalty_at_embed j ignored base scale x _ skipped,
        retainedTestWeight_unmapped j ignored base scale x (testFor N M wide p) skipped mapped]
      have excess : base + scale - base = scale := by ring
      rw [excess]
      cases x (testFor N m compact p) <;> simp [bitValue, scaleNonneg]

theorem retained_score_embed (B : PartiteMarkedBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (choice : Fin k → Fin m) :
    ∃ b : ↥B.board → Bool, Satisfies b (perfectCNF B.board) ∧
      weightedScore (retainedBoardWeight B j ignored base scale x) (point b) =
        base*(B.q : ℝ) + scale*((retainedLoss ignored x choice).card : ℝ) := by
  obtain ⟨b, valid, reads⟩ := B.lifts (fun i => j i (choice i))
  exact ⟨b, valid, (retained_cover_score B j ignored base scale x b valid _ reads).trans
    (congrArg (fun p : ℝ => base*(B.q : ℝ) + p) (retained_penalty_embed j ignored base scale x choice))⟩

theorem retained_score_repair (B : PartiteMarkedBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (mPos : 0 < m)
    (scaleNonneg : 0 ≤ scale) (b : ↥B.board → Bool) (valid : Satisfies b (perfectCNF B.board)) :
    ∃ choice : Fin k → Fin m, base*(B.q : ℝ) + scale*((retainedLoss ignored x choice).card : ℝ) ≤
      weightedScore (retainedBoardWeight B j ignored base scale x) (point b) := by
  obtain ⟨wide, reads⟩ := B.reads b valid
  obtain ⟨choice, repair⟩ := retained_penalty_repair j ignored base scale x ⟨0,mPos⟩ scaleNonneg wide
  refine ⟨choice, ?_⟩
  rw [retained_cover_score B j ignored base scale x b valid wide reads]
  exact add_le_add le_rfl repair

theorem retained_score_zero (B : PartiteMarkedBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool)
    (yes : Feasible (pairs N m) x) : ∃ b : ↥B.board → Bool, Satisfies b (perfectCNF B.board) ∧
      weightedScore (retainedBoardWeight B j ignored base scale x) (point b) = base*(B.q : ℝ) := by
  obtain ⟨choice, feasible⟩ := yes
  obtain ⟨b, valid, score⟩ := retained_score_embed B j ignored base scale x choice
  have empty : retainedLoss ignored x choice = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hit
    have present : x (testFor N m choice p) = true := feasible _ rfl rfl
    simp [present] at hit
  exact ⟨b, valid, by simp [score, empty]⟩

private theorem lost_tests_card_le (ignored : Finset (PartPair N)) (x : Test N m → Bool)
    (choice : Fin k → Fin m) : (lostTests (pairs N m) x choice).card ≤
      (retainedLoss ignored x choice).card + ignored.card := by
  have image : lostTests (pairs N m) x choice = (lostPartPairs x choice).map (testFor N m choice) := by
    ext e
    simp only [mem_lostTests, lostPartPairs, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨used, absent⟩
      have same := (positive_iff_testFor N m choice e).mp used
      exact ⟨e.1, same ▸ absent, same.symm⟩
    · rintro ⟨p, absent, rfl⟩
      exact ⟨(positive_iff_testFor N m choice _).mpr rfl, absent⟩
  rw [image, Finset.card_map, ← Finset.card_sdiff_add_card_inter (lostPartPairs x choice) ignored]
  exact add_le_add le_rfl (Finset.card_le_card Finset.inter_subset_right)

theorem retained_score_lower {N : Fin (2*c) → Finset (Fin c)}
    (B : PartiteMarkedBoard (pairs N M) h) (j : Fin (2*c) → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (mPos : 0 < m)
    (scaleNonneg : 0 ≤ scale) (cPos : 0 < c) (b : ↥B.board → Bool)
    (valid : Satisfies b (perfectCNF B.board)) (no : ColorObstruction (pairs N m) c x) :
    base*(B.q : ℝ) + scale*((c - ignored.card : ℕ) : ℝ) ≤
      weightedScore (retainedBoardWeight B j ignored base scale x) (point b) := by
  obtain ⟨choice, repair⟩ := retained_score_repair B j ignored base scale x mPos scaleNonneg b valid
  have needed := color_lostTests_lower (pairs N m) x choice no cPos
  rw [balanced_color_deficit cPos] at needed
  have losses : c ≤ (lostTests (pairs N m) x choice).card := by exact_mod_cast needed
  have kept : c - ignored.card ≤ (retainedLoss ignored x choice).card := by
    have allowance := lost_tests_card_le ignored x choice
    omega
  have keptReal : ((c - ignored.card : ℕ) : ℝ) ≤ ((retainedLoss ignored x choice).card : ℝ) := by
    exact_mod_cast kept
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left keptReal scaleNonneg)).trans repair

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open MonotoneReal (binary reflect_shifted_input)
open BinaryWeights (MinimumFactorApproximates minimumProbe complementedInputs
  fixedComplementWires fixedComplementWires_eval)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)

variable {c m M h s : ℕ} {N : Fin (2*c) → Finset (Fin c)}

theorem retained_minimum_caps (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin (2*c) → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (F : (↥B.board → ℝ) → ℝ) (base scale factor : ℝ) (mPos : 0 < m)
    (cPos : 0 < c) (scaleNonneg : 0 ≤ scale)
    (approx : MinimumFactorApproximates B.board F base scale factor) (x : Test N m → Bool) :
    let value := F (retainedBoardWeight B j ignored base scale x)
    (Feasible (pairs N m) x → value ≤ factor*(base*(B.q : ℝ))) ∧
    (ColorObstruction (pairs N m) c x →
      base*(B.q : ℝ)+scale*((c-ignored.card : ℕ) : ℝ) ≤ value) := by
  obtain ⟨upper, lower⟩ :=
    approx (retainedBoardWeight B j ignored base scale x) (retainedBoardWeight_levels B j ignored base scale x)
  constructor
  · intro yes
    obtain ⟨b, valid, score⟩ := retained_score_zero B j ignored base scale x yes
    simpa only [score] using upper b valid
  · intro no
    obtain ⟨b, valid, bound⟩ := lower
    exact (retained_score_lower B j ignored base scale x mPos scaleNonneg cPos b valid no).trans bound

theorem retained_minimum_color_separator (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin (2*c) → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N))
    (bad : Finset ↥B.board)
    (avoids : ∀ e : Test N m, e.1 ∉ ignored → B.mark (embedTests N j e) ∉ bad)
    (C : AffineMonotone.Circuit (↥B.board ⊕ ↥bad) s) (base scale factor : ℝ)
    (mPos : 0 < m) (cPos : 0 < c) (scaleNonneg : 0 ≤ scale)
    (gap : factor*(base*(B.q : ℝ)) < base*(B.q : ℝ)+scale*((c-ignored.card : ℕ) : ℝ))
    (approx : MinimumFactorApproximates B.board
      (fun w => AffineMonotone.eval C (complementedInputs bad w) C.output) base scale factor) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c
      (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  let σ := retainedBoardWires B j ignored base scale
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
    have fixed := retainedBoardWires_constant_on B j ignored base scale bad avoids
    rw [fixedComplementWires_eval σ bad fixed w] at original
    simpa only [F, C', specializeAffine_output] using original
  obtain ⟨v,E,extra,reflects⟩ := reflect_shifted_input D base scale scaleNonneg
  have value (x : Test N m → Bool) :
      E.eval (binary x) E.output = -(F (retainedBoardWeight B j ignored base scale x)) := by
    rw [reflects x, projection]
    rfl
  let θ := -(factor*(base*(B.q : ℝ))+(base*(B.q : ℝ)+scale*((c-ignored.card : ℕ) : ℝ)))/2
  refine ⟨v+1, E.withThreshold θ, by omega, ?_, ?_⟩
  · intro x yes
    have upper := (retained_minimum_caps B j ignored F base scale factor mPos cPos scaleNonneg approx x).1 yes
    have accepts : θ ≤ E.eval (binary x) E.output := by
      rw [value x]
      dsimp only [θ]
      linarith only [upper, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left accepts]
  · intro x no
    have lower := (retained_minimum_caps B j ignored F base scale factor mPos cPos scaleNonneg approx x).2 no
    have rejects : E.eval (binary x) E.output < θ := by
      rw [value x]
      dsimp only [θ]
      linarith only [lower, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt rejects)]

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (MinimumFactorApproximates complementedInputs)

variable {c : ℕ}

/-- One balanced board handles every complement set within the budget.
Both the binary alphabet and the strictly positive alphabet are fixed by the
board. The latter supports all factors below one plus the retained color gap. -/
theorem budgeted_minimum_family (N : Fin (2*c) → Finset (Fin c)) (m d p h L : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (leftDegree : ∀ i : Fin (2*c),
      (Finset.univ.filter (fun pair : PartPair N => pair.val.1 = i)).card ≤ d)
    (budget : 2*(d*p) ≤ c*(m+1)) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    let uWide := collisionPairCount N*(2*m)*(2*m)
    ∃ (B : Finset Triple) (q : ℕ),
      8*c*m+2*c+uWide ≤ B.card ∧ B.card ≤ 294*2^h*(44*c*m+6*c+8*uWide) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ q ≤ B.card ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (bad : Finset ↥B), bad.card ≤ p →
        ∀ (s : ℕ) (C : AffineMonotone.Circuit (↥B ⊕ ↥bad) s) (factor : ℝ),
          let F := fun w => AffineMonotone.eval C (complementedInputs bad w) C.output
          let bound := ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2
          (MinimumFactorApproximates B F 0 1 factor → L ≤ bound) ∧
          (factor < 1+((c-c/2 : ℕ) : ℝ) →
            MinimumFactorApproximates B F 1 (q : ℝ) factor → L ≤ bound) := by
  classical
  obtain ⟨B⟩ := sparse_partite_marked_board (pairs N (2*m)) (by omega) (by omega) h hTwo
  have source := list_lower_of_color_separator N m L lower
  have shore : B.q ≤ B.board.card := by rw [← B.balanced 0]; exact Finset.card_image_le
  refine ⟨B.board,B.q,?_,?_,B.girth,B.degree,B.satisfiable,B.qPos,shore,B.balanced,?_⟩
  · have bound := B.lower
    rw [card_test] at bound
    convert bound using 1; ring
  · have bound := B.size
    rw [card_test] at bound
    convert bound using 1; ring
  intro bad few
  let tests := Finset.univ.filter (fun e : Test N (2*m) => B.mark e ∈ bad)
  have count : tests.card ≤ bad.card := by
    let into : ↥tests → ↥bad := fun e => ⟨B.mark e.val, (Finset.mem_filter.mp e.property).2⟩
    have injective : Function.Injective into := by
      intro e t same
      exact Subtype.ext (B.mark.injective (congrArg Subtype.val same))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into injective
  obtain ⟨ignored,j,charged,unused⟩ := exists_budgeted_embedding_avoiding_tests N m d tests leftDegree
  have doubled : (m+1)*(2*ignored.card) ≤ (m+1)*c := calc
    _ = 2*((m+1)*ignored.card) := by ring
    _ ≤ 2*(d*tests.card) := Nat.mul_le_mul_left _ charged
    _ ≤ 2*(d*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (count.trans few))
    _ ≤ _ := by simpa only [Nat.mul_comm c] using budget
  have cardBound : 2*ignored.card ≤ c := Nat.le_of_mul_le_mul_left doubled (by omega)
  have retainedNat : c-c/2 ≤ c-ignored.card := by omega
  have retainedReal : ((c-c/2 : ℕ) : ℝ) ≤ ((c-ignored.card : ℕ) : ℝ) := by exact_mod_cast retainedNat
  have positive : (0 : ℝ) < ((c-ignored.card : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < c-ignored.card by omega)
  have avoids (e : Test N m) (kept : e.1 ∉ ignored) : B.mark (embedTests N j e) ∉ bad := by
    intro mark
    exact unused e kept (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mark⟩)
  intro _ C factor
  have liftBound (base scale : ℝ) (nonnegative : 0 ≤ scale)
      (gap : factor*(base*(B.q : ℝ)) < base*(B.q : ℝ)+scale*((c-ignored.card : ℕ) : ℝ))
      (approx : MinimumFactorApproximates B.board
        (fun w => AffineMonotone.eval C (complementedInputs bad w) C.output) base scale factor) :
      L ≤ ScaledMaxPlus.compressionBudget (collisionPairCount N*m*m) C.nonlinearGates.card+
        2*(collisionPairCount N*m*m)+2 := by
    have result := source _ (retained_minimum_color_separator B j ignored bad avoids
      C base scale factor mPos cPos nonnegative gap approx)
    simpa only [card_test] using result
  constructor
  · intro approx
    exact liftBound 0 1 (by norm_num) (by simpa using positive) approx
  · intro factorBound approx
    have qPos : (0 : ℝ) < B.q := by exact_mod_cast B.qPos
    have factorGap : factor*(B.q : ℝ) < (1+((c-c/2 : ℕ) : ℝ))*(B.q : ℝ) :=
      mul_lt_mul_of_pos_right factorBound qPos
    have gap : factor*(1*(B.q : ℝ)) < 1*(B.q : ℝ)+(B.q : ℝ)*((c-ignored.card : ℕ) : ℝ) := by
      have gapBound := mul_le_mul_of_nonneg_left retainedReal qPos.le
      linarith only [factorGap, gapBound]
    exact liftBound 1 (B.q : ℝ) qPos.le gap approx

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open scoped BigOperators

variable {k c : ℕ}

private def colorUsers (N : Fin k → Finset (Fin c)) (a : Fin c) : Finset (Fin k) :=
  Finset.univ.filter (fun i => a ∈ N i)

private def neighbors (N : Fin k → Finset (Fin c)) (i : Fin k) : Finset (Fin k) :=
  (N i).biUnion (fun a => (colorUsers N a).erase i)

private theorem mem_neighbors (N : Fin k → Finset (Fin c)) (i j : Fin k) :
    j ∈ neighbors N i ↔ j ≠ i ∧ ¬ Disjoint (N i) (N j) := by
  simp only [neighbors, colorUsers, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨a, here, different, there⟩
    exact ⟨different, a, here, there⟩
  · rintro ⟨different, a, here, there⟩
    exact ⟨a, here, different, there⟩

private theorem neighbors_card (N : Fin k → Finset (Fin c))
    (four : ∀ i, (N i).card ≤ 4) (eight : ∀ a, (colorUsers N a).card ≤ 8) (i : Fin k) :
    (neighbors N i).card ≤ 28 := by
  calc
    _ ≤ ∑ a ∈ N i, ((colorUsers N a).erase i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ N i, (7 : ℕ) := by
      refine Finset.sum_le_sum (fun a member => ?_)
      have owns : i ∈ colorUsers N a := by simp [colorUsers, member]
      rw [Finset.card_erase_of_mem owns]
      have bound := eight a
      omega
    _ = (N i).card*7 := by simp
    _ ≤ 4*7 := Nat.mul_le_mul_right 7 (four i)
    _ = _ := rfl

private def orientedPair (N : Fin k → Finset (Fin c)) (t : PartPair N × Bool) :
    Σ i : Fin k, ↥(neighbors N i) :=
  if t.2 then
    ⟨t.1.val.2, ⟨t.1.val.1, (mem_neighbors N _ _).mpr
      ⟨ne_of_lt t.1.property.1, fun disjoint => t.1.property.2 disjoint.symm⟩⟩⟩
  else
    ⟨t.1.val.1, ⟨t.1.val.2, (mem_neighbors N _ _).mpr
      ⟨(ne_of_lt t.1.property.1).symm, t.1.property.2⟩⟩⟩

private theorem orientedPair_injective (N : Fin k → Finset (Fin c)) :
    Function.Injective (orientedPair N) := by
  rintro ⟨p,dir⟩ ⟨q,other⟩ equal
  have endpoints := congrArg (fun v : (Σ i : Fin k, ↥(neighbors N i)) => (v.1,v.2.val)) equal
  cases dir <;> cases other
  · have same : p.val = q.val := by simpa [orientedPair] using endpoints
    exact Prod.ext (Subtype.ext same) rfl
  · have opposite : p.val = (q.val.2,q.val.1) := by simpa [orientedPair] using endpoints
    have wrong : q.val.2 < q.val.1 := by simpa only [opposite] using p.property.1
    exact (lt_asymm q.property.1 wrong).elim
  · have opposite : q.val = (p.val.2,p.val.1) := by simpa [orientedPair] using endpoints.symm
    have wrong : p.val.2 < p.val.1 := by simpa only [opposite] using q.property.1
    exact (lt_asymm p.property.1 wrong).elim
  · have reversed : (p.val.2,p.val.1) = (q.val.2,q.val.1) := by
      simpa [orientedPair] using endpoints
    have same : p.val = q.val := congrArg (fun v : Fin k × Fin k => (v.2,v.1)) reversed
    exact Prod.ext (Subtype.ext same) rfl

/-- A list of at most four colors, each occurring in at most eight lists,
meets at most 28 other lists. Count each collision at its two endpoints. -/
theorem bounded_color_list_collisions (N : Fin (2*c) → Finset (Fin c))
    (four : ∀ i, (N i).card ≤ 4)
    (eight : ∀ a, (Finset.univ.filter (fun i => a ∈ N i)).card ≤ 8) :
    (∀ i, (Finset.univ.filter (fun p : PartPair N => p.val.1 = i)).card ≤ 28) ∧
      collisionPairCount N ≤ 28*c := by
  have degree (i : Fin (2*c)) := neighbors_card N four eight i
  constructor
  · intro i
    refine (Finset.card_le_card_of_injOn (t := neighbors N i) (fun p : PartPair N => p.val.2)
      ?_ ?_).trans (degree i)
    · intro p member
      have first := (Finset.mem_filter.mp member).2
      have connected : p.val.2 ∈ neighbors N p.val.1 :=
        (mem_neighbors N _ _).mpr ⟨(ne_of_lt p.property.1).symm, p.property.2⟩
      exact first ▸ connected
    · intro p hp q hq same
      apply Subtype.ext
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) same
  · have cardPairs : Fintype.card (PartPair N) = collisionPairCount N :=
      Fintype.card_subtype (fun p : Fin (2*c) × Fin (2*c) =>
        p.1 < p.2 ∧ ¬ Disjoint (N p.1) (N p.2))
    have orientations := Fintype.card_le_of_injective (orientedPair N) (orientedPair_injective N)
    rw [Fintype.card_prod, Fintype.card_bool, cardPairs, Fintype.card_sigma] at orientations
    simp only [Fintype.card_coe] at orientations
    have total : (∑ i : Fin (2*c), (neighbors N i).card) ≤ (2*c)*28 := by
      calc
        _ ≤ ∑ _ : Fin (2*c), (28 : ℕ) := Finset.sum_le_sum (fun i _ => degree i)
        _ = _ := by simp [Nat.mul_comm]
    omega

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

variable {c : ℕ}

/-- The four-color, eight-use case supplies the complement budget and
explicit triple bound for the family theorem. -/
theorem budgeted_color_list_parameters (N : Fin (2*c) → Finset (Fin c)) (m h : ℕ)
    (mPos : 0 < m) (four : ∀ i, (N i).card ≤ 4)
    (eight : ∀ a, (Finset.univ.filter (fun i => a ∈ N i)).card ≤ 8) :
    (∀ i, (Finset.univ.filter (fun pair : PartPair N => pair.val.1 = i)).card ≤ 28) ∧
    2*(28*(c*(m+1)/56)) ≤ c*(m+1) ∧
    294*2^h*(44*c*m+6*c+8*(collisionPairCount N*(2*m)*(2*m))) ≤
      278124*2^h*c*m*m := by
  obtain ⟨degree, total⟩ := bounded_color_list_collisions N four eight
  refine ⟨degree, ?_, ?_⟩
  · calc
      _ = (c*(m+1)/56)*56 := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  have wide : collisionPairCount N*(2*m)*(2*m) ≤ 112*c*m*m := calc
    _ ≤ (28*c)*(2*m)*(2*m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ total)
    _ = _ := by ring
  have linear : 44*c*m ≤ 44*c*m*m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (44*c*m) (show 1 ≤ m by omega)
  have constant : 6*c ≤ 6*c*m*m := by
    have one := Nat.mul_le_mul_left (6*c) (show 1 ≤ m by omega)
    have two := Nat.mul_le_mul_left (6*c*m) (show 1 ≤ m by omega)
    simpa only [Nat.mul_one] using one.trans (by simpa only [Nat.mul_one] using two)
  calc
    _ ≤ 294*2^h*(44*c*m*m+6*c*m*m+8*(112*c*m*m)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add linear constant) (Nat.mul_le_mul_left 8 wide))
    _ = _ := by ring

end PEqualNP.SparsePartite.Collision
