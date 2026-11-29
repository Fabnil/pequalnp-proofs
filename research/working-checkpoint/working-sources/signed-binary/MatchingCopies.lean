import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.Outside.L_meta_61145 (NoShort)

private def copyTriple (r : ℕ) : (Fin r × Triple) ↪ Triple where
  toFun p i := Nat.pair p.1.val (p.2 i)
  inj' := by
    intro p q same
    have labels (i : Fin 3) : p.1.val = q.1.val ∧ p.2 i = q.2 i :=
      Nat.pair_eq_pair.mp (congrFun same i)
    exact Prod.ext (Fin.ext (labels 0).1) (funext fun i => (labels i).2)

/-- Each label records the copy number and its original value. -/
def matchingCopies (r : ℕ) (B : Finset Triple) : Finset Triple :=
  (Finset.univ ×ˢ B).map (copyTriple r)

private theorem mem_matchingCopies {r : ℕ} {B : Finset Triple} {t : Triple} :
    t ∈ matchingCopies r B ↔ ∃ l : Fin r, ∃ u ∈ B, copyTriple r (l, u) = t := by
  simp only [matchingCopies, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨l, u⟩, hu, h⟩
    exact ⟨l, u, hu, h⟩
  · rintro ⟨l, u, hu, h⟩
    exact ⟨(l, u), hu, h⟩

/-- The rows of the copied board are exactly the pairs of a copy number and an original row. -/
noncomputable def copyRows (r : ℕ) (B : Finset Triple) : (Fin r × ↥B) ≃ ↥(matchingCopies r B) :=
  Equiv.ofBijective (fun p => ⟨copyTriple r (p.1, p.2.val),
    mem_matchingCopies.mpr ⟨p.1, p.2.val, p.2.property, rfl⟩⟩) (by
    constructor
    · intro p q h
      have same := (copyTriple r).injective (congrArg Subtype.val h)
      have layers := congrArg (fun x : Fin r × Triple => x.1) same
      exact Prod.ext layers
        (Subtype.ext (congrArg (fun x : Fin r × Triple => x.2) same))
    · intro u
      obtain ⟨l, t, ht, eq⟩ := mem_matchingCopies.mp u.property
      exact ⟨(l, ⟨t, ht⟩), Subtype.ext eq⟩)

@[simp] theorem copyRows_apply (r : ℕ) (B : Finset Triple) (p : Fin r × ↥B) (i : Fin 3) :
    (copyRows r B p).val i = Nat.pair p.1.val (p.2.val i) := rfl

theorem card_matchingCopies (r : ℕ) (B : Finset Triple) : (matchingCopies r B).card = r*B.card := by
  simp [matchingCopies]

private def copyLabel (r : ℕ) : (Fin r × ℕ) ↪ ℕ where
  toFun p := Nat.pair p.1.val p.2
  inj' := by
    intro p q h
    have both := Nat.pair_eq_pair.mp h
    exact Prod.ext (Fin.ext both.1) both.2

theorem card_matchingCopies_shore (r : ℕ) (B : Finset Triple) (i : Fin 3) :
    ((matchingCopies r B).image (fun t => t i)).card = r*(B.image (fun t => t i)).card := by
  have image : (matchingCopies r B).image (fun t => t i) =
      (Finset.univ ×ˢ B.image (fun t => t i)).map (copyLabel r) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨l, u, hu, he⟩ := mem_matchingCopies.mp ht
      exact ⟨(l, u i), ⟨u, hu, rfl⟩, congrFun he i⟩
    · rintro ⟨⟨l, _⟩, ⟨u, hu, rfl⟩, eq⟩
      exact ⟨copyTriple r (l, u), mem_matchingCopies.mpr ⟨l, u, hu, rfl⟩, eq⟩
  simp [image]

private def oneCopy {r : ℕ} (l : Fin r) : Triple ↪ Triple :=
  ⟨fun u => copyTriple r (l, u), fun _ _ h =>
    congrArg (fun p : Fin r × Triple => p.2) ((copyTriple r).injective h)⟩

private theorem degreeFiber_copy (r : ℕ) (B : Finset Triple) (l : Fin r) (i : Fin 3) (j : ℕ) :
    degreeFiber (matchingCopies r B) i (Nat.pair l.val j) =
      (degreeFiber B i j).map (oneCopy l) := by
  ext t
  rw [mem_degreeFiber, Finset.mem_map]
  constructor
  · rintro ⟨ht, hi⟩
    obtain ⟨l', u, hu, he⟩ := mem_matchingCopies.mp ht
    have eq : Nat.pair l'.val (u i) = Nat.pair l.val j := (congrFun he i).trans hi
    obtain ⟨layer, label⟩ := Nat.pair_eq_pair.mp eq
    have same : l' = l := Fin.ext layer
    subst l'
    exact ⟨u, mem_degreeFiber.mpr ⟨hu, label⟩, he⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨mem, label⟩ := mem_degreeFiber.mp hu
    refine ⟨mem_matchingCopies.mpr ⟨l, u, mem, rfl⟩, ?_⟩
    change Nat.pair l.val (u i) = Nat.pair l.val j
    rw [label]

theorem degree_matchingCopies (r : ℕ) (B : Finset Triple)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) :
    ∀ i j, (degreeFiber (matchingCopies r B) i j).card ≤ 3 := by
  intro i j
  by_cases nonempty : (degreeFiber (matchingCopies r B) i j).Nonempty
  · obtain ⟨t, ht⟩ := nonempty
    obtain ⟨mem, label⟩ := mem_degreeFiber.mp ht
    obtain ⟨l, u, _, he⟩ := mem_matchingCopies.mp mem
    have eq : Nat.pair l.val (u i) = j := (congrFun he i).trans label
    rw [← eq, degreeFiber_copy, Finset.card_map]
    exact degree i (u i)
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.card_empty]
    decide

/-- Consecutive rows in a cycle share the copy number encoded in their common label. -/
theorem noShort_matchingCopies (r : ℕ) {h : ℕ} {B : Finset Triple} (short : NoShort h B) :
    NoShort h (matchingCopies r B) := by
  intro l hlen
  rintro ⟨e, a, injE, injA, hit⟩
  let row (j : Fin (l+2)) : Fin r × ↥B := (copyRows r B).symm ⟨e j, (hit j).1⟩
  have rowLabel (j : Fin (l+2)) (i : Fin 3) :
      Nat.pair (row j).1.val ((row j).2.val i) = e j i := by
    rw [← copyRows_apply r B (row j) i]
    change ((copyRows r B) ((copyRows r B).symm ⟨e j, (hit j).1⟩)).val i = _
    rw [Equiv.apply_symm_apply]
  have edges (j : Fin (l+2)) : (row j).1 = (row (j+1)).1 ∧
      (row j).2.val (a j).1 = (row (j+1)).2.val (a j).1 := by
    have equal := (((rowLabel j (a j).1).trans (hit j).2.1).trans (hit j).2.2.symm).trans
      (rowLabel (j+1) (a j).1).symm
    have both := Nat.pair_eq_pair.mp equal
    exact ⟨Fin.ext both.1, both.2⟩
  have oneLayer (j : Fin (l+2)) : (row j).1 = (row 0).1 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      simpa only [Fin.coeSucc_eq_succ] using (edges j.castSucc).1.symm.trans ih
  let label (j : Fin (l+2)) : Label := ((a j).1, (row j).2.val (a j).1)
  have code (j : Fin (l+2)) : a j = ((label j).1, Nat.pair (row 0).1.val (label j).2) := by
    refine Prod.ext ?_ ?_
    · rfl
    · change (a j).2 = Nat.pair (row 0).1.val ((row j).2.val (a j).1)
      rw [← oneLayer j, rowLabel]
      exact (hit j).2.1.symm
  refine short l hlen ⟨fun j => (row j).2.val, label, ?_, ?_, fun j => ?_⟩
  · intro j k same
    have rowEq : row j = row k :=
      Prod.ext ((oneLayer j).trans (oneLayer k).symm) (Subtype.ext same)
    apply injE
    funext i
    rw [← rowLabel j i, ← rowLabel k i, rowEq]
  · intro j k same
    apply injA
    rw [code j, code k, same]
  · exact ⟨(row j).2.property, rfl, (edges j).2.symm⟩

private def labelRows (B : Finset Triple) (p : Label) : Finset ↥B :=
  Finset.univ.filter (fun t => t.val p.1 = p.2)

private theorem incident_copy (r : ℕ) (B : Finset Triple) (l : Fin r) (i : Fin 3) (j : ℕ) :
    incident (matchingCopies r B) (i, Nat.pair l.val j) ↔ incident B (i, j) := by
  constructor
  · rintro ⟨t, ht, hl⟩
    obtain ⟨u, t', ht', h⟩ := mem_matchingCopies.mp ht
    have eq : Nat.pair u.val (t' i) = Nat.pair l.val j := (congrFun h i).trans hl
    exact ⟨t', ht', (Nat.pair_eq_pair.mp eq).2⟩
  · rintro ⟨t, ht, hj⟩
    refine ⟨copyTriple r (l, t), mem_matchingCopies.mpr ⟨l, t, ht, rfl⟩, ?_⟩
    change Nat.pair l.val (t i) = Nat.pair l.val j
    rw [show t i = j from hj]

private theorem copy_filter_card (r : ℕ) (B : Finset Triple) (flags : ↥(matchingCopies r B) → Bool)
    (l : Fin r) (i : Fin 3) (j : ℕ) :
    ((labelRows (matchingCopies r B) (i, Nat.pair l.val j)).filter (fun t => flags t = true)).card =
      ((labelRows B (i, j)).filter (fun t => flags (copyRows r B (l, t)) = true)).card := by
  let embed : ↥B ↪ ↥(matchingCopies r B) := ⟨fun t => copyRows r B (l, t), fun _ _ h =>
    congrArg (fun p : Fin r × ↥B => p.2) ((copyRows r B).injective h)⟩
  have same : (labelRows (matchingCopies r B) (i, Nat.pair l.val j)).filter
        (fun t => flags t = true) =
      ((labelRows B (i, j)).filter (fun t => flags (copyRows r B (l, t)) = true)).map embed := by
    ext t
    simp only [labelRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hl, flag⟩
      obtain ⟨⟨k, u⟩, rfl⟩ := (copyRows r B).surjective t
      have eq : Nat.pair k.val (u.val i) = Nat.pair l.val j := by
        simpa only [copyRows_apply] using hl
      obtain ⟨layer, value⟩ := Nat.pair_eq_pair.mp eq
      have sameLayer : k = l := Fin.ext layer
      subst k
      exact ⟨u, ⟨value, flag⟩, rfl⟩
    · rintro ⟨u, ⟨label, flag⟩, rfl⟩
      refine ⟨?_, flag⟩
      change (copyRows r B (l, u)).val i = Nat.pair l.val j
      rw [copyRows_apply, label]
  rw [same, Finset.card_map]

/-- A perfect selection on the union is exactly a perfect selection on every copy. -/
theorem satisfies_matchingCopies_iff (r : ℕ) (B : Finset Triple)
    (flags : ↥(matchingCopies r B) → Bool) :
    Satisfies flags (perfectCNF (matchingCopies r B)) ↔
      ∀ l : Fin r, Satisfies (fun t => flags (copyRows r B (l, t))) (perfectCNF B) := by
  classical
  have copiesIff := satisfies_cover_iff flags (labelRows (matchingCopies r B))
    (incident (matchingCopies r B))
  have originalIff (l : Fin r) := satisfies_cover_iff (fun t => flags (copyRows r B (l, t)))
    (labelRows B) (incident B)
  constructor
  · intro sat l
    apply (originalIff l).mpr
    rintro ⟨i, j⟩
    have atCopy := copiesIff.mp sat (i, Nat.pair l.val j)
    simpa only [copy_filter_card r B flags l i j, incident_copy r B l i j] using atCopy
  · intro sat
    apply copiesIff.mpr
    rintro ⟨i, j⟩
    by_cases present : incident (matchingCopies r B) (i, j)
    · obtain ⟨t, ht, hi⟩ := present
      obtain ⟨l, u, _, he⟩ := mem_matchingCopies.mp ht
      have eq : Nat.pair l.val (u i) = j := (congrFun he i).trans hi
      rw [← eq, copy_filter_card, incident_copy]
      exact (originalIff l).mp (sat l) (i, u i)
    · rw [ite_eq_right present]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact present ⟨t.val, t.property, (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2⟩

end PEqualNP.ResolutionCover.PerfectCover
