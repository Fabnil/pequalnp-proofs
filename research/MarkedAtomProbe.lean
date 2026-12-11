import Mathlib

namespace PEqualNP.Research.MarkedAtomProbe

open scoped BigOperators

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def weight (probe : ι → K) (x : ι → Bool) : K :=
  ∏ i, if x i then 1 else -probe i

def markedAtom (phase : ι → K) (mark : Finset ι) (x : ι → Bool) : K :=
  ∏ i, if x i then phase i else if i ∈ mark then 0 else 1

theorem transform_markedAtom (probe phase : ι → K) (mark : Finset ι) :
    (∑ x : ι → Bool, weight probe x * markedAtom phase mark x) =
      ∏ i, (phase i - (if i ∈ mark then 0 else probe i)) := by
  classical
  simp only [weight, markedAtom, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
    (if b then 1 else -probe i) * (if b then phase i else if i ∈ mark then 0 else 1))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases h : i ∈ mark <;> simp [h, sub_eq_add_neg]

def matchSet {α : Type*} [DecidableEq α] (probe phase : ι → α) : Finset ι :=
  Finset.univ.filter (fun i => probe i = phase i)

variable [DecidableEq K]

theorem transform_markedAtom_zero_of_match
    (probe phase : ι → K) (mark : Finset ι)
    (h : ¬matchSet probe phase ⊆ mark) :
    (∑ x : ι → Bool, weight probe x * markedAtom phase mark x) = 0 := by
  classical
  rw [transform_markedAtom]
  obtain ⟨i, hi, hm⟩ := Finset.not_subset.mp h
  have same : probe i = phase i := (Finset.mem_filter.mp hi).2
  have hzero : phase i - (if i ∈ mark then 0 else probe i) = 0 := by simp [same, hm]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hzero

theorem singleton_expansion_match_subset_of_mark {J : Type*} [Fintype J]
    (probe : ι → K) (phase : J → ι → K) (marks : J → Finset (Finset ι))
    (coeff : J → Finset ι → K) (value : K) (hn : value ≠ 0)
    (hp : ∀ i, probe i ≠ 0)
    (hexp : ∀ x : ι → Bool,
      (∑ j, ∑ mark ∈ marks j, coeff j mark * markedAtom (phase j) mark x) =
        if x = (fun _ => false) then value else 0) :
    ∃ j, ∃ mark ∈ marks j, matchSet probe (phase j) ⊆ mark := by
  classical
  by_contra! h
  have zeroTransform :
      (∑ x : ι → Bool, weight probe x *
        ∑ j, ∑ mark ∈ marks j, coeff j mark * markedAtom (phase j) mark x) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro mark hm
    have factor (x : ι → Bool) :
        weight probe x * (coeff j mark * markedAtom (phase j) mark x) =
          coeff j mark * (weight probe x * markedAtom (phase j) mark x) := by
      ring
    simp_rw [factor, ← Finset.mul_sum]
    rw [transform_markedAtom_zero_of_match]
    · simp
    · exact h j mark hm
  simp only [hexp, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at zeroTransform
  have nonzero : weight probe (fun _ : ι => false) ≠ 0 := by
    unfold weight
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (hp i))
  exact (mul_ne_zero nonzero hn) zeroTransform

theorem singleton_expansion_has_probe_with_few_matches {J : Type*} [Fintype J]
    (probe : ι → K) (phase : J → ι → K) (marks : J → Finset (Finset ι))
    (coeff : J → Finset ι → K) (r : ℕ) (value : K) (hn : value ≠ 0)
    (hp : ∀ i, probe i ≠ 0) (hdeg : ∀ j mark, mark ∈ marks j → mark.card ≤ r)
    (hexp : ∀ x : ι → Bool,
      (∑ j, ∑ mark ∈ marks j, coeff j mark * markedAtom (phase j) mark x) =
        if x = (fun _ => false) then value else 0) :
    ∃ j, (matchSet probe (phase j)).card ≤ r := by
  obtain ⟨j, mark, hm, hsub⟩ :=
    singleton_expansion_match_subset_of_mark probe phase marks coeff value hn hp hexp
  exact ⟨j, (Finset.card_le_card hsub).trans (hdeg j mark hm)⟩

theorem exactMatch_card {α : Type*} [Fintype α] [DecidableEq α]
    (phase : ι → α) (marks : Finset ι) :
    (Finset.univ.filter (fun h => matchSet h phase = marks)).card =
      (Fintype.card α - 1) ^ (Fintype.card ι - marks.card) := by
  classical
  let allowed (i : ι) : Finset α :=
    if i ∈ marks then {phase i} else Finset.univ.erase (phase i)
  have eq : Finset.univ.filter (fun h => matchSet h phase = marks) =
      Fintype.piFinset allowed := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hh i
      have hiff : h i = phase i ↔ i ∈ marks := by
        rw [← hh]
        simp [matchSet]
      by_cases hi : i ∈ marks
      · simp [allowed, hi, hiff.mpr hi]
      · simp [allowed, hi, mt hiff.mp hi]
    · intro hh
      ext i
      have hpos := hh i
      by_cases hi : i ∈ marks
      · simpa [allowed, matchSet, hi] using hpos
      · simpa [allowed, matchSet, hi] using hpos
  rw [eq, Fintype.card_piFinset]
  have hcard (i : ι) :
      (allowed i).card = if i ∈ marks then 1 else Fintype.card α - 1 := by
    by_cases hi : i ∈ marks
    · simp [allowed, hi]
    · simp [allowed, hi, Finset.card_erase_of_mem (Finset.mem_univ (phase i))]
  simp only [hcard, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [← Finset.card_compl marks]
  congr 1
  ext i
  simp

theorem fixedMatchCount_card {α : Type*} [Fintype α] [DecidableEq α]
    (phase : ι → α) (k : ℕ) :
    (Finset.univ.filter (fun h => (matchSet h phase).card = k)).card =
      (Fintype.card ι).choose k * (Fintype.card α - 1) ^ (Fintype.card ι - k) := by
  classical
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (ι → α)) ((Finset.univ : Finset ι).powersetCard k)
      (fun h => matchSet h phase)
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hsum
  rw [← hsum]
  have hconst : ∀ T ∈ (Finset.univ : Finset ι).powersetCard k,
      (Finset.univ.filter (fun h => matchSet h phase = T)).card =
        (Fintype.card α - 1) ^ (Fintype.card ι - k) := by
    intro T hT
    rw [exactMatch_card, (Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_const_nat hconst, Finset.card_powersetCard, Finset.card_univ]

theorem fewMatches_card {α : Type*} [Fintype α] [DecidableEq α] (phase : ι → α) (r : ℕ) :
    (Finset.univ.filter (fun h => (matchSet h phase).card ≤ r)).card =
      ∑ k ∈ Finset.range (r + 1),
        (Fintype.card ι).choose k * (Fintype.card α - 1) ^ (Fintype.card ι - k) := by
  classical
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (ι → α)) (Finset.range (r + 1)) (fun h => (matchSet h phase).card)
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hsum
  rw [← hsum]
  exact Finset.sum_congr rfl (fun k _ => fixedMatchCount_card phase k)

theorem singleton_atom_expansion_binomial_bound {J α : Type*} [Fintype J] [Fintype α]
    [DecidableEq α] (roots : α → K) (hinj : Function.Injective roots)
    (hroot : ∀ a, roots a ≠ 0) (phase : J → ι → α) (marks : J → Finset (Finset ι))
    (coeff : J → Finset ι → K) (r : ℕ) (value : K) (hn : value ≠ 0)
    (hdeg : ∀ j mark, mark ∈ marks j → mark.card ≤ r)
    (hexp : ∀ x : ι → Bool,
      (∑ j, ∑ mark ∈ marks j, coeff j mark * markedAtom (roots ∘ phase j) mark x) =
        if x = (fun _ => false) then value else 0) :
    (Fintype.card α) ^ (Fintype.card ι) ≤ Fintype.card J *
      ∑ k ∈ Finset.range (r + 1),
        (Fintype.card ι).choose k * (Fintype.card α - 1) ^ (Fintype.card ι - k) := by
  classical
  let nearby (j : J) := Finset.univ.filter (fun h => (matchSet h (phase j)).card ≤ r)
  have cover : Finset.univ ⊆ (Finset.univ : Finset J).biUnion nearby := by
    intro h _
    obtain ⟨j, hj⟩ := singleton_expansion_has_probe_with_few_matches (roots ∘ h)
      (fun j => roots ∘ phase j) marks coeff r value hn (fun i => hroot (h i)) hdeg hexp
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have eq : matchSet (roots ∘ h) (roots ∘ phase j) = matchSet h (phase j) := by
      ext i
      simp [matchSet, hinj.eq_iff]
    simpa [eq] using hj
  calc
    _ = (Finset.univ : Finset (ι → α)).card := by simp
    _ ≤ ((Finset.univ : Finset J).biUnion nearby).card := Finset.card_le_card cover
    _ ≤ ∑ j, (nearby j).card := Finset.card_biUnion_le
    _ = _ := by simp [nearby, fewMatches_card]

theorem singleton_atom_expansion_hereditary_bound {J α : Type*} [Fintype J] [Fintype α]
    [DecidableEq α] (roots : α → K) (hinj : Function.Injective roots)
    (hroot : ∀ a, roots a ≠ 0) (phase : J → ι → α) (marks : J → Finset (Finset ι))
    (coeff : J → Finset ι → K) (allowed : Finset (Finset ι))
    (hdown : ∀ ⦃S T⦄, T ∈ allowed → S ⊆ T → S ∈ allowed)
    (hallowed : ∀ j, marks j ⊆ allowed) (value : K) (hn : value ≠ 0)
    (hexp : ∀ x : ι → Bool,
      (∑ j, ∑ mark ∈ marks j, coeff j mark * markedAtom (roots ∘ phase j) mark x) =
        if x = (fun _ => false) then value else 0) :
    (Fintype.card α) ^ (Fintype.card ι) ≤ Fintype.card J *
      ∑ T ∈ allowed, (Fintype.card α - 1) ^ (Fintype.card ι - T.card) := by
  classical
  let surviving (j : J) := Finset.univ.filter (fun h => matchSet h (phase j) ∈ allowed)
  have cover : Finset.univ ⊆ (Finset.univ : Finset J).biUnion surviving := by
    intro h _
    obtain ⟨j, mark, hm, hs⟩ := singleton_expansion_match_subset_of_mark
      (roots ∘ h) (fun j => roots ∘ phase j) marks coeff value hn (fun i => hroot (h i)) hexp
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have eq : matchSet (roots ∘ h) (roots ∘ phase j) = matchSet h (phase j) := by
      ext i
      simp [matchSet, hinj.eq_iff]
    exact hdown (hallowed j hm) (by simpa [eq] using hs)
  have hcard (j : J) : (surviving j).card =
      ∑ T ∈ allowed, (Fintype.card α - 1) ^ (Fintype.card ι - T.card) := by
    exact (Finset.sum_card_fiberwise_eq_card_filter Finset.univ allowed
      (fun h => matchSet h (phase j))).symm.trans
        (Finset.sum_congr rfl fun T _ => exactMatch_card (phase j) T)
  calc
    _ = (Finset.univ : Finset (ι → α)).card := by simp
    _ ≤ ((Finset.univ : Finset J).biUnion surviving).card := Finset.card_le_card cover
    _ ≤ ∑ j, (surviving j).card := Finset.card_biUnion_le
    _ = _ := by simp [hcard]

end PEqualNP.Research.MarkedAtomProbe

#print axioms PEqualNP.Research.MarkedAtomProbe.transform_markedAtom
#print axioms PEqualNP.Research.MarkedAtomProbe.transform_markedAtom_zero_of_match
#print axioms PEqualNP.Research.MarkedAtomProbe.exactMatch_card
#print axioms PEqualNP.Research.MarkedAtomProbe.fewMatches_card
#print axioms PEqualNP.Research.MarkedAtomProbe.singleton_atom_expansion_binomial_bound
#print axioms PEqualNP.Research.MarkedAtomProbe.singleton_atom_expansion_hereditary_bound
