import PEqualNP.Defs

namespace PnpResearch.PlaneOrder3

open scoped BigOperators

abbrev Vertex := Fin 13

def Incidence (p l : Vertex) : Prop :=
  p - l ∈ ({0, 1, 3, 9} : Finset Vertex)

instance (p l : Vertex) : Decidable (Incidence p l) :=
  inferInstanceAs (Decidable (p - l ∈ ({0, 1, 3, 9} : Finset Vertex)))

def missed (P L : Finset Vertex) : Finset (Vertex × Vertex) :=
  (Pᶜ ×ˢ Lᶜ).filter fun e => Incidence e.1 e.2

@[simp] theorem mem_missed {P L : Finset Vertex} {p l : Vertex} :
    (p, l) ∈ missed P L ↔ p ∉ P ∧ l ∉ L ∧ Incidence p l := by
  simp only [missed, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, and_assoc]

private theorem pointDegree : ∀ p : Vertex,
    (Finset.univ.filter (Incidence p)).card = 4 := by decide +kernel

private theorem lineDegree : ∀ l : Vertex,
    (Finset.univ.filter (fun p => Incidence p l)).card = 4 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem pointThin : ∀ p q : Vertex, p ≠ q →
    (Finset.univ.filter (fun l => Incidence p l ∧ Incidence q l)).card ≤ 1 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem lineThin : ∀ l m : Vertex, l ≠ m →
    (Finset.univ.filter (fun p => Incidence p l ∧ Incidence p m)).card ≤ 1 := by
  decide +kernel

section Counting

variable (I : Vertex → Vertex → Prop) [DecidableRel I]

private def entry (p l : Vertex) : ℕ := if I p l then 1 else 0

private def edgeCount (P L : Finset Vertex) : ℕ :=
  ∑ l ∈ L, ∑ p ∈ P, entry I p l

private theorem edgeCount_eq_card (P L : Finset Vertex) :
    edgeCount I P L = ((P ×ˢ L).filter fun e => I e.1 e.2).card := by
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_comm

private theorem complementCount
    (degree : ∀ l, (Finset.univ.filter (fun p => I p l)).card = 4)
    (P U : Finset Vertex) : edgeCount I P U + edgeCount I Pᶜ U = 4 * U.card := by
  unfold edgeCount
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _l ∈ U, 4 := by
      apply Finset.sum_congr rfl
      intro l _
      have split : Disjoint P Pᶜ := Finset.disjoint_left.mpr (by simp)
      rw [← Finset.sum_union split, Finset.union_compl]
      simp only [entry, Finset.sum_boole, Nat.cast_id, degree]
    _ = _ := by simp [Nat.mul_comm]

private theorem secondMoment
    (thin : ∀ p q, p ≠ q → (Finset.univ.filter (fun l => I p l ∧ I q l)).card ≤ 1)
    (P U : Finset Vertex) (extra : ℕ)
    (bound : ∀ p, (U.filter (I p)).card ≤ extra + 1) :
    (∑ l ∈ U, (∑ p ∈ P, entry I p l)^2) ≤ P.card * (P.card + extra) := by
  have swap (p : Vertex) : (∑ l ∈ U, ∑ q ∈ P, entry I p l * entry I q l) =
      ∑ q ∈ P, ∑ l ∈ U, entry I p l * entry I q l := Finset.sum_comm
  have pairBound (p q : Vertex) :
      (∑ l ∈ U, entry I p l * entry I q l) ≤ if p = q then extra + 1 else 1 := by
    have term (l : Vertex) : entry I p l * entry I q l = if I p l ∧ I q l then 1 else 0 := by
      by_cases hp : I p l <;> by_cases hq : I q l <;> simp [entry, hp, hq]
    simp_rw [term]
    rw [Finset.sum_boole]
    have included : (U.filter fun l => I p l ∧ I q l) ⊆
        (Finset.univ.filter fun l => I p l ∧ I q l) := by
      intro l h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
    by_cases equal : p = q
    · subst q
      simpa using bound p
    · rw [ite_eq_right equal]
      apply (Finset.card_le_card included).trans
      exact thin p q equal
  calc
    _ = ∑ l ∈ U, ∑ p ∈ P, ∑ q ∈ P, entry I p l * entry I q l := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      exact Nat.mul_comm _ _
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ l ∈ U, entry I p l * entry I q l := by
      rw [Finset.sum_comm]
      simp only [swap]
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, if p = q then extra + 1 else 1 :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => pairBound p q
    _ = _ := by
      have inner (p : Vertex) (hp : p ∈ P) :
          (∑ q ∈ P, if p = q then extra + 1 else 1) = P.card + extra := by
        simp_rw [show ∀ q : Vertex,
          (if p = q then extra + 1 else 1) = 1 + if q = p then extra else 0 by
          intro q
          by_cases h : p = q <;> simp [h, eq_comm, Nat.add_comm]]
        simp [Finset.sum_add_distrib, hp]
      rw [Finset.sum_congr rfl inner]
      simp

private theorem squareBound
    (thin : ∀ p q, p ≠ q → (Finset.univ.filter (fun l => I p l ∧ I q l)).card ≤ 1)
    (P U : Finset Vertex) (extra : ℕ)
    (bound : ∀ p, (U.filter (I p)).card ≤ extra + 1) :
    (edgeCount I P U)^2 ≤ U.card * (P.card * (P.card + extra)) := by
  have cauchy : (edgeCount I P U)^2 ≤ U.card * ∑ l ∈ U, (∑ p ∈ P, entry I p l)^2 := by
    simpa [edgeCount] using (Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℕ))
      (fun l => ∑ p ∈ P, entry I p l))
  exact cauchy.trans (Nat.mul_le_mul_left U.card (secondMoment I thin P U extra bound))

private theorem degreeFourBound
    (degree : ∀ p, (Finset.univ.filter (I p)).card = 4) (U : Finset Vertex) (p : Vertex) :
    (U.filter (I p)).card ≤ 4 := by
  rw [← degree p]
  exact Finset.card_le_card (Finset.filter_subset_filter (I p) (Finset.subset_univ _))

private theorem finiteGap : ∀ k : Fin 7, 2 ≤ k.val →
    k.val * (k.val * (k.val + 3)) < (4 * k.val - 3)^2 := by decide +kernel

private theorem smallSide
    (rowDegree : ∀ p, (Finset.univ.filter (I p)).card = 4)
    (columnDegree : ∀ l, (Finset.univ.filter (fun p => I p l)).card = 4)
    (thin : ∀ p q, p ≠ q → (Finset.univ.filter (fun l => I p l ∧ I q l)).card ≤ 1)
    (P U : Finset Vertex) (same : U.card = P.card) (small : P.card ≤ 6)
    (few : edgeCount I Pᶜ U ≤ 3) : P.card ≤ 1 := by
  by_contra! large
  have mass := complementCount I columnDegree P U
  rw [same] at mass
  have lower : 4 * P.card - 3 ≤ edgeCount I P U := by omega
  have lowerSq : (4 * P.card - 3)^2 ≤ (edgeCount I P U)^2 :=
    Nat.pow_le_pow_left lower _
  have upper := squareBound I thin P U 3 (degreeFourBound I rowDegree U)
  rw [same] at upper
  have gap := finiteGap ⟨P.card, by omega⟩ (show 2 ≤ P.card by omega)
  exact (not_le_of_gt gap) (lowerSq.trans upper)

private theorem singletonSide
    (columnDegree : ∀ l, (Finset.univ.filter (fun p => I p l)).card = 4)
    (p l : Vertex) (few : edgeCount I ({p}ᶜ) {l} ≤ 3) :
    I p l ∧ edgeCount I ({p}ᶜ) {l} = 3 := by
  have mass := complementCount I columnDegree {p} {l}
  have single : edgeCount I {p} {l} = if I p l then 1 else 0 := by
    simp only [edgeCount, Finset.sum_singleton, entry]
  rw [single, Finset.card_singleton, Nat.mul_one] at mass
  by_cases incident : I p l
  · refine ⟨incident, ?_⟩
    rw [ite_eq_left incident] at mass
    omega
  · rw [ite_eq_right incident] at mass
    omega

private theorem fiveOmissionGap : ∀ k : Fin 7, 1 ≤ k.val →
    (k.val + 1) * (k.val * (k.val + 3)) < (4 * k.val - 1)^2 := by decide +kernel

private theorem emptySide
    (rowDegree : ∀ p, (Finset.univ.filter (I p)).card = 4)
    (columnDegree : ∀ l, (Finset.univ.filter (fun p => I p l)).card = 4)
    (thin : ∀ p q, p ≠ q → (Finset.univ.filter (fun l => I p l ∧ I q l)).card ≤ 1)
    (P U : Finset Vertex) (size : U.card = P.card + 1) (small : P.card ≤ 6)
    (few : edgeCount I Pᶜ U ≤ 5) : P.card = 0 := by
  by_contra positive
  have mass := complementCount I columnDegree P U
  rw [size] at mass
  have lower : 4 * P.card - 1 ≤ edgeCount I P U := by omega
  have upper := squareBound I thin P U 3 (degreeFourBound I rowDegree U)
  rw [size] at upper
  have gap := fiveOmissionGap ⟨P.card, by omega⟩ (show 1 ≤ P.card by omega)
  exact (not_le_of_gt gap) ((Nat.pow_le_pow_left lower 2).trans upper)

private theorem mixedFiveGap : ∀ k : Fin 7, 3 ≤ k.val →
    k.val * (k.val * (k.val + min 3 (k.val - 1))) < (4 * k.val - 5)^2 := by
  decide +kernel

private theorem mixedSideUpToFive
    (rowDegree : ∀ p, (Finset.univ.filter (I p)).card = 4)
    (columnDegree : ∀ l, (Finset.univ.filter (fun p => I p l)).card = 4)
    (thin : ∀ p q, p ≠ q → (Finset.univ.filter (fun l => I p l ∧ I q l)).card ≤ 1)
    (P U : Finset Vertex) (same : U.card = P.card) (small : P.card ≤ 6)
    (few : edgeCount I Pᶜ U ≤ 5) :
    P.card ≤ 2 ∧ (P.card = 2 → edgeCount I Pᶜ U = 5) := by
  have mass := complementCount I columnDegree P U
  rw [same] at mass
  have squareBoundWithSmallSide :
      (edgeCount I P U)^2 ≤ P.card * (P.card * (P.card + min 3 (P.card - 1))) := by
    have bound (p : Vertex) : (U.filter (I p)).card ≤ min 3 (P.card - 1) + 1 := by
      have degree := degreeFourBound I rowDegree U p
      have count := Finset.card_filter_le U (I p)
      omega
    simpa only [same] using squareBound I thin P U (min 3 (P.card - 1)) bound
  constructor
  · by_contra! large
    have lower : 4 * P.card - 5 ≤ edgeCount I P U := by omega
    have gap := mixedFiveGap ⟨P.card, by omega⟩ (show 3 ≤ P.card by omega)
    exact (not_le_of_gt gap) ((Nat.pow_le_pow_left lower 2).trans squareBoundWithSmallSide)
  · intro two
    have upper : (edgeCount I P U)^2 ≤ 12 := by
      simpa [two] using squareBoundWithSmallSide
    have lower : edgeCount I P U ≤ 3 := by
      by_contra! bad
      have contradiction : 4^2 ≤ (edgeCount I P U)^2 := Nat.pow_le_pow_left bad 2
      omega
    omega

end Counting

/-- Covering all but three incidences with thirteen vertices uses at most one vertex on a side. -/
theorem fewOmissions_centers (P L : Finset Vertex) (centers : P.card + L.card = 13)
    (few : (missed P L).card ≤ 3) : P.card ≤ 1 ∨ L.card ≤ 1 := by
  have fewCount : edgeCount Incidence Pᶜ Lᶜ ≤ 3 := by
    simpa [edgeCount_eq_card, missed] using few
  by_cases hp : P.card ≤ 6
  · have same : Lᶜ.card = P.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    exact Or.inl (smallSide Incidence pointDegree lineDegree pointThin P Lᶜ same hp fewCount)
  · have hl : L.card ≤ 6 := by omega
    have same : Pᶜ.card = L.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have transposed : edgeCount (fun l p => Incidence p l) Lᶜ Pᶜ = edgeCount Incidence Pᶜ Lᶜ :=
      Finset.sum_comm
    exact Or.inr (smallSide (fun l p => Incidence p l) lineDegree pointDegree lineThin
      L Pᶜ same hl (transposed ▸ fewCount))

/-- With one point center and twelve line centers, all three omissions occur at the omitted line. -/
theorem singletonPoint_centers (p l : Vertex) (few : (missed {p} ({l}ᶜ)).card ≤ 3) :
    Incidence p l ∧ (missed {p} ({l}ᶜ)).card = 3 := by
  have count : edgeCount Incidence ({p}ᶜ) {l} = (missed {p} ({l}ᶜ)).card := by
    rw [edgeCount_eq_card]
    simp [missed]
  rw [← count] at few ⊢
  exact singletonSide Incidence lineDegree p l few

/-- With one line center and twelve point centers, all three omissions occur at the omitted point. -/
theorem singletonLine_centers (p l : Vertex) (few : (missed ({p}ᶜ) {l}).card ≤ 3) :
    Incidence p l ∧ (missed ({p}ᶜ) {l}).card = 3 := by
  have swap : edgeCount (fun l' p' => Incidence p' l') ({l}ᶜ) {p} =
      edgeCount Incidence {p} ({l}ᶜ) := Finset.sum_comm
  have count : edgeCount Incidence {p} ({l}ᶜ) = (missed ({p}ᶜ) {l}).card := by
    rw [edgeCount_eq_card]
    simp [missed]
  rw [← count, ← swap] at few ⊢
  exact singletonSide (fun l' p' => Incidence p' l') pointDegree l p few

/-- Twelve vertices covering all but five incidences must all be on one side. -/
theorem twelveCenters_pure (P L : Finset Vertex) (centers : P.card + L.card = 12)
    (few : (missed P L).card ≤ 5) : P.card = 0 ∨ L.card = 0 := by
  have fewCount : edgeCount Incidence Pᶜ Lᶜ ≤ 5 := by
    simpa [edgeCount_eq_card, missed] using few
  by_cases hp : P.card ≤ 6
  · have size : Lᶜ.card = P.card + 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    exact Or.inl (emptySide Incidence pointDegree lineDegree pointThin P Lᶜ size hp fewCount)
  · have hl : L.card ≤ 6 := by omega
    have size : Pᶜ.card = L.card + 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have transpose : edgeCount (fun l p => Incidence p l) Lᶜ Pᶜ = edgeCount Incidence Pᶜ Lᶜ :=
      Finset.sum_comm
    exact Or.inr
      (emptySide (fun l p => Incidence p l) lineDegree pointDegree lineThin
        L Pᶜ size hl (transpose ▸ fewCount))

/-- Thirteen centers covering all but five incidences have at most two on one side.
If both sides have at least two, there are exactly five uncovered incidences. -/
theorem fiveOmissions_centers (P L : Finset Vertex) (centers : P.card + L.card = 13)
    (few : (missed P L).card ≤ 5) :
    (P.card ≤ 2 ∨ L.card ≤ 2) ∧ (2 ≤ P.card → 2 ≤ L.card → (missed P L).card = 5) := by
  have count : edgeCount Incidence Pᶜ Lᶜ = (missed P L).card := by
    rw [edgeCount_eq_card]
    rfl
  rw [← count] at few ⊢
  by_cases hp : P.card ≤ 6
  · have same : Lᶜ.card = P.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨side, exactFive⟩ :=
      mixedSideUpToFive Incidence pointDegree lineDegree pointThin P Lᶜ same hp few
    exact ⟨Or.inl side, fun two _ => exactFive (by omega)⟩
  · have hl : L.card ≤ 6 := by omega
    have same : Pᶜ.card = L.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have transpose : edgeCount (fun l p => Incidence p l) Lᶜ Pᶜ = edgeCount Incidence Pᶜ Lᶜ :=
      Finset.sum_comm
    obtain ⟨side, exactFive⟩ :=
      mixedSideUpToFive (fun l p => Incidence p l) lineDegree pointDegree lineThin
        L Pᶜ same hl (transpose ▸ few)
    exact ⟨Or.inr side, fun _ two => transpose ▸ exactFive (by omega)⟩

/-- Five deleted incidences preserve the cover number when no vertex becomes isolated. -/
theorem minCoverAfterFive (removed : Finset (Vertex × Vertex)) (few : removed.card ≤ 5)
    (pointLive : ∀ p, ∃ l, Incidence p l ∧ (p, l) ∉ removed)
    (lineLive : ∀ l, ∃ p, Incidence p l ∧ (p, l) ∉ removed)
    (P L : Finset Vertex)
    (cover : ∀ p l, Incidence p l → (p, l) ∉ removed → p ∈ P ∨ l ∈ L) :
    13 ≤ P.card + L.card := by
  by_contra! small
  obtain ⟨P', sub, _, cards⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ P) (show P.card ≤ 12 - L.card by omega)
    (show 12 - L.card ≤ (Finset.univ : Finset Vertex).card by simp; omega)
  have covers' (p l : Vertex) (adj : Incidence p l) (kept : (p, l) ∉ removed) :
      p ∈ P' ∨ l ∈ L := (cover p l adj kept).imp (fun member => sub member) id
  have missedSubset : missed P' L ⊆ removed := by
    rintro ⟨p, l⟩ member
    obtain ⟨noPoint, noLine, adj⟩ := mem_missed.mp member
    by_contra kept
    exact (covers' p l adj kept).elim noPoint noLine
  rcases twelveCenters_pure P' L (by omega) ((Finset.card_le_card missedSubset).trans few) with
    noPoints | noLines
  · have empty := Finset.card_eq_zero.mp noPoints
    have omitted : Lᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨l, single⟩ := Finset.card_eq_one.mp omitted
    have noLine : l ∉ L := Finset.mem_compl.mp (by simp [single])
    obtain ⟨p, adj, kept⟩ := lineLive l
    rcases covers' p l adj kept with member | member
    · simp [empty] at member
    · exact noLine member
  · have empty := Finset.card_eq_zero.mp noLines
    have omitted : P'ᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨p, single⟩ := Finset.card_eq_one.mp omitted
    have noPoint : p ∉ P' := Finset.mem_compl.mp (by simp [single])
    obtain ⟨l, adj, kept⟩ := pointLive p
    rcases covers' p l adj kept with member | member
    · exact noPoint member
    · simp [empty] at member

/-- The geometric bound supplies the center count in the two-output gate budget.
The estimate assumes the separate projection count for the circuit. -/
theorem twoOutputOperandBudget (removed : Finset (Vertex × Vertex)) (few : removed.card ≤ 5)
    (pointLive : ∀ p, ∃ l, Incidence p l ∧ (p, l) ∉ removed)
    (lineLive : ∀ l, ∃ p, Incidence p l ∧ (p, l) ∉ removed)
    (P L : Finset Vertex)
    (cover : ∀ p l, Incidence p l → (p, l) ∉ removed → p ∈ P ∨ l ∈ L)
    (rawPositions exitUnions : ℕ)
    (estimate : 52 - removed.card + (P.card + L.card) + rawPositions + exitUnions ≤ 64) :
    rawPositions + exitUnions + 1 ≤ removed.card := by
  have centers := minCoverAfterFive removed few pointLive lineLive P L cover
  omega

theorem sixOmissions_example : ∃ P L : Finset Vertex,
    P.card + L.card = 12 ∧ (missed P L).card = 6 ∧
      (∀ p, ∃ l, Incidence p l ∧ (p, l) ∉ missed P L) ∧
      (∀ l, ∃ p, Incidence p l ∧ (p, l) ∉ missed P L) := by
  refine ⟨{0}, {0, 12}ᶜ, ?_⟩
  decide +kernel

end PnpResearch.PlaneOrder3

#print axioms PnpResearch.PlaneOrder3.minCoverAfterFive
#print axioms PnpResearch.PlaneOrder3.fiveOmissions_centers
#print axioms PnpResearch.PlaneOrder3.twoOutputOperandBudget
#print axioms PnpResearch.PlaneOrder3.sixOmissions_example
