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
    (degree : ∀ p, (Finset.univ.filter (I p)).card = 4)
    (thin : ∀ p q, p ≠ q → (Finset.univ.filter (fun l => I p l ∧ I q l)).card ≤ 1)
    (P U : Finset Vertex) :
    (∑ l ∈ U, (∑ p ∈ P, entry I p l)^2) ≤ P.card * (P.card + 3) := by
  have swap (p : Vertex) : (∑ l ∈ U, ∑ q ∈ P, entry I p l * entry I q l) =
      ∑ q ∈ P, ∑ l ∈ U, entry I p l * entry I q l := Finset.sum_comm
  have pairBound (p q : Vertex) :
      (∑ l ∈ U, entry I p l * entry I q l) ≤ if p = q then 4 else 1 := by
    have term (l : Vertex) : entry I p l * entry I q l = if I p l ∧ I q l then 1 else 0 := by
      by_cases hp : I p l <;> by_cases hq : I q l <;> simp [entry, hp, hq]
    simp_rw [term]
    rw [Finset.sum_boole]
    have included : (U.filter fun l => I p l ∧ I q l) ⊆
        (Finset.univ.filter fun l => I p l ∧ I q l) := by
      intro l h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
    apply (Finset.card_le_card included).trans
    by_cases equal : p = q
    · subst q
      simp [degree]
    · simpa only [equal, ite_false] using thin p q equal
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
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, if p = q then 4 else 1 :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => pairBound p q
    _ = _ := by
      have inner (p : Vertex) (hp : p ∈ P) : (∑ q ∈ P, if p = q then 4 else 1) = P.card + 3 := by
        simp_rw [show ∀ q : Vertex, (if p = q then 4 else 1 : ℕ) = 1 + if q = p then 3 else 0 by
          intro q
          by_cases h : p = q <;> simp [h, eq_comm]]
        simp [Finset.sum_add_distrib, hp]
      rw [Finset.sum_congr rfl inner]
      simp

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
  have cauchy : (edgeCount I P U)^2 ≤ U.card * ∑ l ∈ U, (∑ p ∈ P, entry I p l)^2 := by
    simpa [edgeCount] using (Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℕ))
      (fun l => ∑ p ∈ P, entry I p l))
  have upper := cauchy.trans (Nat.mul_le_mul_left U.card (secondMoment I rowDegree thin P U))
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

end PnpResearch.PlaneOrder3
