import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17798_aux.WeightedForest

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Expand the frontier backwards. A terminal wire can contribute its full support, with
one element paid for by its frontier position and the rest by its weight. At a retaining
step the weight pays for any extra predecessor positions. A frontier is a set of wire
indices, so repeated uses of a wire incur its weight at most once. -/
theorem weighted_cover_card_le (support : ℕ → Finset α) (weight : ℕ → ℕ)
    (good : ℕ → Prop) (n : ℕ) (F : Finset ℕ)
    (expand : ∀ i < n, good i →
      (support i).card ≤ 1 + weight i ∨
      ∃ P : Finset ℕ, (∀ j ∈ P, j < i ∧ good j) ∧ support i ⊆ P.biUnion support ∧
        P.card ≤ 1 + weight i)
    (bounded : ∀ i ∈ F, i < n ∧ good i) :
    (F.biUnion support).card ≤ F.card + ∑ i ∈ Finset.range n, weight i := by
  induction n generalizing F with
  | zero =>
    have empty : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun i hi => Nat.not_lt_zero i (bounded i hi).1)
    simp [empty]
  | succ n ih =>
    have before := fun i (hi : i < n) => expand i (Nat.lt_succ_of_lt hi)
    rw [Finset.sum_range_succ]
    by_cases last : n ∈ F
    · have lower : ∀ i ∈ F.erase n, i < n ∧ good i := by
        intro i hi
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        obtain ⟨hb,hg⟩ := bounded i hm
        exact ⟨by omega,hg⟩
      have count := Finset.card_erase_add_one last
      rcases expand n (Nat.lt_succ_self _) (bounded n last).2 with small | ⟨P, prev, subs, costP⟩
      · have eq : F.biUnion support = support n ∪ (F.erase n).biUnion support := by
          calc
            _ = (insert n (F.erase n)).biUnion support := by rw [Finset.insert_erase last]
            _ = _ := Finset.biUnion_insert
        have combine := Finset.card_union_le (support n) ((F.erase n).biUnion support)
        have tail := ih (F.erase n) before lower
        rw [eq]
        omega
      · have allEarlier : ∀ i ∈ F.erase n ∪ P, i < n ∧ good i := by
          intro i hi
          rcases Finset.mem_union.mp hi with hi | hi
          · exact lower i hi
          · exact prev i hi
        have sub : F.biUnion support ⊆ (F.erase n ∪ P).biUnion support := by
          intro x hx
          obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
          by_cases eq : i = n
          · subst i
            obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp (subs hx)
            exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_union_right _ hj,hx⟩
          · exact Finset.mem_biUnion.mpr
              ⟨i,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hi⟩),hx⟩
        have hc := Finset.card_le_card sub
        have front := Finset.card_union_le (F.erase n) P
        have tail := ih (F.erase n ∪ P) before allEarlier
        omega
    · have lower : ∀ i ∈ F, i < n ∧ good i := by
        intro i hi
        obtain ⟨hb,hg⟩ := bounded i hi
        have hne : i ≠ n := by rintro rfl; exact last hi
        exact ⟨by omega,hg⟩
      have tail := ih F before lower
      omega

def chargedFor (support : ℕ → Finset α) (wires : Finset ℕ) (N : Finset α) : Finset ℕ :=
  wires.filter (fun i => 1 < (support i).card ∧ support i ⊆ N)

/-- A large marked wire can be used as a terminal at an extra cost of its support
cardinality minus one. A projection has one predecessor and a union at most two. -/
theorem weighted_neighborhood_cover (support : ℕ → Finset α) (unions exceptions : Finset ℕ)
    (n : ℕ) (N : Finset α) (F : Finset ℕ)
    (step : ∀ i < n, 1 < (support i).card →
      i ∈ exceptions ∨ (∃ a < i, support i = support a) ∨
      (i ∈ unions ∧ ∃ a < i, ∃ b < i, support i = support a ∪ support b))
    (outputs : ∀ i ∈ F, i < n ∧ support i ⊆ N) :
    (F.biUnion support).card ≤ F.card + (chargedFor support unions N).card +
      ∑ i ∈ chargedFor support exceptions N, ((support i).card - 1) := by
  let U := chargedFor support unions N
  let E := chargedFor support exceptions N
  let weight : ℕ → ℕ := fun i =>
    (if i ∈ U then 1 else 0) + (if i ∈ E then (support i).card - 1 else 0)
  have expand : ∀ i < n, support i ⊆ N →
      (support i).card ≤ 1 + weight i ∨
      ∃ P : Finset ℕ, (∀ j ∈ P, j < i ∧ support j ⊆ N) ∧ support i ⊆ P.biUnion support ∧
        P.card ≤ 1 + weight i := by
    intro i hi inside
    by_cases large : 1 < (support i).card
    · rcases step i hi large with mem | ⟨a, ha, eq⟩ | ⟨mem, a, ha, b, hb, eq⟩
      · left
        have member : i ∈ E := Finset.mem_filter.mpr ⟨mem, large, inside⟩
        simp only [weight, ite_eq_left member]
        omega
      · exact Or.inr ⟨{a}, by simpa using And.intro ha (eq ▸ inside), by simp [eq], by simp⟩
      · refine Or.inr ⟨{a, b}, ?_, by simp [eq], ?_⟩
        · have covered : support a ∪ support b ⊆ N := eq ▸ inside
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact ⟨ha, Finset.subset_union_left.trans covered⟩
          · exact ⟨hb, Finset.subset_union_right.trans covered⟩
        · have member : i ∈ U := Finset.mem_filter.mpr ⟨mem, large, inside⟩
          have count : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
          simp only [weight, ite_eq_left member]
          omega
    · exact Or.inl (by omega)
  have h := weighted_cover_card_le support weight (fun i => support i ⊆ N) n F expand outputs
  have unionBound : ((Finset.range n).filter (fun i => i ∈ U)).card ≤ U.card :=
    Finset.card_le_card (fun _ hi => (Finset.mem_filter.mp hi).2)
  have exceptionBound : (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), ((support i).card - 1)) ≤
      ∑ i ∈ E, ((support i).card - 1) :=
    Finset.sum_le_sum_of_subset (fun _ hi => (Finset.mem_filter.mp hi).2)
  simp only [weight, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Nat.nsmul_eq_mul, Nat.mul_one] at h
  change _ ≤ F.card + U.card + ∑ i ∈ E, ((support i).card - 1)
  omega

/-- A wire with at least two supported neighbors belongs to at most one of the
charged sets when distinct neighborhoods meet in at most one neighbor. -/
private theorem chargedFor_pairwise_disjoint {κ : Type*} (support : ℕ → Finset α)
    (wires : Finset ℕ) (centers : Finset κ) (N : κ → Finset α)
    (overlap : ∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → (N c ∩ N d).card ≤ 1) :
    (centers : Set κ).PairwiseDisjoint (fun c => chargedFor support wires (N c)) := by
  intro c hc d hd apart
  apply Finset.disjoint_left.mpr
  intro i ic id
  obtain ⟨_, big, covC⟩ := Finset.mem_filter.mp ic
  obtain ⟨_, _, covD⟩ := Finset.mem_filter.mp id
  have small := overlap c (Finset.mem_coe.mp hc) d (Finset.mem_coe.mp hd) apart
  have sub : support i ⊆ N c ∩ N d := fun _ hx => Finset.mem_inter.mpr ⟨covC hx, covD hx⟩
  have compare := Finset.card_le_card sub
  omega

/-- Each cost is spent at most once, and only on a wire contained in some neighborhood. -/
theorem chargedFor_sum_le_relevant {κ : Type*} (support : ℕ → Finset α) (wires : Finset ℕ)
    (centers : Finset κ) (N : κ → Finset α) (cost : ℕ → ℕ)
    (overlap : ∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → (N c ∩ N d).card ≤ 1) :
    (∑ c ∈ centers, ∑ i ∈ chargedFor support wires (N c), cost i) ≤
      ∑ i ∈ wires.filter (fun i => ∃ c ∈ centers, support i ⊆ N c), cost i := by
  rw [← Finset.sum_biUnion (chargedFor_pairwise_disjoint support wires centers N overlap)]
  apply Finset.sum_le_sum_of_subset
  intro i hi
  obtain ⟨c, hc, charged⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨wire, _, contained⟩ := Finset.mem_filter.mp charged
  exact Finset.mem_filter.mpr ⟨wire, c, hc, contained⟩

theorem chargedFor_sum_le {κ : Type*} (support : ℕ → Finset α) (wires : Finset ℕ)
    (centers : Finset κ) (N : κ → Finset α) (cost : ℕ → ℕ)
    (overlap : ∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → (N c ∩ N d).card ≤ 1) :
    (∑ c ∈ centers, ∑ i ∈ chargedFor support wires (N c), cost i) ≤ ∑ i ∈ wires, cost i :=
  (chargedFor_sum_le_relevant support wires centers N cost overlap).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset ..))

/-- The expansion rule can mark arbitrary wires, but the exceptional cost only includes
supports contained in a neighborhood of a center being counted. -/
theorem weighted_neighborhoods_total_relevant {κ : Type*} (support : ℕ → Finset α)
    (unions exceptions : Finset ℕ) (n : ℕ) (centers : Finset κ)
    (N : κ → Finset α) (F : κ → Finset ℕ) (coverage : κ → Finset α)
    (step : ∀ i < n, 1 < (support i).card →
      i ∈ exceptions ∨ (∃ a < i, support i = support a) ∨
      (i ∈ unions ∧ ∃ a < i, ∃ b < i, support i = support a ∪ support b))
    (outputs : ∀ c ∈ centers, ∀ i ∈ F c, i < n ∧ support i ⊆ N c)
    (covered : ∀ c ∈ centers, coverage c ⊆ (F c).biUnion support)
    (overlap : ∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → (N c ∩ N d).card ≤ 1) :
    (∑ c ∈ centers, (coverage c).card) ≤
      (∑ c ∈ centers, (F c).card) + unions.card +
        ∑ i ∈ exceptions.filter (fun i => ∃ c ∈ centers, support i ⊆ N c),
          ((support i).card - 1) := by
  have unionBound : (∑ c ∈ centers, (chargedFor support unions (N c)).card) ≤ unions.card := by
    simpa using chargedFor_sum_le support unions centers N (fun _ => 1) overlap
  have exceptionBound :=
    chargedFor_sum_le_relevant support exceptions centers N (fun i => (support i).card - 1) overlap
  have localBound : (∑ c ∈ centers, (coverage c).card) ≤
      ∑ c ∈ centers, ((F c).card + (chargedFor support unions (N c)).card +
        ∑ i ∈ chargedFor support exceptions (N c), ((support i).card - 1)) :=
    Finset.sum_le_sum fun c hc => (Finset.card_le_card (covered c hc)).trans
      (weighted_neighborhood_cover support unions exceptions n (N c) (F c) step (outputs c hc))
  simp only [Finset.sum_add_distrib] at localBound
  omega

theorem weighted_neighborhoods_total {κ : Type*} (support : ℕ → Finset α)
    (unions exceptions : Finset ℕ) (n : ℕ) (centers : Finset κ)
    (N : κ → Finset α) (F : κ → Finset ℕ) (coverage : κ → Finset α)
    (step : ∀ i < n, 1 < (support i).card →
      i ∈ exceptions ∨ (∃ a < i, support i = support a) ∨
      (i ∈ unions ∧ ∃ a < i, ∃ b < i, support i = support a ∪ support b))
    (outputs : ∀ c ∈ centers, ∀ i ∈ F c, i < n ∧ support i ⊆ N c)
    (covered : ∀ c ∈ centers, coverage c ⊆ (F c).biUnion support)
    (overlap : ∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → (N c ∩ N d).card ≤ 1) :
    (∑ c ∈ centers, (coverage c).card) ≤
      (∑ c ∈ centers, (F c).card) + unions.card + ∑ i ∈ exceptions, ((support i).card - 1) :=
  (weighted_neighborhoods_total_relevant support unions exceptions n centers N F coverage
    step outputs covered overlap).trans <|
    Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.filter_subset ..)) _

end PEqualNP.Outside.L_meta_17798_aux.WeightedForest
