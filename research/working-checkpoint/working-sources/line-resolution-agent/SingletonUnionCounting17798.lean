import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17798_aux.Forest

variable {α : Type*} [DecidableEq α]

private theorem charge_succ (charge : Finset ℕ) (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun i => i ∈ charge)).card =
      ((Finset.range n).filter (fun i => i ∈ charge)).card + (if n ∈ charge then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases mem : n ∈ charge <;> simp [mem]

/-- Expand the frontier backwards. A wire carrying more than one element is covered by
one earlier wire, or by two earlier wires when it can be charged. The set of frontier indices
identifies repeated uses of the same wire, so each charge is spent at most once. -/
theorem cover_card_le (support : ℕ → Finset α) (charge : Finset ℕ) (good : ℕ → Prop)
    (n : ℕ) (F : Finset ℕ)
    (expand : ∀ i < n, good i → 1 < (support i).card →
      ∃ P : Finset ℕ, (∀ j ∈ P, j < i ∧ good j) ∧ support i ⊆ P.biUnion support ∧
        P.card ≤ 1 + (if i ∈ charge then 1 else 0))
    (bounded : ∀ i ∈ F, i < n ∧ good i) :
    (F.biUnion support).card ≤ F.card + ((Finset.range n).filter (fun i => i ∈ charge)).card := by
  induction n generalizing F with
  | zero =>
    have empty : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun i hi => Nat.not_lt_zero i (bounded i hi).1)
    simp [empty]
  | succ n ih =>
    have before := fun i (hi : i < n) => expand i (Nat.lt_succ_of_lt hi)
    have cost := charge_succ charge n
    by_cases last : n ∈ F
    · have lower : ∀ i ∈ F.erase n, i < n ∧ good i := by
        intro i hi
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        obtain ⟨hb,hg⟩ := bounded i hm
        exact ⟨by omega,hg⟩
      have count := Finset.card_erase_add_one last
      by_cases small : (support n).card ≤ 1
      · have eq : F.biUnion support = support n ∪ (F.erase n).biUnion support := by
          calc
            _ = (insert n (F.erase n)).biUnion support := by rw [Finset.insert_erase last]
            _ = _ := Finset.biUnion_insert
        have combine := Finset.card_union_le (support n) ((F.erase n).biUnion support)
        have tail := ih (F.erase n) before lower
        rw [eq]
        omega
      · obtain ⟨P, prev, subs, costP⟩ :=
          expand n (Nat.lt_succ_self _) (bounded n last).2 (by omega)
        have allEarlier : ∀ i ∈ F.erase n ∪ P, i < n ∧ good i := by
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

def chargedFor (support : ℕ → Finset α) (unions : Finset ℕ) (N : Finset α) : Finset ℕ :=
  unions.filter (fun i => 1 < (support i).card ∧ support i ⊆ N)

/-- Specialization for a singleton-support circuit with one-wire and union steps. Empty
wires and singleton wires need not be unfolded. -/
theorem neighborhood_cover (support : ℕ → Finset α) (unions : Finset ℕ)
    (n : ℕ) (N : Finset α) (F : Finset ℕ)
    (step : ∀ i < n, 1 < (support i).card →
      (∃ a < i, support i = support a) ∨
      (i ∈ unions ∧ ∃ a < i, ∃ b < i, support i = support a ∪ support b))
    (outputs : ∀ i ∈ F, i < n ∧ support i ⊆ N) :
    (F.biUnion support).card ≤ F.card + (chargedFor support unions N).card := by
  let charge := chargedFor support unions N
  have expand : ∀ i < n, support i ⊆ N → 1 < (support i).card →
      ∃ P : Finset ℕ, (∀ j ∈ P, j < i ∧ support j ⊆ N) ∧ support i ⊆ P.biUnion support ∧
        P.card ≤ 1 + (if i ∈ charge then 1 else 0) := by
    intro i hi inside large
    rcases step i hi large with ⟨a, ha, eq⟩ | ⟨mem, a, ha, b, hb, eq⟩
    · refine ⟨{a}, ?_, ?_, ?_⟩
      · intro j hj
        have : j = a := Finset.mem_singleton.mp hj
        subst j
        exact ⟨ha, eq ▸ inside⟩
      · simp [eq]
      · simp
    · refine ⟨{a,b}, ?_, ?_, ?_⟩
      · have covered : support a ∪ support b ⊆ N := eq ▸ inside
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact ⟨ha, Finset.subset_union_left.trans covered⟩
        · exact ⟨hb, Finset.subset_union_right.trans covered⟩
      · simp [eq]
      · have h : i ∈ charge := Finset.mem_filter.mpr ⟨mem,large,inside⟩
        rw [ite_eq_left h]
        exact Finset.card_le_two
  have h := cover_card_le support charge (fun i => support i ⊆ N) n F expand outputs
  have cost : ((Finset.range n).filter (fun i => i ∈ charge)).card ≤ charge.card :=
    Finset.card_le_card (fun _ hi => (Finset.mem_filter.mp hi).2)
  exact h.trans (Nat.add_le_add_left cost _)

open scoped BigOperators

/-- A union gate with at least two supported neighbors can be charged to only one center. -/
theorem charges_sum_le {κ : Type*} (support : ℕ → Finset α) (unions : Finset ℕ)
    (centers : Finset κ) (N : κ → Finset α)
    (overlap : ∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → (N c ∩ N d).card ≤ 1) :
    ∑ c ∈ centers, (chargedFor support unions (N c)).card ≤ unions.card := by
  let charge := fun c => chargedFor support unions (N c)
  have separate : (centers : Set κ).PairwiseDisjoint charge := by
    intro c hc d hd apart
    apply Finset.disjoint_left.mpr
    intro i ic id
    obtain ⟨_,big,covC⟩ := Finset.mem_filter.mp ic
    obtain ⟨_,_,covD⟩ := Finset.mem_filter.mp id
    have small := overlap c (Finset.mem_coe.mp hc) d (Finset.mem_coe.mp hd) apart
    have sub : support i ⊆ N c ∩ N d := fun _ hx => Finset.mem_inter.mpr ⟨covC hx,covD hx⟩
    have compare := Finset.card_le_card sub
    omega
  change ∑ c ∈ centers, (charge c).card ≤ unions.card
  rw [← Finset.card_biUnion separate]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hi
  exact (Finset.mem_filter.mp hc).1

theorem neighborhoods_total {κ : Type*} (support : ℕ → Finset α) (unions : Finset ℕ)
    (n : ℕ) (centers : Finset κ) (N : κ → Finset α) (F : κ → Finset ℕ)
    (step : ∀ i < n, 1 < (support i).card →
      (∃ a < i, support i = support a) ∨
      (i ∈ unions ∧ ∃ a < i, ∃ b < i, support i = support a ∪ support b))
    (outputs : ∀ c ∈ centers, ∀ i ∈ F c, i < n ∧ support i ⊆ N c)
    (overlap : ∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → (N c ∩ N d).card ≤ 1) :
    (∑ c ∈ centers, ((F c).biUnion support).card) ≤
      (∑ c ∈ centers, (F c).card) + unions.card := by
  calc
    _ ≤ ∑ c ∈ centers, ((F c).card + (chargedFor support unions (N c)).card) :=
      Finset.sum_le_sum (fun c hc => neighborhood_cover support unions n (N c) (F c) step (outputs c hc))
    _ = (∑ c ∈ centers, (F c).card) + ∑ c ∈ centers, (chargedFor support unions (N c)).card := by
      rw [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left (charges_sum_le support unions centers N overlap) _

end PEqualNP.Outside.L_meta_17798_aux.Forest
