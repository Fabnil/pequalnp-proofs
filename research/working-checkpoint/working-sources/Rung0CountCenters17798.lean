import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17798.Forest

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

end PEqualNP.Outside.L_meta_17798.Forest

namespace PEqualNP.Outside.L_meta_17798.Count

open scoped BigOperators

variable {n : ℕ}

theorem singleton_of_small {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∈ S) (hcard : S.card ≤ 1) : S = {a} := by
  ext b
  constructor
  · intro hb
    exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard b hb a ha)
  · intro hb
    rcases Finset.mem_singleton.mp hb with rfl
    exact ha

theorem disjoint_card_sum {κ α : Type*} [DecidableEq α] (indices : Finset κ)
    (groups : κ → Finset α) (pool : Finset α)
    (subset : ∀ i ∈ indices, groups i ⊆ pool) (disjoint : (↑indices : Set κ).PairwiseDisjoint groups) :
    (∑ i ∈ indices, (groups i).card) ≤ pool.card := by
  rw [← Finset.card_biUnion disjoint]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.mp hj
  exact subset i hi hj

theorem image_of_centered_sum {κ α : Type*} [DecidableEq κ] [DecidableEq α] [Fintype α]
    (leaves : Finset κ) (side : κ → Finset α) (operand : κ → ℕ) :
    (∑ a : α, ((leaves.filter (fun j => side j = {a})).image operand).card) ≤ leaves.card := by
  apply le_trans (Finset.sum_le_sum (fun a _ => Finset.card_image_le))
  apply disjoint_card_sum _ _ leaves
  · intro a _ j hj
    exact (Finset.mem_filter.mp hj).1
  · intro a _ b _ hne
    apply Finset.disjoint_left.mpr
    intro j ja jb
    have eq := (Finset.mem_filter.mp ja).2.symm.trans (Finset.mem_filter.mp jb).2
    exact hne (by simpa using eq)

def lineNeighbors (I : Fin n → Fin n → Prop) [DecidableRel I] (p : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (I p)

def pointNeighbors (I : Fin n → Fin n → Prop) [DecidableRel I] (l : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun p => I p l)

theorem lineNeighbors_overlap {I : Fin n → Fin n → Prop} [DecidableRel I]
    (unique : ∀ p p' : Fin n, p ≠ p' → ∃! l : Fin n, I p l ∧ I p' l)
    {p p' : Fin n} (hne : p ≠ p') : (lineNeighbors I p ∩ lineNeighbors I p').card ≤ 1 := by
  obtain ⟨l₀, _, hu⟩ := unique p p' hne
  apply Finset.card_le_one.mpr
  intro l hl l' hl'
  simp only [Finset.mem_inter, lineNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
  exact (hu l hl).trans (hu l' hl').symm

theorem pointNeighbors_overlap {I : Fin n → Fin n → Prop} [DecidableRel I]
    (unique : ∀ p p' : Fin n, p ≠ p' → ∃! l : Fin n, I p l ∧ I p' l)
    {l l' : Fin n} (hne : l ≠ l') : (pointNeighbors I l ∩ pointNeighbors I l').card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp p' hp'
  simp only [Finset.mem_inter, pointNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
  by_contra hh
  obtain ⟨l₀, _, hu⟩ := unique p p' hh
  exact hne ((hu l ⟨hp.1, hp'.1⟩).trans (hu l' ⟨hp.2, hp'.2⟩).symm)

theorem incidence_card_le {I : Fin n → Fin n → Prop} [DecidableRel I]
    (L R : Fin n → Finset (Fin n))
    (cover : ∀ p l, I p l → l ∈ L p ∨ p ∈ R l) :
    Fintype.card (Σ l : Fin n, {p : Fin n // I p l}) ≤
      (∑ p : Fin n, (L p).card) + ∑ l : Fin n, (R l).card := by
  classical
  let E : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => I e.1 e.2)
  let PL := (Finset.univ : Finset (Fin n)).biUnion (fun p => (L p).image (Prod.mk p))
  let PR := (Finset.univ : Finset (Fin n)).biUnion (fun l => (R l).image (fun p => (p,l)))
  let equiv : (Σ l : Fin n, {p : Fin n // I p l}) ≃ {e : Fin n × Fin n // I e.1 e.2} :=
    { toFun := fun e => ⟨(e.2.val,e.1), e.2.property⟩
      invFun := fun e => ⟨e.val.2, ⟨e.val.1, e.property⟩⟩
      left_inv := by rintro ⟨l,p,hp⟩; rfl
      right_inv := by rintro ⟨⟨p,l⟩,he⟩; rfl }
  have eq : Fintype.card (Σ l : Fin n, {p : Fin n // I p l}) = E.card := by
    rw [Fintype.card_congr equiv]
    exact Fintype.card_subtype _
  have sub : E ⊆ PL ∪ PR := by
    intro e he
    rcases e with ⟨p,l⟩
    have hi := (Finset.mem_filter.mp he).2
    apply Finset.mem_union.mpr
    rcases cover p l hi with hl | hr
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_image.mpr ⟨l,hl,rfl⟩⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_image.mpr ⟨p,hr,rfl⟩⟩)
  rw [eq]
  calc
    E.card ≤ (PL ∪ PR).card := Finset.card_le_card sub
    _ ≤ PL.card + PR.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))

theorem centered_rectangles_count {κ : Type*} [DecidableEq κ] {I : Fin n → Fin n → Prop} [DecidableRel I]
    (unique : ∀ p p' : Fin n, p ≠ p' → ∃! l : Fin n, I p l ∧ I p' l)
    (leaves : Finset κ) (P L : κ → Finset (Fin n)) (a b : κ → ℕ)
    (centered : ∀ j ∈ leaves, (P j).card ≤ 1 ∨ (L j).card ≤ 1)
    (contained : ∀ j ∈ leaves, ∀ p ∈ P j, ∀ l ∈ L j, I p l)
    (cover : ∀ p l, I p l → ∃ j ∈ leaves, p ∈ P j ∧ l ∈ L j)
    (pSupport lSupport : ℕ → Finset (Fin n))
    (size limit : ℕ) (unions : Finset ℕ)
    (leafCount : leaves.card ≤ size) (unionCount : unions.card ≤ size)
    (shape : ∀ j ∈ leaves, a j < limit ∧ b j < limit ∧ pSupport (a j) = P j ∧ lSupport (b j) = L j)
    (pStep : ∀ i < limit, 1 < (pSupport i).card →
      (∃ a < i, pSupport i = pSupport a) ∨
      (i ∈ unions ∧ ∃ a < i, ∃ b < i, pSupport i = pSupport a ∪ pSupport b))
    (lStep : ∀ i < limit, 1 < (lSupport i).card →
      (∃ a < i, lSupport i = lSupport a) ∨
      (i ∈ unions ∧ ∃ a < i, ∃ b < i, lSupport i = lSupport a ∪ lSupport b)) :
    Fintype.card (Σ l : Fin n, {p : Fin n // I p l}) ≤ 4 * size := by
  classical
  let left (p : Fin n) := (leaves.filter (fun j => P j = {p})).image b
  let right (l : Fin n) := (leaves.filter (fun j => L j = {l})).image a
  let supplyL p := (left p).biUnion lSupport
  let supplyP l := (right l).biUnion pSupport
  have leftOK : ∀ p : Fin n, ∀ i ∈ left p, i < limit ∧ lSupport i ⊆ lineNeighbors I p := by
    intro p i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hj,single⟩ := Finset.mem_filter.mp hj
    refine ⟨(shape j hj).2.1, ?_⟩
    intro l hl
    rw [(shape j hj).2.2.2] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, contained j hj p (by simp [single]) l hl⟩
  have rightOK : ∀ l : Fin n, ∀ i ∈ right l, i < limit ∧ pSupport i ⊆ pointNeighbors I l := by
    intro l i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hj,single⟩ := Finset.mem_filter.mp hj
    refine ⟨(shape j hj).1, ?_⟩
    intro p hp
    rw [(shape j hj).2.2.1] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, contained j hj p hp l (by simp [single])⟩
  have hL := Forest.neighborhoods_total lSupport unions limit Finset.univ (lineNeighbors I) left lStep
    (fun p _ => leftOK p) (fun _ _ _ _ hne => lineNeighbors_overlap unique hne)
  have hP := Forest.neighborhoods_total pSupport unions limit Finset.univ (pointNeighbors I) right pStep
    (fun l _ => rightOK l) (fun _ _ _ _ hne => pointNeighbors_overlap unique hne)
  have hc := incidence_card_le (I := I) supplyL supplyP (by
    intro p l he
    obtain ⟨j,hj,hp,hl⟩ := cover p l he
    rcases centered j hj with hpSmall | hlSmall
    · apply Or.inl
      apply Finset.mem_biUnion.mpr
      exact ⟨b j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, singleton_of_small hp hpSmall⟩, rfl⟩,
        (shape j hj).2.2.2.symm ▸ hl⟩
    · apply Or.inr
      apply Finset.mem_biUnion.mpr
      exact ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, singleton_of_small hl hlSmall⟩, rfl⟩,
        (shape j hj).2.2.1.symm ▸ hp⟩)
  have rootL : (∑ p : Fin n, (left p).card) ≤ leaves.card := image_of_centered_sum leaves P b
  have rootR : (∑ l : Fin n, (right l).card) ≤ leaves.card := image_of_centered_sum leaves L a
  change (∑ p : Fin n, (supplyL p).card) ≤ (∑ p : Fin n, (left p).card) + unions.card at hL
  change (∑ l : Fin n, (supplyP l).card) ≤ (∑ l : Fin n, (right l).card) + unions.card at hP
  omega

end PEqualNP.Outside.L_meta_17798.Count
