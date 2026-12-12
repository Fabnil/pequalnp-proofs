import Mathlib

namespace ParityRepresentativeReplacement

abbrev Requirements (P : Type*) := Finset (P × Bool)

def opposite {P : Type*} (a : P × Bool) : P × Bool := (a.1, !a.2)

@[simp] theorem opposite_opposite {P : Type*} (a : P × Bool) : opposite (opposite a) = a := by
  rcases a with ⟨p, b⟩
  cases b <;> rfl

def Consistent {P : Type*} (A : Requirements P) : Prop :=
  ∃ s : P → Bool, ∀ a ∈ A, s a.1 = a.2

theorem consistent_iff {P : Type*} [DecidableEq P] (A : Requirements P) :
    Consistent A ↔ ∀ a ∈ A, opposite a ∉ A := by
  constructor
  · rintro ⟨s, hs⟩ ⟨p, b⟩ hb hab
    have h₁ : s p = b := hs _ hb
    have h₂ : s p = !b := hs _ hab
    cases b <;> simp_all
  · intro h
    refine ⟨fun p => if (p, true) ∈ A then true else false, ?_⟩
    rintro ⟨p, b⟩ hp
    cases b
    · have hn : (p, true) ∉ A := h _ hp
      simp [hn]
    · simp [hp]

section Blocking

variable {P G : Type*} [DecidableEq P] [DecidableEq G]

def forbidden (gauge : P → G) (allowed : Finset G) (B : Requirements P) : Requirements P :=
  (B.filter (fun a => gauge a.1 ∈ allowed)).image opposite

theorem disjoint_of_consistent {A B : Requirements P} {gauge : P → G} {allowed : Finset G}
    (h : Consistent (A ∪ B)) : Disjoint A (forbidden gauge allowed B) := by
  rw [Finset.disjoint_left]
  intro a ha bad
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp bad
  have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
  exact (consistent_iff _).mp h b (Finset.mem_union_right _ hbB) (Finset.mem_union_left _ ha)

theorem consistent_union_of_disjoint {A B : Requirements P} {gauge : P → G} {allowed : Finset G}
    (cleanA : Consistent A) (cleanB : Consistent B)
    (localA : ∀ a ∈ A, gauge a.1 ∈ allowed)
    (h : Disjoint A (forbidden gauge allowed B)) : Consistent (A ∪ B) := by
  have noCross (a : P × Bool) (ha : a ∈ A) : opposite a ∉ B := by
    intro hb
    apply Finset.disjoint_left.mp h ha
    apply Finset.mem_image.mpr
    exact ⟨opposite a, Finset.mem_filter.mpr ⟨hb, localA a ha⟩, opposite_opposite a⟩
  apply (consistent_iff _).mpr
  intro a ha hOpp
  rcases Finset.mem_union.mp ha with ha | ha <;>
    rcases Finset.mem_union.mp hOpp with hOpp | hOpp
  · exact (consistent_iff _).mp cleanA a ha hOpp
  · exact noCross a ha hOpp
  · exact noCross (opposite a) hOpp (by simpa using ha)
  · exact (consistent_iff _).mp cleanB a ha hOpp

end Blocking

section Selection

variable {I P G : Type*} [DecidableEq P] [DecidableEq G]

/-- Counting incidence at each permitted gauge bounds the size of the forbidden set,
even when the requirements of different arcs overlap. -/
theorem forbidden_card_bound (indices : Finset I) (w : I → Requirements P)
    (gauge : P → G) (allowed : Finset G) (cap : Nat)
    (perGauge : ∀ g ∈ allowed, (∑ j ∈ indices, ((w j).filter (fun a => gauge a.1 = g)).card) ≤ cap) :
    (forbidden gauge allowed (indices.biUnion w)).card ≤ allowed.card * cap := by
  have group (A : Requirements P) : A.filter (fun a => gauge a.1 ∈ allowed) =
      allowed.biUnion (fun g => A.filter (fun a => gauge a.1 = g)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨ha, hg⟩
      exact ⟨gauge a.1, hg, ha, rfl⟩
    · rintro ⟨g, hg, ha, he⟩
      exact ⟨ha, he.symm ▸ hg⟩
  calc
    _ ≤ ((indices.biUnion w).filter (fun a => gauge a.1 ∈ allowed)).card :=
      Finset.card_image_le
    _ ≤ ∑ j ∈ indices, ((w j).filter (fun a => gauge a.1 ∈ allowed)).card := by
      rw [Finset.filter_biUnion]
      exact Finset.card_biUnion_le
    _ ≤ ∑ j ∈ indices, ∑ g ∈ allowed, ((w j).filter (fun a => gauge a.1 = g)).card :=
      Finset.sum_le_sum fun j _ => by rw [group]; exact Finset.card_biUnion_le
    _ = ∑ g ∈ allowed, ∑ j ∈ indices, ((w j).filter (fun a => gauge a.1 = g)).card :=
      Finset.sum_comm
    _ ≤ ∑ _g ∈ allowed, cap := Finset.sum_le_sum perGauge
    _ = _ := by simp

variable [DecidableEq I]

/-- Each replacement needs to avoid only opposites of the other active choices on its own gauges. -/
theorem choose_representatives
    (active : Finset I) (family reps : I → Requirements P → Prop)
    (gauge : P → G) (allowed : I → Finset G) (cap : Nat)
    (rep_mem : ∀ i r, reps i r → family i r)
    (locality : ∀ i r, reps i r → Consistent r ∧ ∀ a ∈ r, gauge a.1 ∈ allowed i)
    (bounded : ∀ w : I → Requirements P, (∀ i ∈ active, family i (w i)) →
      ∀ i ∈ active,
        (forbidden gauge (allowed i) ((active.erase i).biUnion w)).card ≤ cap)
    (avoid : ∀ i ∈ active, ∀ B : Requirements P, B.card ≤ cap →
      (∃ s, family i s ∧ Disjoint s B) → ∃ r, reps i r ∧ Disjoint r B)
    (original : ∃ w : I → Requirements P,
      (∀ i ∈ active, family i (w i)) ∧ Consistent (active.biUnion w)) :
    ∃ w : I → Requirements P, (∀ i ∈ active, reps i (w i)) ∧ Consistent (active.biUnion w) := by
  obtain ⟨start, hStart, cStart⟩ := original
  have inductionClaim (S : Finset I) (sub : S ⊆ active) :
      ∃ w : I → Requirements P, (∀ i ∈ active, family i (w i)) ∧
        (∀ i ∈ S, reps i (w i)) ∧ Consistent (active.biUnion w) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨start, hStart, by simp, cStart⟩
    | @insert i S fresh ih =>
      have hi : i ∈ active := sub (Finset.mem_insert_self i S)
      obtain ⟨w, hw, marked, clean⟩ := ih fun j hj => sub (Finset.mem_insert_of_mem hj)
      let others := (active.erase i).biUnion w
      have oldUnion : w i ∪ others = active.biUnion w := by
        calc
          _ = (insert i (active.erase i)).biUnion w := Finset.biUnion_insert.symm
          _ = _ := by rw [Finset.insert_erase hi]
      have cleanOldUnion : Consistent (w i ∪ others) := by rw [oldUnion]; exact clean
      obtain ⟨r, hr, disj⟩ := avoid i hi (forbidden gauge (allowed i) others) (bounded w hw i hi)
        ⟨w i, hw i hi, disjoint_of_consistent cleanOldUnion⟩
      obtain ⟨sr, hsr⟩ := cleanOldUnion
      have cleanOthers : Consistent others := ⟨sr, fun a ha => hsr a (Finset.mem_union_right _ ha)⟩
      let new := Function.update w i r
      have hnew : new i = r := by simp [new]
      have hold {j : I} (hne : j ≠ i) : new j = w j := by simp [new, hne]
      have newOthers : (active.erase i).biUnion new = others := by
        apply Finset.biUnion_congr rfl
        intro j hj
        exact hold (Finset.mem_erase.mp hj).1
      have newUnion : active.biUnion new = r ∪ others := by
        calc
          _ = (insert i (active.erase i)).biUnion new := by rw [Finset.insert_erase hi]
          _ = new i ∪ (active.erase i).biUnion new := Finset.biUnion_insert
          _ = _ := by rw [hnew, newOthers]
      refine ⟨new, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j
          exact hnew ▸ rep_mem i r hr
        · exact hold hji ▸ hw j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact hnew ▸ hr
        · have hji : j ≠ i := by rintro rfl; exact fresh hjS
          exact hold hji ▸ marked j hjS
      · rw [newUnion]
        exact consistent_union_of_disjoint (locality i r hr).1 cleanOthers (locality i r hr).2 disj
  obtain ⟨w, _, hw, clean⟩ := inductionClaim active (by simp)
  exact ⟨w, hw, clean⟩

end Selection
end ParityRepresentativeReplacement

#print axioms ParityRepresentativeReplacement.choose_representatives
#print axioms ParityRepresentativeReplacement.forbidden_card_bound
