import PEqualNP.Defs

namespace PnpResearch.L1982

open Relation

variable {α : Type*} [Fintype α] [DecidableEq α]

def ExtendsPins (edge : α → α → Prop) (neg : α → α) (pins : Finset α) : Prop :=
  ∃ S : Finset α, pins ⊆ S ∧
    (∀ a ∈ S, ∀ b, ReflTransGen edge a b → b ∈ S) ∧
    (∀ a, a ∈ S ∨ neg a ∈ S) ∧ (∀ a, ¬ (a ∈ S ∧ neg a ∈ S))

omit [Fintype α] [DecidableEq α] in
private theorem reverseReach {edge : α → α → Prop} {neg : α → α}
    (skew : ∀ a b, edge a b → edge (neg b) (neg a))
    {a b : α} (h : ReflTransGen edge a b) : ReflTransGen edge (neg b) (neg a) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (skew _ _ hbc) ih

/-- Generalizes the maximal closed consistent set argument of L-lib-1287
    (accepted PR #53429) from one prescribed literal to any finite set of pins. -/
theorem extendsPins_iff {edge : α → α → Prop} {neg : α → α}
    (invol : ∀ a, neg (neg a) = a)
    (skew : ∀ a b, edge a b → edge (neg b) (neg a)) (pins : Finset α) :
    ExtendsPins edge neg pins ↔
      (∀ a, ¬ (ReflTransGen edge a (neg a) ∧ ReflTransGen edge (neg a) a)) ∧
      ∀ a ∈ pins, ∀ b ∈ pins, ¬ ReflTransGen edge a (neg b) := by
  classical
  let R := ReflTransGen edge
  constructor
  · rintro ⟨S, hpins, closed, total, consistent⟩
    constructor
    · intro a ⟨h, h'⟩
      rcases total a with ha | hna
      · exact consistent a ⟨ha, closed a ha (neg a) h⟩
      · exact consistent a ⟨closed (neg a) hna a h', hna⟩
    · intro a ha b hb h
      exact consistent b ⟨hpins hb, closed a (hpins ha) (neg b) h⟩
  · rintro ⟨clean, hpin⟩
    let reachFrom (c : α) : Finset α := Finset.univ.filter (R c)
    have memReach (c q : α) : q ∈ reachFrom c ↔ R c q := by
      simp [reachFrom]
    let good (S : Finset α) : Prop := pins ⊆ S ∧
      (∀ a ∈ S, ∀ b, R a b → b ∈ S) ∧ (∀ a, ¬ (a ∈ S ∧ neg a ∈ S))
    let initial := Finset.univ.filter (fun q => ∃ c ∈ pins, R c q)
    have memInitial (q : α) : q ∈ initial ↔ ∃ c ∈ pins, R c q := by
      simp [initial]
    have initialGood : good initial := by
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        exact (memInitial a).2 ⟨a, ha, ReflTransGen.refl⟩
      · intro a ha b hab
        obtain ⟨c, hc, hca⟩ := (memInitial a).1 ha
        exact (memInitial b).2 ⟨c, hc, hca.trans hab⟩
      · intro a ⟨ha, hna⟩
        obtain ⟨c, hc, hca⟩ := (memInitial a).1 ha
        obtain ⟨d, hd, hdna⟩ := (memInitial (neg a)).1 hna
        have had : R (neg (neg a)) (neg d) := reverseReach skew hdna
        rw [invol] at had
        exact hpin c hc d hd (hca.trans had)
    let candidates := (Finset.univ : Finset (Finset α)).filter good
    have nonempty : candidates.Nonempty :=
      ⟨initial, Finset.mem_filter.2 ⟨Finset.mem_univ _, initialGood⟩⟩
    obtain ⟨S, hS, maximal⟩ := Finset.exists_max_image candidates Finset.card nonempty
    obtain ⟨pinSub, closed, consistent⟩ := (Finset.mem_filter.1 hS).2
    refine ⟨S, pinSub, closed, ?_, consistent⟩
    by_contra missing
    push Not at missing
    obtain ⟨a, ha, hna⟩ := missing
    have candidate : ∃ c, (c = a ∨ c = neg a) ∧ ¬ R c (neg c) := by
      by_cases h : R a (neg a)
      · refine ⟨neg a, Or.inr rfl, ?_⟩
        rw [invol]
        exact fun h' => clean a ⟨h, h'⟩
      · exact ⟨a, Or.inl rfl, h⟩
    obtain ⟨c, hc, safe⟩ := candidate
    have hcS : c ∉ S := by rcases hc with rfl | rfl <;> assumption
    have hncS : neg c ∉ S := by
      rcases hc with rfl | rfl
      · exact hna
      · rw [invol]
        exact ha
    have newSafe (q : α) (h : R c q) (h' : R c (neg q)) : False := by
      have hqc : R (neg (neg q)) (neg c) := reverseReach skew h'
      rw [invol] at hqc
      exact safe (h.trans hqc)
    have crossSafe (q : α) (hq : q ∈ S) (h : R c (neg q)) : False := by
      have hqc : R (neg (neg q)) (neg c) := reverseReach skew h
      rw [invol] at hqc
      exact hncS (closed q hq (neg c) hqc)
    let larger := S ∪ reachFrom c
    have largerGood : good larger := by
      refine ⟨pinSub.trans Finset.subset_union_left, ?_, ?_⟩
      · intro p hp q hpq
        rcases Finset.mem_union.1 hp with hp | hp
        · exact Finset.mem_union_left _ (closed p hp q hpq)
        · exact Finset.mem_union_right _ ((memReach c q).2 (((memReach c p).1 hp).trans hpq))
      · intro q ⟨hq, hnq⟩
        rcases Finset.mem_union.1 hq with hq | hq <;>
          rcases Finset.mem_union.1 hnq with hnq | hnq
        · exact consistent q ⟨hq, hnq⟩
        · exact crossSafe q hq ((memReach c (neg q)).1 hnq)
        · exact crossSafe (neg q) hnq (by rw [invol]; exact (memReach c q).1 hq)
        · exact newSafe q ((memReach c q).1 hq) ((memReach c (neg q)).1 hnq)
    have strict : S.card < larger.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.subset_union_left, fun h => hcS (h ?_)⟩
      exact Finset.mem_union_right _ ((memReach c c).2 ReflTransGen.refl)
    exact (Nat.not_lt_of_ge (maximal larger
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, largerGood⟩))) strict

theorem extendsAll_iff_pairs {ι : Type*} [Fintype ι]
    {edge : α → α → Prop} {neg : α → α} (invol : ∀ a, neg (neg a) = a)
    (skew : ∀ a b, edge a b → edge (neg b) (neg a)) (pin : ι → α) :
    ExtendsPins edge neg (Finset.univ.image pin) ↔
      ExtendsPins edge neg ∅ ∧ ∀ i j, ExtendsPins edge neg {pin i, pin j} := by
  simp only [extendsPins_iff invol skew]
  constructor
  · rintro ⟨clean, safe⟩
    refine ⟨⟨clean, by simp⟩, fun i j => ⟨clean, ?_⟩⟩
    have subs : {pin i, pin j} ⊆ Finset.univ.image pin := by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
      · have heq := Finset.mem_singleton.1 ha
        subst a
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
    exact fun a ha b hb => safe a (subs ha) b (subs hb)
  · rintro ⟨⟨clean, _⟩, h⟩
    refine ⟨clean, ?_⟩
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
    exact (h i j).2 _ (by simp) _ (by simp)

/-- A path whose intermediate literals belong to the set of pivots. -/
inductive Via (edge : α → α → Prop) (pivots : Finset α) : α → α → Prop
  | refl (a) : Via edge pivots a a
  | direct {a b} : edge a b → Via edge pivots a b
  | join {a b c} : c ∈ pivots → Via edge pivots a c → Via edge pivots c b → Via edge pivots a b

omit [Fintype α] in
theorem via_insert (edge : α → α → Prop) (pivots : Finset α) (v a b : α) :
    Via edge (insert v pivots) a b ↔
      Via edge pivots a b ∨ (Via edge pivots a v ∧ Via edge pivots v b) := by
  constructor
  · intro h
    induction h with
    | refl a => exact Or.inl (.refl a)
    | direct hab => exact Or.inl (.direct hab)
    | @join a b c hc _ _ left right =>
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact Or.inr ⟨left.elim id And.left, right.elim id And.right⟩
      · rcases left with lac | ⟨lav, lvc⟩ <;> rcases right with rcb | ⟨rcv, rvb⟩
        · exact Or.inl (.join hc lac rcb)
        · exact Or.inr ⟨.join hc lac rcv, rvb⟩
        · exact Or.inr ⟨lav, .join hc lvc rcb⟩
        · exact Or.inr ⟨lav, rvb⟩
  · have enlarge {a b : α} (h : Via edge pivots a b) : Via edge (insert v pivots) a b := by
      induction h with
      | refl a => exact .refl a
      | direct hab => exact .direct hab
      | join hc _ _ left right => exact .join (Finset.mem_insert_of_mem hc) left right
    rintro (hab | ⟨hav, hvb⟩)
    · exact enlarge hab
    · exact .join (Finset.mem_insert_self v pivots) (enlarge hav) (enlarge hvb)

omit [DecidableEq α] in
theorem via_univ (edge : α → α → Prop) (a b : α) :
    Via edge Finset.univ a b ↔ ReflTransGen edge a b := by
  constructor
  · intro h
    induction h with
    | refl a => exact ReflTransGen.refl
    | direct hab => exact ReflTransGen.single hab
    | join _ _ _ left right => exact left.trans right
  · intro h
    induction h with
    | refl => exact .refl a
    | tail _ hab left => exact .join (Finset.mem_univ _) left (.direct hab)

omit [Fintype α] in
theorem noVia_insert (edge : α → α → Prop) (pivots : Finset α) (m : α → α → Bool)
    (hm : ∀ a b, m a b = true ↔ ¬ Via edge pivots a b) (v a b : α) :
    (m a b && (m a v || m v b)) = true ↔ ¬ Via edge (insert v pivots) a b := by
  classical
  simp only [Bool.and_eq_true, Bool.or_eq_true, hm, via_insert, not_or, not_and_or]

omit [Fintype α] [DecidableEq α] in
theorem via_empty_iff (edge : α → α → Prop) (a b : α) :
    Via edge ∅ a b ↔ a = b ∨ edge a b := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | direct hab => exact Or.inr hab
    | join hc _ _ => exact (Finset.notMem_empty _ hc).elim
  · rintro (rfl | hab)
    · exact .refl a
    · exact .direct hab

end PnpResearch.L1982
