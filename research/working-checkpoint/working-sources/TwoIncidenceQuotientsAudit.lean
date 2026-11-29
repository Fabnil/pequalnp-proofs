import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fin.Basic

namespace PnpResearch.IncidenceMerges

variable {P L : Type*}

/-- Two added incidences in different factors must have a genuine cross incidence. -/
def CrossSafe (I H K : P → L → Prop) : Prop :=
  ∀ p q l m, H p l → ¬ I p l → K q m → ¬ I q m → I p m ∨ I q l

/-- The detector identifies two point variables. An adjacency of either point is recognized
as an adjacency of both points. -/
def MergesPoints (I H : P → L → Prop) (p q : P) : Prop :=
  p ≠ q ∧ (∀ l, I p l → H q l) ∧ (∀ l, I q l → H p l)

def MergesLines (I H : P → L → Prop) (l m : L) : Prop :=
  l ≠ m ∧ (∀ p, I p l → H p m) ∧ (∀ p, I p m → H p l)

def NoQuadrangle (I : P → L → Prop) : Prop :=
  ∀ ⦃p q l m⦄, I p l → I p m → I q l → I q m → p = q ∨ l = m

def ExclusiveLines (I : P → L → Prop) : Prop :=
  ∀ ⦃p q⦄, p ≠ q → ∃ l m, l ≠ m ∧ I q l ∧ ¬ I p l ∧ I q m ∧ ¬ I p m

def ExclusivePoints (I : P → L → Prop) : Prop :=
  ∀ ⦃l m⦄, l ≠ m → ∃ p q, p ≠ q ∧ I p m ∧ ¬ I p l ∧ I q m ∧ ¬ I q l

variable {I H K : P → L → Prop}

theorem CrossSafe.symm (h : CrossSafe I H K) : CrossSafe I K H := by
  intro p q l m hp hn hq hm
  exact (h q p m l hq hm hp hn).symm

theorem CrossSafe.no_common_point (h : CrossSafe I H K)
    {p : P} {l m : L} (hl : H p l) (nl : ¬ I p l) (hm : K p m) (nm : ¬ I p m) : False :=
  (h p p l m hl nl hm nm).elim nm nl

theorem CrossSafe.no_common_line (h : CrossSafe I H K)
    {p q : P} {l : L} (hp : H p l) (np : ¬ I p l) (hq : K q l) (nq : ¬ I q l) : False :=
  (h p q l l hp np hq nq).elim np nq

theorem MergesPoints.extra_at (h : MergesPoints I H p q) (hex : ExclusiveLines I) :
    ∃ l, H p l ∧ ¬ I p l := by
  obtain ⟨l, _, _, il, nl, _, _⟩ := hex h.1
  exact ⟨l, h.2.2 l il, nl⟩

theorem MergesPoints.symm (h : MergesPoints I H p q) : MergesPoints I H q p :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem MergesLines.extra_at (h : MergesLines I H l m) (hex : ExclusivePoints I) :
    ∃ p, H p l ∧ ¬ I p l := by
  obtain ⟨p, _, _, ip, np, _, _⟩ := hex h.1
  exact ⟨p, h.2.2 p ip, np⟩

theorem MergesLines.symm (h : MergesLines I H l m) : MergesLines I H m l :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

end PnpResearch.IncidenceMerges

namespace PnpResearch.IncidenceMerges

variable {P L : Type*} {I H K : P → L → Prop}

private theorem privateLineAvoiding (quad : NoQuadrangle I) (exclusive : ExclusiveLines I)
    {a b c : P} (ab : a ≠ b) (bc : b ≠ c) : ∃ l, I b l ∧ ¬ I a l ∧ ¬ I c l := by
  obtain ⟨l, m, lm, hbl, hal, hbm, ham⟩ := exclusive ab
  by_cases hcl : I c l
  · refine ⟨m, hbm, ham, ?_⟩
    intro hcm
    exact (quad hbl hbm hcl hcm).elim bc lm
  · exact ⟨l, hbl, hal, hcl⟩

theorem no_two_point_merges {p q r s : P}
    (safe : CrossSafe I H K) (quad : NoQuadrangle I) (exclusive : ExclusiveLines I)
    (hpq : MergesPoints I H p q) (hrs : MergesPoints I K r s) : False := by
  have hps : p ≠ s := by
    intro heq
    subst s
    obtain ⟨l, hl, nl⟩ := hpq.extra_at exclusive
    obtain ⟨m, hm, nm⟩ := hrs.symm.extra_at exclusive
    exact safe.no_common_point hl nl hm nm
  have hqr : q ≠ r := by
    intro heq
    subst r
    obtain ⟨l, hl, nl⟩ := hpq.symm.extra_at exclusive
    obtain ⟨m, hm, nm⟩ := hrs.extra_at exclusive
    exact safe.no_common_point hl nl hm nm
  obtain ⟨l, hql, hpl, hrl⟩ := privateLineAvoiding quad exclusive hpq.1 hqr
  obtain ⟨m, hsm, hrm, hpm⟩ := privateLineAvoiding quad exclusive hrs.1 (Ne.symm hps)
  exact (safe p r l m (hpq.2.2 l hql) hpl (hrs.2.2 m hsm) hrm).elim hpm hrl

theorem no_two_line_merges {l m u v : L}
    (safe : CrossSafe I H K) (quad : NoQuadrangle I) (exclusive : ExclusivePoints I)
    (hlm : MergesLines I H l m) (huv : MergesLines I K u v) : False := by
  let I' : L → P → Prop := fun l p => I p l
  let H' : L → P → Prop := fun l p => H p l
  let K' : L → P → Prop := fun l p => K p l
  have safe' : CrossSafe I' H' K' := by
    intro a b p q hp np hq nq
    exact (safe p q a b hp np hq nq).symm
  have quad' : NoQuadrangle I' := by
    intro a b p q hpa hqa hpb hqb
    exact (quad hpa hpb hqa hqb).symm
  exact no_two_point_merges safe' quad' exclusive hlm huv

end PnpResearch.IncidenceMerges

namespace PnpResearch.IncidenceMerges

variable {P L : Type*} {I H K : P → L → Prop}

private theorem agree_on_added_line {p q : P} {l : L} (safe : CrossSafe I H K)
    (merge : MergesPoints I H p q) (extra : ∃ a, K a l ∧ ¬ I a l) :
    I p l ↔ I q l := by
  obtain ⟨a, added, notBase⟩ := extra
  constructor
  · intro base
    by_contra gone
    exact safe.no_common_line (merge.2.1 l base) gone added notBase
  · intro base
    by_contra gone
    exact safe.no_common_line (merge.2.2 l base) gone added notBase

private theorem agree_on_added_point {p : P} {l m : L} (safe : CrossSafe I H K)
    (merge : MergesLines I K l m) (extra : ∃ a, H p a ∧ ¬ I p a) :
    I p l ↔ I p m := by
  obtain ⟨a, added, notBase⟩ := extra
  constructor
  · intro base
    by_contra gone
    exact safe.no_common_point added notBase (merge.2.1 p base) gone
  · intro base
    by_contra gone
    exact safe.no_common_point added notBase (merge.2.2 p base) gone

/-- Opposite factors cannot identify a pair of points and a pair of lines. -/
theorem no_mixed_merges {p q : P} {l m : L} (safe : CrossSafe I H K)
    (thin : NoQuadrangle I) (ep : ExclusivePoints I) (el : ExclusiveLines I)
    (hp : MergesPoints I H p q) (hl : MergesLines I K l m) : False := by
  have sameLine := agree_on_added_line safe hp (hl.extra_at ep)
  have samePoint := agree_on_added_point safe hl (hp.extra_at el)
  have otherPoint := agree_on_added_point safe hl (hp.symm.extra_at el)
  have noCorner : ¬ I p l := by
    intro pl
    have ql := sameLine.mp pl
    exact (thin pl (samePoint.mp pl) ql (otherPoint.mp ql)).elim hp.1 hl.1
  obtain ⟨a, b, ab, qa, npa, qb, npb⟩ := el hp.1
  obtain ⟨r, s, rs, rm, nrl, sm, nsl⟩ := ep hl.1
  have cross (x : L) (y : P) (qX : I q x) (npX : ¬ I p x)
      (yM : I y m) (nyL : ¬ I y l) : I y x :=
    (safe p y x l (hp.2.2 x qX) npX (hl.2.2 y yM) nyL).resolve_left noCorner
  exact (thin (cross a r qa npa rm nrl) (cross b r qb npb rm nrl)
    (cross a s qa npa sm nsl) (cross b s qb npb sm nsl)).elim rs ab

def containsEdge (I : P → L → Prop) (points : Finset P) (lines : Finset L) : Prop :=
  ∃ p ∈ points, ∃ l ∈ lines, I p l

/-- Rejection on maximal incidence-free inputs with at most two points already implies
the cross-incidence condition for two edge detectors. -/
theorem crossSafe_of_maximal_tests [DecidableEq P] (away : Finset P → Finset L)
    (away_spec : ∀ (S : Finset P) (l : L), l ∈ away S ↔ ∀ p ∈ S, ¬ I p l)
    (test : ∀ S : Finset P, S.card ≤ 2 →
      ¬ (containsEdge H S (away S) ∧ containsEdge K S (away S))) :
    CrossSafe I H K := by
  intro p q l m posH negI posK negJ
  by_contra! absent
  let S : Finset P := {p, q}
  have members (x : P) : x ∈ S ↔ x = p ∨ x = q := by simp [S]
  have two : S.card ≤ 2 := (Finset.card_insert_le p {q}).trans (by simp)
  have awayL : l ∈ away S := (away_spec _ _).mpr (by
    intro x hx
    rcases (members x).mp hx with rfl | rfl
    · exact negI
    · exact absent.2)
  have awayM : m ∈ away S := (away_spec _ _).mpr (by
    intro x hx
    rcases (members x).mp hx with rfl | rfl
    · exact absent.1
    · exact negJ)
  exact test S two
    ⟨⟨p, (members p).mpr (Or.inl rfl), l, awayL, posH⟩,
     ⟨q, (members q).mpr (Or.inr rfl), m, awayM, posK⟩⟩

/-- Once the two edge detectors pass the cross test, their conjunction is exact
on all sets of active points and lines. -/
theorem conjunction_exact (safe : CrossSafe I H K)
    (superH : ∀ p l, I p l → H p l) (superK : ∀ p l, I p l → K p l)
    (points : Finset P) (lines : Finset L) :
    (containsEdge H points lines ∧ containsEdge K points lines) ↔ containsEdge I points lines := by
  constructor
  · rintro ⟨⟨p, hp, l, hl, hpL⟩, ⟨q, hq, m, hm, hqM⟩⟩
    by_cases base1 : I p l
    · exact ⟨p, hp, l, hl, base1⟩
    by_cases base2 : I q m
    · exact ⟨q, hq, m, hm, base2⟩
    rcases safe p q l m hpL base1 hqM base2 with cross | cross
    · exact ⟨p, hp, m, hm, cross⟩
    · exact ⟨q, hq, l, hl, cross⟩
  · rintro ⟨p, hp, l, hl, base⟩
    exact ⟨⟨p, hp, l, hl, superH p l base⟩, ⟨p, hp, l, hl, superK p l base⟩⟩

end PnpResearch.IncidenceMerges

namespace PnpResearch.IncidenceMerges

variable {P L : Type*} {I H K : P → L → Prop}

/-- Replacing vertices by their class labels adds every edge between classes
that already have an incident pair. -/
def quotientEdges {A B : Type*} (I : P → L → Prop) (pointClass : P → A)
    (lineClass : L → B) (p : P) (l : L) : Prop :=
  ∃ q m, pointClass q = pointClass p ∧ lineClass m = lineClass l ∧ I q m

private theorem injective_quotient {A B : Type*} (pointClass : P → A) (lineClass : L → B)
    (hp : Function.Injective pointClass) (hl : Function.Injective lineClass) (p : P) (l : L) :
    quotientEdges I pointClass lineClass p l ↔ I p l := by
  constructor
  · rintro ⟨q, m, p_eq, l_eq, edge⟩
    simpa only [hp p_eq, hl l_eq] using edge
  · intro edge
    exact ⟨p, l, rfl, rfl, edge⟩

private theorem quotient_merges {A B : Type*} (pointClass : P → A) (lineClass : L → B)
    (merged : ¬ (Function.Injective pointClass ∧ Function.Injective lineClass)) :
    (∃ p q, MergesPoints I (quotientEdges I pointClass lineClass) p q) ∨
      ∃ l m, MergesLines I (quotientEdges I pointClass lineClass) l m := by
  classical
  by_cases hp : Function.Injective pointClass
  · have hl : ¬ Function.Injective lineClass := fun h => merged ⟨hp, h⟩
    obtain ⟨l, m, same, ne⟩ : ∃ l m, lineClass l = lineClass m ∧ l ≠ m := by
      by_contra! h
      exact hl h
    exact Or.inr ⟨l, m, ne, fun p e => ⟨p, l, rfl, same, e⟩,
      fun p e => ⟨p, m, rfl, same.symm, e⟩⟩
  · obtain ⟨p, q, same, ne⟩ : ∃ p q, pointClass p = pointClass q ∧ p ≠ q := by
      by_contra! h
      exact hp h
    exact Or.inl ⟨p, q, ne, fun l e => ⟨p, l, same, rfl, e⟩,
      fun l e => ⟨q, l, same.symm, rfl, e⟩⟩

theorem no_two_merges (safe : CrossSafe I H K) (thin : NoQuadrangle I)
    (ep : ExclusivePoints I) (el : ExclusiveLines I)
    (h : (∃ p q, MergesPoints I H p q) ∨ ∃ l m, MergesLines I H l m)
    (k : (∃ p q, MergesPoints I K p q) ∨ ∃ l m, MergesLines I K l m) : False := by
  rcases h with ⟨p, q, pq⟩ | ⟨l, m, lm⟩
  · rcases k with ⟨r, s, rs⟩ | ⟨l, m, lm⟩
    · exact no_two_point_merges safe thin el pq rs
    · exact no_mixed_merges safe thin ep el pq lm
  · rcases k with ⟨p, q, pq⟩ | ⟨r, s, rs⟩
    · exact no_mixed_merges safe.symm thin ep el pq lm
    · exact no_two_line_merges safe thin ep lm rs

/-- If two quotient edge detectors satisfy the cross-incidence condition, at least
one of the detectors already recognizes exactly the original edges. -/
theorem one_quotient_exact {A B C D : Type*} (p₁ : P → A) (l₁ : L → B)
    (p₂ : P → C) (l₂ : L → D)
    (thin : NoQuadrangle I) (ep : ExclusivePoints I) (el : ExclusiveLines I)
    (safe : CrossSafe I (quotientEdges I p₁ l₁) (quotientEdges I p₂ l₂)) :
    (∀ p l, quotientEdges I p₁ l₁ p l ↔ I p l) ∨
      ∀ p l, quotientEdges I p₂ l₂ p l ↔ I p l := by
  classical
  by_cases h : Function.Injective p₁ ∧ Function.Injective l₁
  · exact Or.inl (injective_quotient p₁ l₁ h.1 h.2)
  by_cases k : Function.Injective p₂ ∧ Function.Injective l₂
  · exact Or.inr (injective_quotient p₂ l₂ k.1 k.2)
  exact (no_two_merges safe thin ep el
    (quotient_merges p₁ l₁ h) (quotient_merges p₂ l₂ k)).elim

end PnpResearch.IncidenceMerges

namespace PnpResearch.IncidenceMerges.Plane3

/-- Singer incidence for the projective plane of order three, with point then line. -/
def Incidence (p l : Fin 13) : Prop :=
  p = l ∨ p = l + 1 ∨ p = l + 3 ∨ p = l + 9

instance (p l : Fin 13) : Decidable (Incidence p l) := by
  unfold Incidence
  infer_instance

set_option maxRecDepth 5000 in
private theorem commonPoints : ∀ l m : Fin 13, l ≠ m →
    (Finset.univ.filter (fun p => Incidence p l ∧ Incidence p m)).card ≤ 1 := by
  decide +kernel

set_option maxRecDepth 5000 in
private theorem lineDifference : ∀ p q : Fin 13, p ≠ q →
    1 < (Finset.univ.filter (fun l => Incidence q l ∧ ¬ Incidence p l)).card := by
  decide +kernel

set_option maxRecDepth 5000 in
private theorem pointDifference : ∀ l m : Fin 13, l ≠ m →
    1 < (Finset.univ.filter (fun p => Incidence p m ∧ ¬ Incidence p l)).card := by
  decide +kernel

theorem noQuadrangle : NoQuadrangle Incidence := by
  intro p q l m pl pm ql qm
  by_cases same : l = m
  · exact Or.inr same
  · left
    exact Finset.card_le_one.mp (commonPoints l m same)
      p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pl, pm⟩)
      q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ql, qm⟩)

theorem exclusiveLines : ExclusiveLines Incidence := by
  intro p q different
  obtain ⟨l, hl, m, hm, distinct⟩ := Finset.one_lt_card.mp (lineDifference p q different)
  obtain ⟨ql, npl⟩ := (Finset.mem_filter.mp hl).2
  obtain ⟨qm, npm⟩ := (Finset.mem_filter.mp hm).2
  exact ⟨l, m, distinct, ql, npl, qm, npm⟩

theorem exclusivePoints : ExclusivePoints Incidence := by
  intro l m different
  obtain ⟨p, hp, q, hq, distinct⟩ := Finset.one_lt_card.mp (pointDifference l m different)
  obtain ⟨pm, npl⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨qm, nql⟩ := (Finset.mem_filter.mp hq).2
  exact ⟨p, q, distinct, pm, npl, qm, nql⟩

end PnpResearch.IncidenceMerges.Plane3

namespace PnpResearch.IncidenceMerges.Plane3

noncomputable def disjointLines (S : Finset (Fin 13)) : Finset (Fin 13) := by
  classical
  exact Finset.univ.filter fun l => ∀ p ∈ S, ¬ Incidence p l

theorem mem_disjointLines (S : Finset (Fin 13)) (l : Fin 13) :
    l ∈ disjointLines S ↔ ∀ p ∈ S, ¬ Incidence p l := by
  classical
  simp [disjointLines]

/-- Rejection on the point-side tests of L-meta-18915 rules out using two strict
quotients of the order-three plane. The two-line and singleton tests are unnecessary
for this obstruction. -/
theorem one_quotient_exact_of_tests {A B C D : Type*} (p₁ : Fin 13 → A) (l₁ : Fin 13 → B)
    (p₂ : Fin 13 → C) (l₂ : Fin 13 → D)
    (reject : ∀ S : Finset (Fin 13), S.card ≤ 3 →
      ¬ (containsEdge (quotientEdges Incidence p₁ l₁) S (disjointLines S) ∧
        containsEdge (quotientEdges Incidence p₂ l₂) S (disjointLines S))) :
    (∀ p l, quotientEdges Incidence p₁ l₁ p l ↔ Incidence p l) ∨
      ∀ p l, quotientEdges Incidence p₂ l₂ p l ↔ Incidence p l :=
  one_quotient_exact p₁ l₁ p₂ l₂ noQuadrangle exclusivePoints exclusiveLines
    (crossSafe_of_maximal_tests disjointLines mem_disjointLines
      (fun S small => reject S (small.trans (by decide))))

end PnpResearch.IncidenceMerges.Plane3

#print axioms PnpResearch.IncidenceMerges.crossSafe_of_maximal_tests
#print axioms PnpResearch.IncidenceMerges.conjunction_exact
#print axioms PnpResearch.IncidenceMerges.no_two_merges
#print axioms PnpResearch.IncidenceMerges.one_quotient_exact
#print axioms PnpResearch.IncidenceMerges.Plane3.one_quotient_exact_of_tests
