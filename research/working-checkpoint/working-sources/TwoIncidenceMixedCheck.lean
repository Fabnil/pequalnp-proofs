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
