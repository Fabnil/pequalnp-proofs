import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19008.CoverEight

def roots : List Nat := [2147418115, 663661903884, 34144976944, 728266375360,
  21653750532, 103293914128, 26322415680, 344922804352, 414195942664,
  581968119809, 1065151898146]

def negative : Nat := 1099511562240
def tagA : Nat := 1099511627776
def tagB : Nat := 2199023255552
def tags : Nat := tagA ||| tagB

def signature (support : Nat) : Nat :=
  (List.range 11).foldl (fun state i =>
    if support.testBit i then state ||| roots.getD i 0 else state) 0

abbrev StockCase := List Nat × (Nat × Nat) × (Nat × Nat) × List (Nat × Nat)

def pureValues (c : StockCase) : List Nat := roots ++ c.1.map signature

def stockValues (c : StockCase) : List Nat :=
  let (ab, cd) := (c.2.1, c.2.2.1)
  pureValues c ++ [((signature ab.1 &&& signature ab.2) ||| tagA),
    ((signature cd.1 &&& signature cd.2) ||| tagB)]

def variants (c : StockCase) : List Nat :=
  let stock := stockValues c
  0 :: if c.1.length = 3 then
    (stock.flatMap fun a => stock.filterMap fun b =>
      let joined := a ||| b
      if joined &&& tags != 0 && !stock.contains joined then some joined else none).eraseDups
  else []

def extendedStock (c : StockCase) (extension : Nat) : List Nat :=
  if extension = 0 then stockValues c else extension :: stockValues c

def top (a b : Nat) : Nat :=
  (a &&& b &&& 65535) ||| if (a ||| b) &&& tags = tags then 65536 else 0

def marks (m : Nat) : Finset (Fin 17) :=
  Finset.univ.filter fun i => m.testBit i.val

def verifiesCut (stock : List Nat) (witness : Nat) : Bool :=
  decide ((marks witness).card = 9) &&
    stock.all (fun a => stock.all fun b =>
      if a &&& b &&& negative = 0 then decide ((marks (witness &&& top a b)).card ≤ 1)
      else true)

def verifiesCase (c : StockCase) : Bool :=
  (variants c).all fun e =>
    match (c.2.2.2).find? (fun r => r.1 == e) with
    | none => false
    | some (_, w) => verifiesCut (extendedStock c e) w

def Cover (terms : Finset Nat) : Prop :=
  ∀ i : Fin 17, ∃ t ∈ terms, t.testBit i.val = true

def ValidTerms (stock : List Nat) (terms : Finset Nat) : Prop :=
  ∀ t ∈ terms, ∃ a ∈ stock, ∃ b ∈ stock, a &&& b &&& negative = 0 ∧ t = top a b

theorem cut_blocks (stock : List Nat) (witness : Nat) (checked : verifiesCut stock witness = true)
    (terms : Finset Nat) (small : terms.card ≤ 8) (valid : ValidTerms stock terms)
    (covers : Cover terms) : False := by
  classical
  have arguments := Bool.and_eq_true_iff.mp checked
  have nine : (marks witness).card = 9 := of_decide_eq_true arguments.1
  have single (t : Nat) (ht : t ∈ terms) : (marks (witness &&& t)).card ≤ 1 := by
    obtain ⟨a, ha, b, hb, clean, rfl⟩ := valid t ht
    have v := List.all_eq_true.mp (List.all_eq_true.mp arguments.2 a ha) b hb
    simp only [clean, ↓reduceIte] at v
    exact of_decide_eq_true v
  let select (i : marks witness) : terms :=
    ⟨Classical.choose (covers i.val), (Classical.choose_spec (covers i.val)).1⟩
  have selected (i : marks witness) : (select i).val.testBit i.val.val = true :=
    (Classical.choose_spec (covers i.val)).2
  have injective : Function.Injective select := by
    intro i j same
    apply Subtype.ext
    by_contra distinct
    have hi : i.val ∈ marks (witness &&& (select i).val) := by
      have h := (Finset.mem_filter.mp i.property).2
      simp [marks, Nat.testBit_and, h, selected i]
    have hj : j.val ∈ marks (witness &&& (select i).val) := by
      have h := (Finset.mem_filter.mp j.property).2
      simp [marks, Nat.testBit_and, h, same, selected j]
    have two : 1 < (marks (witness &&& (select i).val)).card :=
      Finset.one_lt_card.mpr ⟨i.val, hi, j.val, hj, distinct⟩
    exact (not_lt_of_ge (single _ (select i).property)) two
  have count : (marks witness).card ≤ terms.card := by
    simpa using Fintype.card_le_of_injective select injective
  omega

theorem case_blocks (c : StockCase) (checked : verifiesCase c = true) {extension : Nat}
    (permitted : extension ∈ variants c) (terms : Finset Nat) (small : terms.card ≤ 8)
    (valid : ValidTerms (extendedStock c extension) terms) (covers : Cover terms) : False := by
  have h := List.all_eq_true.mp checked extension permitted
  cases found : c.2.2.2.find? (fun r => r.1 == extension) with
  | none => simp [found] at h
  | some p =>
    exact cut_blocks _ p.2 (by simpa [found] using h) terms small valid covers

end PEqualNP.Outside.L_meta_19008.CoverEight
