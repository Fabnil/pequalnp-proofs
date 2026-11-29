import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card

namespace PEqualNP.Outside.L_lib_2696.Base

open Finset

def cover {d : ℕ} (E : Finset (Fin d × Fin d)) (C : Finset (Fin d)) : Prop :=
  ∀ z ∈ E, z.1 ∈ C ∨ z.2 ∈ C

def minimum {d : ℕ} (E : Finset (Fin d × Fin d)) (C : Finset (Fin d)) : Prop :=
  cover E C ∧ ∀ V, cover E V → C.card ≤ V.card

def ideal {ι : Type} (R : ι → ι → Prop) (T : Finset ι) : Prop :=
  ∀ i j, R i j → j ∈ T → i ∈ T

noncomputable def boundary {ι : Type} [Fintype ι] (R : ι → ι → Prop) :
    Finset (ι × ι) := by
  classical
  exact univ.filter (fun z => z.1 ≠ z.2 ∧ R z.1 z.2 ∧
    ∀ u, R z.1 u → R u z.2 → u = z.1 ∨ u = z.2)

def inside (b : ℕ) : ℕ := b + (if b = 1 then 0 else b)

noncomputable def coverPattern {n d : ℕ} (p : Fin n → Fin d) (C : Finset (Fin d)) :
    Finset (Fin n) := by
  classical
  exact univ.filter (fun i => p i ∉ C)

noncomputable def idealPattern {n t : ℕ} (p : Fin n → Fin t) (flip : Finset (Fin n))
    (T : Finset (Fin t)) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => (p i ∈ T ↔ i ∉ flip))

noncomputable def coverCount {n d : ℕ} (E : Finset (Fin d × Fin d)) (p : Fin n → Fin d)
    (X : Finset (Fin n)) : ℕ := by
  classical
  exact ((univ : Finset (Finset (Fin d))).filter
    (fun T => cover E T ∧ coverPattern p T = X ∧ ∀ V, cover E V → T.card ≤ V.card)).card

noncomputable def idealCount {n t : ℕ} (R : Fin t → Fin t → Prop) (p : Fin n → Fin t)
    (flip X : Finset (Fin n)) : ℕ := by
  classical
  exact ((univ : Finset (Finset (Fin t))).filter
    (fun T => ideal R T ∧ idealPattern p flip T = X)).card

def Host (n D k e : ℕ) (m : Finset (Fin n) → ℕ) : Prop :=
  ∃ (d : ℕ) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (p : Fin n → Fin d),
    d ≤ k ∧ E.card ≤ e ∧ (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
    (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D) ∧
    Function.Injective p ∧ ∀ X, coverCount E p X = m X

def PosetData (n D k e : ℕ) (m : Finset (Fin n) → ℕ) : Prop :=
  ∃ (t : ℕ) (R : Fin t → Fin t → Prop) (p : Fin n → Fin t)
      (flip : Finset (Fin n)) (b : Fin t → ℕ),
    let H := boundary R
    (∀ i, R i i) ∧ (∀ i j u, R i j → R j u → R i u) ∧
    (∀ i j, R i j → R j i → i = j) ∧ Function.Injective p ∧
    (∀ i j, R (p i) (p j) → i = j) ∧ (∀ i, 0 < b i) ∧
    2 * univ.sum b ≤ k ∧ univ.sum (fun i => inside (b i)) + H.card ≤ e ∧
    (∀ i, inside (b i) + (H.filter (fun z => z.1 = i)).card ≤ D * b i ∧
      inside (b i) + (H.filter (fun z => z.2 = i)).card ≤ D * b i) ∧
    ∀ X, idealCount R p flip X = m X

theorem mem_boundary {ι : Type} [Fintype ι] {R : ι → ι → Prop} {i j : ι} :
    (i,j) ∈ boundary R ↔ i ≠ j ∧ R i j ∧
      ∀ u, R i u → R u j → u = i ∨ u = j := by
  classical
  simp [boundary]

theorem mem_coverPattern {n d : ℕ} {p : Fin n → Fin d} {C : Finset (Fin d)} {i : Fin n} :
    i ∈ coverPattern p C ↔ p i ∉ C := by
  classical
  simp [coverPattern]

theorem mem_idealPattern {n t : ℕ} {p : Fin n → Fin t} {flip : Finset (Fin n)}
    {T : Finset (Fin t)} {i : Fin n} :
    i ∈ idealPattern p flip T ↔ (p i ∈ T ↔ i ∉ flip) := by
  classical
  simp [idealPattern]

end PEqualNP.Outside.L_lib_2696.Base

namespace PEqualNP.Outside.L_lib_2696

-- The Hall argument below is adapted from the accepted L-meta-17703.
namespace Cover

theorem side {α β : Type} [DecidableEq α] [DecidableEq β] (E : Finset (α × β))
    (P : Finset α) (Q : Finset β)
    (hmin : ∀ (P' : Finset α) (Q' : Finset β), (∀ e ∈ E, e.1 ∈ P' ∨ e.2 ∈ Q') →
      P.card + Q.card ≤ P'.card + Q'.card)
    (hcov : ∀ e ∈ E, e.1 ∈ P ∨ e.2 ∈ Q) :
    ∃ f : {p // p ∈ P} → β, Function.Injective f ∧ ∀ p, (p.val, f p) ∈ E ∧ f p ∉ Q := by
  let t : {p // p ∈ P} → Finset β :=
    fun p => ((E.filter (fun e => e.1 = p.val)).image Prod.snd) \ Q
  have hall : ∀ S : Finset {p // p ∈ P}, S.card ≤ (S.biUnion t).card := by
    intro S
    have hsub : S.image Subtype.val ⊆ P := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      exact p.property
    have hc := hmin (P \ S.image Subtype.val) (Q ∪ S.biUnion t) (by
      intro e he
      rcases hcov e he with h | h
      · by_cases hS : e.1 ∈ S.image Subtype.val
        · right
          by_cases hq : e.2 ∈ Q
          · exact Finset.mem_union_left _ hq
          · apply Finset.mem_union_right
            obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hS
            rw [Finset.mem_biUnion]
            refine ⟨p, hp, ?_⟩
            show e.2 ∈ ((E.filter (fun e => e.1 = p.val)).image Prod.snd) \ Q
            rw [Finset.mem_sdiff]
            exact ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hpe.symm⟩, rfl⟩, hq⟩
        · left
          exact Finset.mem_sdiff.mpr ⟨h, hS⟩
      · right
        exact Finset.mem_union_left _ h)
    have h1 : (P \ S.image Subtype.val).card + (S.image Subtype.val).card = P.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have h2 : (S.image Subtype.val).card = S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    have h3 := Finset.card_union_le Q (S.biUnion t)
    omega
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨f, hinj, fun p => ?_⟩
  have := hf p
  have h' : f p ∈ ((E.filter (fun e => e.1 = p.val)).image Prod.snd) \ Q := this
  rw [Finset.mem_sdiff] at h'
  obtain ⟨e, he, hef⟩ := Finset.mem_image.mp h'.1
  obtain ⟨heE, hep⟩ := Finset.mem_filter.mp he
  refine ⟨?_, h'.2⟩
  have : e = (p.val, f p) := Prod.ext hep hef
  rw [← this]
  exact heE

theorem konig {α β : Type} [DecidableEq α] [DecidableEq β] (E : Finset (α × β)) :
    ∃ (M : Finset (α × β)) (P : Finset α) (Q : Finset β), M ⊆ E ∧
      (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧ (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') ∧
      (∀ e ∈ E, e.1 ∈ P ∨ e.2 ∈ Q) ∧ P.card + Q.card ≤ M.card := by
  classical
  have hex : ∃ k : ℕ, ∃ (P : Finset α) (Q : Finset β),
      (∀ e ∈ E, e.1 ∈ P ∨ e.2 ∈ Q) ∧ P.card + Q.card = k :=
    ⟨_, E.image Prod.fst, ∅, fun e he => Or.inl (Finset.mem_image_of_mem _ he), rfl⟩
  obtain ⟨P, Q, hcov, hk⟩ := Nat.find_spec hex
  have hmin : ∀ (P' : Finset α) (Q' : Finset β), (∀ e ∈ E, e.1 ∈ P' ∨ e.2 ∈ Q') →
      P.card + Q.card ≤ P'.card + Q'.card := by
    intro P' Q' h
    rw [hk]
    exact Nat.find_min' hex ⟨P', Q', h, rfl⟩
  obtain ⟨f, hfi, hf⟩ := side E P Q hmin hcov
  have hswap : ∀ (a : α) (b : β), (b, a) ∈ E.image Prod.swap ↔ (a, b) ∈ E := by
    intro a b
    constructor
    · intro h
      obtain ⟨e, he, hab⟩ := Finset.mem_image.mp h
      have : e = (a, b) := by
        rw [← Prod.swap_swap e, hab]; rfl
      rw [← this]; exact he
    · intro h
      exact Finset.mem_image.mpr ⟨(a, b), h, rfl⟩
  obtain ⟨g, hgi, hg⟩ := side (E.image Prod.swap) Q P (by
      intro Q' P' h
      have := hmin P' Q' (fun e he => by
        have := h (e.2, e.1) ((hswap e.1 e.2).mpr he)
        exact this.symm)
      omega) (by
      intro e he
      have h1 : (e.2, e.1) ∈ E := (hswap e.2 e.1).mp he
      exact (hcov _ h1).symm)
  have hg' : ∀ q : {q // q ∈ Q}, (g q, q.val) ∈ E ∧ g q ∉ P :=
    fun q => ⟨(hswap _ _).mp (hg q).1, (hg q).2⟩
  let M1 : Finset (α × β) := P.attach.image (fun p => (p.val, f p))
  let M2 : Finset (α × β) := Q.attach.image (fun q => (g q, q.val))
  have m1 : ∀ e ∈ M1, ∃ p : {p // p ∈ P}, e = (p.val, f p) := by
    intro e he
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp he
    exact ⟨p, hp.symm⟩
  have m2 : ∀ e ∈ M2, ∃ q : {q // q ∈ Q}, e = (g q, q.val) := by
    intro e he
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp he
    exact ⟨q, hq.symm⟩
  refine ⟨M1 ∪ M2, P, Q, ?_, ?_, ?_, hcov, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨p, rfl⟩ := m1 e h
      exact (hf p).1
    · obtain ⟨q, rfl⟩ := m2 e h
      exact (hg' q).1
  · intro e he e' he' h
    rcases Finset.mem_union.mp he with h1 | h1 <;> rcases Finset.mem_union.mp he' with h2 | h2
    · obtain ⟨p, rfl⟩ := m1 e h1
      obtain ⟨p', rfl⟩ := m1 e' h2
      have : p = p' := Subtype.ext h
      rw [this]
    · obtain ⟨p, rfl⟩ := m1 e h1
      obtain ⟨q, rfl⟩ := m2 e' h2
      exfalso
      apply (hg' q).2
      have h' : p.val = g q := h
      rw [← h']
      exact p.property
    · obtain ⟨q, rfl⟩ := m2 e h1
      obtain ⟨p, rfl⟩ := m1 e' h2
      exfalso
      apply (hg' q).2
      have h' : g q = p.val := h
      rw [h']
      exact p.property
    · obtain ⟨q, rfl⟩ := m2 e h1
      obtain ⟨q', rfl⟩ := m2 e' h2
      have : q = q' := hgi h
      rw [this]
  · intro e he e' he' h
    rcases Finset.mem_union.mp he with h1 | h1 <;> rcases Finset.mem_union.mp he' with h2 | h2
    · obtain ⟨p, rfl⟩ := m1 e h1
      obtain ⟨p', rfl⟩ := m1 e' h2
      have : p = p' := hfi h
      rw [this]
    · obtain ⟨p, rfl⟩ := m1 e h1
      obtain ⟨q, rfl⟩ := m2 e' h2
      exfalso
      apply (hf p).2
      have h' : f p = q.val := h
      rw [h']
      exact q.property
    · obtain ⟨q, rfl⟩ := m2 e h1
      obtain ⟨p, rfl⟩ := m1 e' h2
      exfalso
      apply (hf p).2
      have h' : q.val = f p := h
      rw [← h']
      exact q.property
    · obtain ⟨q, rfl⟩ := m2 e h1
      obtain ⟨q', rfl⟩ := m2 e' h2
      have : q = q' := Subtype.ext h
      rw [this]
  · have hd : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨p, rfl⟩ := m1 e h1
      obtain ⟨q, hq⟩ := m2 _ h2
      apply (hg' q).2
      have h' : p.val = g q := congrArg Prod.fst hq
      rw [← h']
      exact p.property
    have c1 : M1.card = P.card := by
      rw [Finset.card_image_of_injective _ (fun p p' h => Subtype.ext (congrArg Prod.fst h)),
        Finset.card_attach]
    have c2 : M2.card = Q.card := by
      rw [Finset.card_image_of_injective _ (fun q q' h => Subtype.ext (congrArg Prod.snd h)),
        Finset.card_attach]
    rw [Finset.card_union_of_disjoint hd, c1, c2]

end Cover

end PEqualNP.Outside.L_lib_2696

namespace PEqualNP.Outside.L_lib_2696.Match

open Base Finset

variable {α : Type} [Fintype α] {d : ℕ}

def endAt (l r : α → Fin d) (bits : α → Bool) (a : α) : Fin d :=
  if bits a = true then l a else r a

def choices (l r : α → Fin d) (bits : α → Bool) : Finset (Fin d) :=
  univ.image (endAt l r bits)

theorem endAt_injective {l r : α → Fin d} (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b) (bits : α → Bool) :
    Function.Injective (endAt l r bits) := by
  intro a b h
  by_cases ha : bits a = true <;> by_cases hb : bits b = true
  · exact hl (by simpa [endAt, ha, hb] using h)
  · exact False.elim (sep a b (by simpa [endAt, ha, hb] using h))
  · exact False.elim (sep b a (by simpa [endAt, ha, hb] using h.symm))
  · exact hr (by simpa [endAt, ha, hb] using h)

theorem card_choices {l r : α → Fin d} (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b) (bits : α → Bool) :
    (choices l r bits).card = Fintype.card α := by
  rw [choices, card_image_of_injective _ (endAt_injective hl hr sep bits), card_univ]

theorem left_mem {l r : α → Fin d} (hl : Function.Injective l)
    (sep : ∀ a b, l a ≠ r b) (a : α) (bits : α → Bool) :
    l a ∈ choices l r bits ↔ bits a = true := by
  constructor
  · intro hm
    obtain ⟨b, _, hb⟩ := mem_image.mp hm
    by_cases h : bits b = true
    · have eq : b = a := hl (by simpa [endAt, h] using hb)
      simpa [eq] using h
    · exact False.elim (sep a b (by simpa [endAt, h] using hb.symm))
  · intro h
    exact mem_image.mpr ⟨a, mem_univ _, by simp [endAt, h]⟩

theorem right_mem {l r : α → Fin d} (hr : Function.Injective r)
    (sep : ∀ a b, l a ≠ r b) (a : α) (bits : α → Bool) :
    r a ∈ choices l r bits ↔ bits a = false := by
  constructor
  · intro hm
    obtain ⟨b, _, hb⟩ := mem_image.mp hm
    by_cases h : bits b = true
    · exact False.elim (sep b a (by simpa [endAt, h] using hb))
    · have eq : b = a := hr (by simpa [endAt, h] using hb)
      simpa [eq] using h
  · intro h
    exact mem_image.mpr ⟨a, mem_univ _, by simp [endAt, h]⟩

def read (l : α → Fin d) (C : Finset (Fin d)) (a : α) : Bool :=
  decide (l a ∈ C)

theorem read_choices {l r : α → Fin d} (hl : Function.Injective l)
    (sep : ∀ a b, l a ≠ r b) (bits : α → Bool) :
    read l (choices l r bits) = bits := by
  funext a
  cases h : bits a <;> simp [read, left_mem hl sep, h]

theorem choices_subset {l r : α → Fin d} {E : Finset (Fin d × Fin d)}
    (hedge : ∀ a, (l a, r a) ∈ E) {C : Finset (Fin d)} (hC : cover E C) :
    choices l r (read l C) ⊆ C := by
  intro v hv
  obtain ⟨a, _, ha⟩ := mem_image.mp hv
  subst v
  by_cases h : l a ∈ C
  · simpa [endAt, read, h] using h
  · have h' := (hC (l a, r a) (hedge a)).resolve_left h
    simpa [endAt, read, h] using h'

theorem choices_eq_of_small {l r : α → Fin d} (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b)
    {E : Finset (Fin d × Fin d)} (hedge : ∀ a, (l a, r a) ∈ E)
    {C : Finset (Fin d)} (hC : cover E C) (hsmall : C.card ≤ Fintype.card α) :
    choices l r (read l C) = C :=
  eq_of_subset_of_card_le (choices_subset hedge hC) (by
    rw [card_choices hl hr sep]
    exact hsmall)

theorem minimum_iff_choices (l r : α → Fin d) (hl : Function.Injective l)
    (hr : Function.Injective r) (sep : ∀ a b, l a ≠ r b) {E : Finset (Fin d × Fin d)}
    (hedge : ∀ a, (l a, r a) ∈ E) {B : Finset (Fin d)} (hB : cover E B)
    (hBcard : B.card ≤ Fintype.card α) {C : Finset (Fin d)} :
    minimum E C ↔ cover E C ∧ ∃ bits, choices l r bits = C := by
  constructor
  · intro h
    exact ⟨h.1, read l C, choices_eq_of_small hl hr sep hedge h.1 ((h.2 _ hB).trans hBcard)⟩
  · rintro ⟨hC, bits, rfl⟩
    refine ⟨hC, fun V hV => ?_⟩
    rw [card_choices hl hr sep, ← card_choices hl hr sep (read l V)]
    exact card_le_card (choices_subset hedge hV)

end PEqualNP.Outside.L_lib_2696.Match
