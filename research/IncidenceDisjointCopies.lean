import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

namespace PnpResearch.IncidenceDisjointCopies

variable {a b k : ℕ}

/-- Vertex `u` in copy `i` is at offset `i * n` in its own side of the graph. -/
def vertex {n : ℕ} (i : Fin k) (u : Fin n) : Fin (k * n) :=
  finProdFinEquiv (i, u)

theorem vertex_val {n : ℕ} (i : Fin k) (u : Fin n) :
    (vertex i u).val = u.val + n * i.val := rfl

private def edgeEmbedding : (Fin k × (Fin a × Fin b)) ↪ (Fin (k * a) × Fin (k * b)) where
  toFun e := (vertex e.1 e.2.1, vertex e.1 e.2.2)
  inj' := by
    rintro ⟨i, p, l⟩ ⟨j, q, m⟩ h
    have hp : (i, p) = (j, q) := finProdFinEquiv.injective (congrArg Prod.fst h)
    have hl : (i, l) = (j, m) := finProdFinEquiv.injective (congrArg Prod.snd h)
    have hij : i = j := congrArg Prod.fst hp
    have hpq : p = q := congrArg Prod.snd hp
    have hlm : l = m := congrArg Prod.snd hl
    exact Prod.ext hij (Prod.ext hpq hlm)

def copies (k : ℕ) (E : Finset (Fin a × Fin b)) : Finset (Fin (k * a) × Fin (k * b)) :=
  (Finset.univ ×ˢ E).map edgeEmbedding

@[simp]
theorem mem_copies_vertex {E : Finset (Fin a × Fin b)} {i j : Fin k} {p : Fin a} {l : Fin b} :
    (vertex i p, vertex j l) ∈ copies k E ↔ i = j ∧ (p, l) ∈ E := by
  simp only [copies, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨s, u, v⟩, huv, h⟩
    have hp : (s, u) = (i, p) := finProdFinEquiv.injective (congrArg Prod.fst h)
    have hl : (s, v) = (j, l) := finProdFinEquiv.injective (congrArg Prod.snd h)
    have hi : s = i := congrArg Prod.fst hp
    have hj : s = j := congrArg Prod.fst hl
    have hu : u = p := congrArg Prod.snd hp
    have hv : v = l := congrArg Prod.snd hl
    exact ⟨hi.symm.trans hj, by simpa only [hu, hv] using huv⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(i, p, l), h, rfl⟩

theorem mem_copies {E : Finset (Fin a × Fin b)} {p : Fin (k * a)} {l : Fin (k * b)} :
    (p, l) ∈ copies k E ↔
      (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm l).1 ∧
        ((finProdFinEquiv.symm p).2, (finProdFinEquiv.symm l).2) ∈ E := by
  obtain ⟨⟨i, u⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin a ≃ Fin (k * a)).surjective p
  obtain ⟨⟨j, v⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin b ≃ Fin (k * b)).surjective l
  simpa only [vertex, Equiv.symm_apply_apply] using
    (mem_copies_vertex (E := E) (i := i) (j := j) (p := u) (l := v))

theorem card_copies (k : ℕ) (E : Finset (Fin a × Fin b)) : (copies k E).card = k * E.card := by
  simp [copies]

theorem copies_mono (k : ℕ) {M E : Finset (Fin a × Fin b)} (h : M ⊆ E) : copies k M ⊆ copies k E := by
  rintro ⟨p, l⟩ hm
  obtain ⟨hs, he⟩ := mem_copies.mp hm
  exact mem_copies.mpr ⟨hs, h he⟩

theorem exists_edge_iff {E : Finset (Fin a × Fin b)} {F : Fin (k * a) → Fin (k * b) → Prop} :
    (∃ p l, (p, l) ∈ copies k E ∧ F p l) ↔
      ∃ i : Fin k, ∃ p l, (p, l) ∈ E ∧ F (vertex i p) (vertex i l) := by
  constructor
  · rintro ⟨p, l, he, hf⟩
    obtain ⟨⟨i, u⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin a ≃ Fin (k * a)).surjective p
    obtain ⟨⟨j, v⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin b ≃ Fin (k * b)).surjective l
    obtain ⟨rfl, hu⟩ := mem_copies_vertex.mp he
    exact ⟨i, u, v, hu, hf⟩
  · rintro ⟨i, p, l, he, hf⟩
    exact ⟨vertex i p, vertex i l, mem_copies_vertex.mpr ⟨rfl, he⟩, hf⟩

theorem copies_fourCycleFree (k : ℕ) {E : Finset (Fin a × Fin b)}
    (hE : ∀ (p q : Fin a) (l m : Fin b), p ≠ q → l ≠ m →
      ¬ ((p, l) ∈ E ∧ (p, m) ∈ E ∧ (q, l) ∈ E ∧ (q, m) ∈ E)) :
    ∀ (p q : Fin (k * a)) (l m : Fin (k * b)), p ≠ q → l ≠ m →
      ¬ ((p, l) ∈ copies k E ∧ (p, m) ∈ copies k E ∧ (q, l) ∈ copies k E ∧ (q, m) ∈ copies k E) := by
  rintro p q l m hpq hlm ⟨hpl, hpm, hql, hqm⟩
  obtain ⟨hpl, epl⟩ := mem_copies.mp hpl
  obtain ⟨hpm, epm⟩ := mem_copies.mp hpm
  obtain ⟨hql, eql⟩ := mem_copies.mp hql
  have eqm := (mem_copies.mp hqm).2
  refine hE _ _ _ _ ?_ ?_ ⟨epl, epm, eql, eqm⟩
  · intro he
    exact hpq (finProdFinEquiv.symm.injective (Prod.ext (hpl.trans hql.symm) he))
  · intro he
    exact hlm (finProdFinEquiv.symm.injective (Prod.ext (hpl.symm.trans hpm) he))

theorem copies_matchingLeft (k : ℕ) {M : Finset (Fin a × Fin b)}
    (hM : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') :
    ∀ e ∈ copies k M, ∀ e' ∈ copies k M, e.1 = e'.1 → e = e' := by
  rintro ⟨p, l⟩ he ⟨q, m⟩ he' hpq
  change p = q at hpq
  subst q
  obtain ⟨hs, h⟩ := mem_copies.mp he
  obtain ⟨hs', h'⟩ := mem_copies.mp he'
  have hlm : (finProdFinEquiv.symm l).2 = (finProdFinEquiv.symm m).2 :=
    congrArg (fun e : Fin a × Fin b => e.2) (hM _ h _ h' rfl)
  exact Prod.ext rfl (finProdFinEquiv.symm.injective (Prod.ext (hs.symm.trans hs') hlm))

theorem copies_matchingRight (k : ℕ) {M : Finset (Fin a × Fin b)}
    (hM : ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') :
    ∀ e ∈ copies k M, ∀ e' ∈ copies k M, e.2 = e'.2 → e = e' := by
  rintro ⟨p, l⟩ he ⟨q, m⟩ he' hlm
  change l = m at hlm
  subst m
  obtain ⟨hs, h⟩ := mem_copies.mp he
  obtain ⟨hs', h'⟩ := mem_copies.mp he'
  refine Prod.ext (finProdFinEquiv.symm.injective ?_) rfl
  exact Prod.ext (hs.trans hs'.symm) (congrArg (fun e : Fin a × Fin b => e.1) (hM _ h _ h' rfl))

end PnpResearch.IncidenceDisjointCopies
