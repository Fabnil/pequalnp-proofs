import Mathlib

/-!
# Exact one-third independent sets in dense 3-colourable graphs

The construction replaces each vertex by three colour positions, each consisting of
`k` twins. A full independent transversal gives a colouring of the original graph.
The twin count can be set so that the high-degree promises used by the KT17 Desk
child hold without access to a colouring.
-/

namespace HighDegreeListIndependentSet

abbrev Vertex (m k : ℕ) := Fin m × Fin 3 × Fin k

def Proper {α : Type*} (Adj : α → α → Prop) (c : α → Fin 3) : Prop :=
  ∀ x y, Adj x y → c x ≠ c y

def BlownAdj {m k : ℕ} (Adj : Fin m → Fin m → Prop) (x y : Vertex m k) : Prop :=
  (x.1 = y.1 ∧ x.2.1 ≠ y.2.1) ∨ (Adj x.1 y.1 ∧ x.2.1 = y.2.1)

instance {m k : ℕ} {Adj : Fin m → Fin m → Prop} [DecidableRel Adj] :
    DecidableRel (@BlownAdj m k Adj) := by
  intro x y
  unfold BlownAdj
  infer_instance

def Independent {α : Type*} (Adj : α → α → Prop) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ Adj x y

theorem blown_irrefl {m k : ℕ} {Adj : Fin m → Fin m → Prop}
    (h : ∀ v, ¬ Adj v v) (x : Vertex m k) : ¬ BlownAdj Adj x x := by
  simp [BlownAdj, h]

theorem blown_symm {m k : ℕ} {Adj : Fin m → Fin m → Prop}
    (h : ∀ v w, Adj v w ↔ Adj w v) (x y : Vertex m k) :
    BlownAdj Adj x y ↔ BlownAdj Adj y x := by
  have flip (u v : Vertex m k) (huv : BlownAdj Adj u v) : BlownAdj Adj v u := by
    rcases huv with ⟨heq, hne⟩ | ⟨hedge, heq⟩
    · exact Or.inl ⟨heq.symm, Ne.symm hne⟩
    · exact Or.inr ⟨(h _ _).mp hedge, heq.symm⟩
  exact ⟨flip x y, flip y x⟩

/-- The construction is 3-colourable whenever the source graph is. -/
theorem blown_proper {m k : ℕ} {Adj : Fin m → Fin m → Prop}
    {c : Fin m → Fin 3} (hc : Proper Adj c) :
    Proper (@BlownAdj m k Adj) (fun x => x.2.1 + c x.1) := by
  intro x y hxy heq
  change x.2.1 + c x.1 = y.2.1 + c y.1 at heq
  rcases hxy with ⟨hv, hne⟩ | ⟨hedge, hk⟩
  · rw [hv] at heq
    exact hne (add_right_cancel heq)
  · rw [hk] at heq
    exact hc x.1 y.1 hedge (add_left_cancel heq)

private theorem same_colour {m k : ℕ} {Adj : Fin m → Fin m → Prop}
    {S : Finset (Vertex m k)} (hS : Independent (BlownAdj Adj) S)
    {x y : Vertex m k} (hx : x ∈ S) (hy : y ∈ S) (h : x.1 = y.1) :
    x.2.1 = y.2.1 := by
  by_contra hne
  exact hS x hx y hy (Or.inl ⟨h, hne⟩)

/-- An independent set uses at most one colour position over each source vertex. -/
theorem card_le_support_mul {m k : ℕ} {Adj : Fin m → Fin m → Prop}
    {S : Finset (Vertex m k)} (hS : Independent (BlownAdj Adj) S) :
    S.card ≤ (S.image Prod.fst).card * k := by
  let T := (S.image Prod.fst).product (Finset.univ : Finset (Fin k))
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun x : Vertex m k => (x.1, x.2.2))
    · intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hx, Finset.mem_univ _⟩
    · intro x hx y hy hxy
      have hv := congrArg Prod.fst hxy
      have ht := congrArg Prod.snd hxy
      exact Prod.ext hv (Prod.ext (same_colour hS hx hy hv) ht)
  simpa [T] using hcard

/-- At size `m * k`, every source vertex has a selected colour and all selected
    colours are compatible. -/
theorem proper_of_large_independent {m k : ℕ} {Adj : Fin m → Fin m → Prop}
    {S : Finset (Vertex m k)} (hk : 0 < k) (hS : Independent (BlownAdj Adj) S)
    (hcard : m * k ≤ S.card) : ∃ c : Fin m → Fin 3, Proper Adj c := by
  have hs : ∀ v : Fin m, ∃ x ∈ S, x.1 = v := by
    intro v
    by_contra hv
    have hsub : S.image Prod.fst ⊆ Finset.univ.erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      obtain ⟨x, hx, hfst⟩ := Finset.mem_image.mp hw
      exact hv ⟨x, hx, hfst.trans h⟩
    have hcap : (S.image Prod.fst).card ≤ m - 1 := by
      simpa [Finset.card_erase_of_mem (Finset.mem_univ v)] using
        Finset.card_le_card hsub
    have hlt : (S.image Prod.fst).card < m :=
      lt_of_le_of_lt hcap (by have := v.isLt; omega)
    exact (Nat.not_lt_of_ge hcard)
      (lt_of_le_of_lt (card_le_support_mul hS) (Nat.mul_lt_mul_of_pos_right hlt hk))
  choose w hw hfst using hs
  refine ⟨fun v => (w v).2.1, ?_⟩
  intro x y hedge heq
  apply hS (w x) (hw x) (w y) (hw y)
  exact Or.inr ⟨by rwa [hfst x, hfst y], heq⟩

theorem large_independent_of_proper {m k : ℕ} {Adj : Fin m → Fin m → Prop}
    {c : Fin m → Fin 3} (hc : Proper Adj c) :
    ∃ S : Finset (Vertex m k), Independent (BlownAdj Adj) S ∧ S.card = m * k := by
  let f : (Fin m × Fin k) ↪ Vertex m k :=
    ⟨fun x => (x.1, c x.1, x.2), fun _ _ h => Prod.ext (congrArg (fun y : Vertex m k => y.1) h)
      (congrArg (fun y : Vertex m k => y.2.2) h)⟩
  refine ⟨Finset.univ.map f, ?_, by simp [Fintype.card_prod]⟩
  intro x hx y hy hedge
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hy
  rcases hedge with ⟨heq, hne⟩ | ⟨hedge, heq⟩
  · exact hne (congrArg c heq)
  · exact hc u.1 v.1 hedge heq

theorem card_vertices (m k : ℕ) : Fintype.card (Vertex m k) = 3 * (m * k) := by
  simp only [Vertex, Fintype.card_prod, Fintype.card_fin]
  ac_rfl

theorem third_independent_iff_colourable {m k : ℕ} {Adj : Fin m → Fin m → Prop}
    (hk : 0 < k) :
    (∃ S : Finset (Vertex m k), Independent (BlownAdj Adj) S ∧
      Fintype.card (Vertex m k) ≤ 3 * S.card) ↔
    ∃ c : Fin m → Fin 3, Proper Adj c := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    rw [card_vertices] at hcard
    exact proper_of_large_independent hk hS (by omega)
  · rintro ⟨c, hc⟩
    obtain ⟨S, hS, hcard⟩ := large_independent_of_proper (k := k) hc
    exact ⟨S, hS, by rw [card_vertices, hcard]⟩

/-- The two other colour positions over the same source vertex already give
    degree at least `2 * k`. -/
theorem degree_ge {m k : ℕ} (Adj : Fin m → Fin m → Prop) [DecidableRel Adj]
    (x : Vertex m k) :
    2 * k ≤ (Finset.univ.filter fun y => BlownAdj Adj x y).card := by
  classical
  let T := ((Finset.univ : Finset (Fin 3)).erase x.2.1).product
    (Finset.univ : Finset (Fin k))
  have hT : T.card = 2 * k := by
    simp [T, Finset.card_erase_of_mem (Finset.mem_univ x.2.1)]
  rw [← hT]
  apply Finset.card_le_card_of_injOn (fun y : Fin 3 × Fin k => (x.1, y.1, y.2))
  · intro y hy
    have hne := (Finset.mem_erase.mp (Finset.mem_product.mp hy).1).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, Ne.symm hne⟩⟩
  · intro y _ z _ h
    exact congrArg Prod.snd h

def twins (m : ℕ) : ℕ := (3 * m)^2

theorem card_twinned_vertices (m : ℕ) :
    Fintype.card (Vertex m (twins m)) = (3 * m)^3 := by
  rw [card_vertices]
  simp only [twins, pow_succ]
  ac_rfl

set_option exponentiation.threshold 2048 in
/-- The two numerical promises in the KT17 Desk child hold with the selected
    set equal to the whole blown-up vertex set. -/
theorem kt17_numerical_promises {m : ℕ} (hm : 0 < m) :
    let k := twins m
    let N := Fintype.card (Vertex m k)
    0 < k ∧ N^599 ≤ (2*k)^1000 ∧ N^198 < N^500 := by
  have hbase : 1 < 3 * m := by omega
  have hk : 0 < twins m := by
    exact pow_pos (by omega) _
  have hN : 1 < (3*m)^3 := by
    nlinarith [pow_le_pow_left' (show 2 ≤ 3*m by omega) 3]
  refine ⟨hk, ?_, ?_⟩
  · rw [card_twinned_vertices]
    calc
      ((3*m)^3)^599 = (3*m)^(3*599) := (pow_mul _ _ _).symm
      _ ≤ (3*m)^(2*1000) := Nat.pow_le_pow_right (by omega) (by decide)
      _ = (twins m)^1000 := by simp only [twins, pow_mul]
      _ ≤ (2*twins m)^1000 := pow_le_pow_left' (by omega) _
  · rw [card_twinned_vertices]
    exact Nat.pow_lt_pow_right hN (by decide)

def order (m k : ℕ) : ℕ := m * (3 * k)

def numbered (m k : ℕ) : Fin (order m k) ≃ Vertex m k :=
  ((Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finProdFinEquiv).symm

theorem order_eq_card (m k : ℕ) : order m k = Fintype.card (Vertex m k) := by
  simp [order, Vertex, Fintype.card_prod]

def matrix {m : ℕ} (k : ℕ) (Adj : Fin m → Fin m → Prop) [DecidableRel Adj] :
    Fin (order m k * order m k) → Bool :=
  fun z =>
    let ij := finProdFinEquiv.symm z
    decide (BlownAdj Adj (numbered m k ij.1) (numbered m k ij.2))

theorem matrix_lookup {m k : ℕ} (Adj : Fin m → Fin m → Prop) [DecidableRel Adj]
    (i j : Fin (order m k)) :
    (List.ofFn (matrix k Adj)).getD (i.val * order m k + j.val) false =
      decide (BlownAdj Adj (numbered m k i) (numbered m k j)) := by
  let z := finProdFinEquiv (i, j)
  have hindex : z.val = i.val * order m k + j.val := by
    change j.val + order m k * i.val = _
    ac_rfl
  have hbound : z.val < (List.ofFn (matrix k Adj)).length := by
    simp
  rw [← hindex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbound]
  simp only [Option.getD_some, List.getElem_ofFn]
  change matrix k Adj z = _
  simp [matrix, z]

theorem matrix_loop_free {m k : ℕ} {Adj : Fin m → Fin m → Prop} [DecidableRel Adj]
    (h : ∀ v, ¬ Adj v v) (i : ℕ) (hi : i < order m k) :
    (List.ofFn (matrix k Adj)).getD (i * order m k + i) false = false := by
  rw [matrix_lookup Adj ⟨i, hi⟩ ⟨i, hi⟩]
  exact decide_eq_false (blown_irrefl h _)

theorem matrix_symmetric {m k : ℕ} {Adj : Fin m → Fin m → Prop} [DecidableRel Adj]
    (h : ∀ v w, Adj v w ↔ Adj w v) (i j : ℕ) (hi : i < order m k) (hj : j < order m k) :
    (List.ofFn (matrix k Adj)).getD (i * order m k + j) false =
      (List.ofFn (matrix k Adj)).getD (j * order m k + i) false := by
  rw [matrix_lookup Adj ⟨i, hi⟩ ⟨j, hj⟩, matrix_lookup Adj ⟨j, hj⟩ ⟨i, hi⟩]
  exact decide_eq_decide.mpr (blown_symm h _ _)

theorem matrix_colourable {m k : ℕ} {Adj : Fin m → Fin m → Prop} [DecidableRel Adj]
    {c : Fin m → Fin 3} (hc : Proper Adj c) :
    ∃ d : ℕ → Fin 3, ∀ i j : ℕ, i < order m k → j < order m k →
      (List.ofFn (matrix k Adj)).getD (i * order m k + j) false = true → d i ≠ d j := by
  let d' := fun x : Vertex m k => x.2.1 + c x.1
  refine ⟨fun i => if hi : i < order m k then d' (numbered m k ⟨i, hi⟩) else 0, ?_⟩
  intro i j hi hj hedge
  simp only [dite_eq_left hi, dite_eq_left hj]
  rw [matrix_lookup Adj ⟨i, hi⟩ ⟨j, hj⟩] at hedge
  exact blown_proper hc _ _ (of_decide_eq_true hedge)

theorem matrix_degree_ge {m k : ℕ} (Adj : Fin m → Fin m → Prop) [DecidableRel Adj]
    (i : Fin (order m k)) :
    2 * k ≤ (Finset.univ.filter fun j : Fin (order m k) =>
      (List.ofFn (matrix k Adj)).getD (i.val * order m k + j.val) false = true).card := by
  let e := numbered m k
  have hcard :
      (Finset.univ.filter fun j : Fin (order m k) =>
        (List.ofFn (matrix k Adj)).getD (i.val * order m k + j.val) false = true).card =
      (Finset.univ.filter fun y => BlownAdj Adj (e i) y).card := by
    apply Finset.card_bij (fun j _ => e j)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, matrix_lookup,
        decide_eq_true_eq] at hj ⊢
      exact hj
    · intro j _ j' _ h
      exact e.injective h
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, matrix_lookup,
        decide_eq_true_eq] at hy ⊢
      simpa [e] using hy
  rw [hcard]
  exact degree_ge Adj (e i)

/-- Decoding works on every sufficiently large independent set, including sets
    returned by an algorithm whose promises do not hold on the input. -/
theorem colourable_of_matrix_third {m k : ℕ} {Adj : Fin m → Fin m → Prop} [DecidableRel Adj]
    (hk : 0 < k) {S : Finset (Fin (order m k))}
    (hS : ∀ i ∈ S, ∀ j ∈ S,
      (List.ofFn (matrix k Adj)).getD (i.val * order m k + j.val) false = false)
    (hcard : order m k ≤ 3 * S.card) :
    ∃ c : Fin m → Fin 3, Proper Adj c := by
  let e := numbered m k
  apply (third_independent_iff_colourable hk).mp
  refine ⟨S.map e.toEmbedding, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    have h := hS i hi j hj
    rw [matrix_lookup] at h
    exact of_decide_eq_false h
  · rwa [Finset.card_map, ← order_eq_card]

theorem empty_colourable (Adj : Fin 0 → Fin 0 → Prop) :
    ∃ c : Fin 0 → Fin 3, Proper Adj c := by
  exact ⟨Fin.elim0, fun i => i.elim0⟩

set_option exponentiation.threshold 2048 in
/-- At the chosen twin count, the whole vertex set satisfies both Desk
    inequalities with the actual row-major Boolean adjacency encoding. -/
theorem matrix_kt17_promises {m : ℕ} (hm : 0 < m)
    (Adj : Fin m → Fin m → Prop) [DecidableRel Adj] :
    let k := twins m
    let N := order m k
    0 < k ∧ N^198 < (Finset.univ : Finset (Fin N)).card^500 ∧
      ∀ i : Fin N, N^599 ≤ (Finset.univ.filter fun j : Fin N =>
        (List.ofFn (matrix k Adj)).getD (i.val * N + j.val) false = true).card^1000 := by
  obtain ⟨hk, hdeg, hsize⟩ := kt17_numerical_promises hm
  refine ⟨hk, ?_, ?_⟩
  · simpa only [Finset.card_univ, Fintype.card_fin, order_eq_card] using hsize
  · intro i
    exact le_trans (by simpa only [order_eq_card] using hdeg)
      (Nat.pow_le_pow_left (matrix_degree_ge Adj i) _)

end HighDegreeListIndependentSet
