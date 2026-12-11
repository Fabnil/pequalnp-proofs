import Mathlib

namespace IndexedRowGluing

private theorem permutationWithTwoImages {I : Type*} [DecidableEq I]
    {u v a b : I} (huv : u ≠ v) (hab : a ≠ b) :
    ∃ e : I ≃ I, e u = a ∧ e v = b := by
  let p := Equiv.swap u a
  let q := Equiv.swap (p v) b
  have hpu : p u = a := Equiv.swap_apply_left u a
  have hpv : p v ≠ a := fun h => huv ((p.injective (h.trans hpu.symm)).symm)
  refine ⟨p.trans q, ?_, ?_⟩
  · change q (p u) = a
    rw [hpu]
    exact Equiv.swap_apply_of_ne_of_ne hpv.symm hab
  · exact Equiv.swap_apply_left (p v) b

/-- The edge catalogue contains one row 10, one row 01, and all remaining rows 00. -/
def edgeRow {n : ℕ} (i : Fin (n + 2)) : Bool × Bool :=
  (decide (i = 0), decide (i = 1))

def MatchesEdge {n : ℕ} (u v : Fin (n + 2) → Bool) : Prop :=
  ∃ e : Fin (n + 2) ≃ Fin (n + 2), ∀ i, (u i, v i) = edgeRow (e i)

theorem matchesEdge_iff {n : ℕ} (u v : Fin (n + 2) → Bool) :
    MatchesEdge u v ↔
      ∃ i j : Fin (n + 2), i ≠ j ∧
        (∀ k, u k = decide (k = i)) ∧ (∀ k, v k = decide (k = j)) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by
    intro h
    have h' := congrArg Fin.val h
    simp at h'
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.symm 0, e.symm 1, fun h => h01 ?_, ?_, ?_⟩
    · simpa using congrArg e h
    · intro k
      have h := congrArg Prod.fst (he k)
      simpa only [edgeRow, ← e.eq_symm_apply] using h
    · intro k
      have h := congrArg Prod.snd (he k)
      simpa only [edgeRow, ← e.eq_symm_apply] using h
  · rintro ⟨i, j, hij, hu, hv⟩
    obtain ⟨e, hi, hj⟩ := permutationWithTwoImages hij h01
    refine ⟨e, fun k => ?_⟩
    have hik : e k = 0 ↔ k = i := by rw [← hi]; exact e.injective.eq_iff
    have hjk : e k = 1 ↔ k = j := by rw [← hj]; exact e.injective.eq_iff
    simp only [edgeRow, hik, hjk, hu k, hv k]

/-- A common row table can be restricted to one prescribed labelled catalogue per edge. -/
def EdgeGluing {V : Type*} (n : ℕ) (adj : V → V → Prop) : Prop :=
  ∃ table : V → Fin (n + 2) → Bool, ∀ u v, adj u v → MatchesEdge (table u) (table v)

theorem edgeGluing_iff_coloring {V : Type*} (n : ℕ) (adj : V → V → Prop) :
    EdgeGluing n adj ↔
      ∃ color : V → Fin (n + 2), ∀ u v, adj u v → color u ≠ color v := by
  classical
  constructor
  · rintro ⟨table, htable⟩
    let color (u : V) : Fin (n + 2) :=
      if h : ∃ i, table u i = true then Classical.choose h else 0
    have hColor (u : V) (i : Fin (n + 2))
        (hu : ∀ k, table u k = decide (k = i)) : color u = i := by
      have h : ∃ k, table u k = true := ⟨i, by simp [hu]⟩
      rw [show color u = Classical.choose h by simp [color, h]]
      simpa only [hu, decide_eq_true_eq] using Classical.choose_spec h
    refine ⟨color, fun u v huv => ?_⟩
    obtain ⟨i, j, hij, hi, hj⟩ := (matchesEdge_iff _ _).mp (htable u v huv)
    rw [hColor u i hi, hColor v j hj]
    exact hij
  · rintro ⟨color, hcolor⟩
    refine ⟨fun v i => decide (i = color v), fun u v h => ?_⟩
    exact (matchesEdge_iff _ _).mpr ⟨color u, color v, hcolor u v h, fun _ => rfl, fun _ => rfl⟩

/-- The three documented rows are distinct, so fixing an edge's common rows
    determines the labelled permutation. -/
theorem threeRowMatching_unique (u v : Fin 3 → Bool) (e f : Fin 3 ≃ Fin 3)
    (he : ∀ i, (u i, v i) = edgeRow (n := 1) (e i))
    (hf : ∀ i, (u i, v i) = edgeRow (n := 1) (f i)) : e = f := by
  have hinj : ∀ i j : Fin 3, edgeRow (n := 1) i = edgeRow (n := 1) j → i = j := by
    decide
  apply Equiv.ext
  intro i
  exact hinj (e i) (f i) ((he i).symm.trans (hf i))

/-- All pairwise overlap counts of the edge bags of K₄ agree, but the bags do
    not have a common three-row table. -/
theorem completeFourHasNoThreeRowGluing :
    ¬ EdgeGluing 1 (fun (u v : Fin 4) => u ≠ v) := by
  intro h
  obtain ⟨color, hcolor⟩ := (edgeGluing_iff_coloring 1 _).mp h
  have hinj : Function.Injective color := by
    intro u v huv
    by_contra hne
    exact hcolor u v hne huv
  have hcard := Fintype.card_le_of_injective color hinj
  norm_num at hcard

/-- With two rows, equal constant columns give no constraint on the swap bits.
    Equal-weight nonconstant columns give one parity equation. -/
def PairCompatible (u v : Bool → Bool) (s t : Bool) : Prop :=
  (u false = u true ↔ v false = v true) ∧
    (if u false = u true then u false = v false
      else Bool.xor s t = Bool.xor (u false) (v false))

private theorem checkTwoColumns :
    ∀ a b c d s t : Bool,
      (∀ i : Bool, (if Bool.xor i s then b else a) = (if Bool.xor i t then d else c)) ↔
        (a = b ↔ c = d) ∧ (if a = b then a = c else Bool.xor s t = Bool.xor a c) := by
  decide

theorem pairCompatible_iff (u v : Bool → Bool) (s t : Bool) :
    (∀ i : Bool, u (Bool.xor i s) = v (Bool.xor i t)) ↔
      PairCompatible u v s t := by
  have hu (i : Bool) : (if i then u true else u false) = u i := by cases i <;> rfl
  have hv (i : Bool) : (if i then v true else v false) = v i := by cases i <;> rfl
  simpa only [hu, hv, PairCompatible] using checkTwoColumns (u false) (u true) (v false) (v true) s t

/-- A swap vector is a labelled matching of the bag catalogues to a common
    two-row table, even when some bags have two identical rows. -/
theorem twoRowGluing_iff {Bag V : Type*} (owns : Bag → V → Prop)
    (table : Bag → V → Bool → Bool) (swap : Bag → Bool) :
    (∃ common : V → Bool → Bool,
      ∀ b v, owns b v → ∀ i, common v i = table b v (Bool.xor i (swap b))) ↔
      ∀ b c v, owns b v → owns c v → PairCompatible (table b v) (table c v) (swap b) (swap c) := by
  classical
  constructor
  · rintro ⟨common, h⟩ b c v hb hc
    apply (pairCompatible_iff _ _ _ _).mp
    intro i
    exact (h b v hb i).symm.trans (h c v hc i)
  · intro h
    let common (v : V) (i : Bool) :=
      if h : ∃ b, owns b v then table (Classical.choose h) v (Bool.xor i (swap (Classical.choose h)))
      else false
    refine ⟨common, fun b v hb i => ?_⟩
    have hBag : ∃ c, owns c v := ⟨b, hb⟩
    rw [show common v i =
      table (Classical.choose hBag) v (Bool.xor i (swap (Classical.choose hBag))) by
      simp [common, hBag]]
    exact (pairCompatible_iff _ _ _ _).mpr (h _ b v (Classical.choose_spec hBag) hb) i

end IndexedRowGluing
