namespace PEqualNP.Outside.L_meta_61144.Spectrum

open Labels Board

def Exact {s : Nat} (W : Finset Triple) : Prop :=
  ∀ i j, inside s i j → ¬ port i j → (W.filter (fun t => t i = j)).card = 1

private theorem nonport {s : Nat} (i : Fin 3) (x : Fin s)
    (good : i ≠ 0 ∨ x.val ≠ 0) : ¬ port i (left x i) := by
  rintro ⟨hi, small⟩
  have hx := good.resolve_left (fun different => different hi)
  simp [left, label, hi, hx] at small

private theorem different {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) (x y : Fin s) : left x ≠ right e y := by
  intro he
  have eq : encode e (Sum.inl x) = encode e (Sum.inr y) := he
  cases encode_injective e ed eq

private theorem fiber {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) (i : Fin 3) (x : Fin s)
    (good : i ≠ 0 ∨ x.val ≠ 0) :
    ((B e).filter (fun t => t i = left x i)) = {left x, right e (e i x)} := by
  have right_eq : right e (e i x) i = left x i := by
    have same := (cross i x x).mpr ⟨rfl, good⟩
    simpa only [left, right, Equiv.symm_apply_apply] using same.symm
  have left_mem : left x ∈ B e := Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have right_mem : right e (e i x) ∈ B e := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ (e i x)))
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hr
    · exact Finset.mem_filter.mpr ⟨left_mem, rfl⟩
    · rw [Finset.mem_singleton.mp hr]
      exact Finset.mem_filter.mpr ⟨right_mem, right_eq⟩
  · rw [degree hs e ed i (left x i) (label_inside false i x), ite_eq_right (nonport i x good)]
    simp [different e ed x (e i x)]

private theorem rule_of_exact {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {W : Finset Triple} (sub : W ⊆ B e)
    (exactW : Exact (s := s) W) (i : Fin 3) (x : Fin s) (good : i ≠ 0 ∨ x.val ≠ 0) :
    left x ∈ W ↔ right e (e i x) ∉ W := by
  have right_eq : right e (e i x) i = left x i := by
    have same := (cross i x x).mpr ⟨rfl, good⟩
    simpa only [left, right, Equiv.symm_apply_apply] using same.symm
  have one := exactW i (left x i) (label_inside false i x) (nonport i x good)
  obtain ⟨w0, only⟩ := Finset.card_eq_one.mp one
  constructor
  · intro left_in right_in
    have hleft : left x ∈ W.filter (fun t => t i = left x i) :=
      Finset.mem_filter.mpr ⟨left_in, rfl⟩
    have hright : right e (e i x) ∈ W.filter (fun t => t i = left x i) :=
      Finset.mem_filter.mpr ⟨right_in, right_eq⟩
    rw [only] at hleft hright
    exact different e ed x (e i x)
      ((Finset.mem_singleton.mp hleft).trans (Finset.mem_singleton.mp hright).symm)
  · intro right_out
    have mem : w0 ∈ W.filter (fun t => t i = left x i) := by simp [only]
    have w_in := (Finset.mem_filter.mp mem).1
    have b_in : w0 ∈ (B e).filter (fun t => t i = left x i) :=
      Finset.mem_filter.mpr ⟨sub w_in, (Finset.mem_filter.mp mem).2⟩
    rw [fiber hs e ed i x good] at b_in
    rcases Finset.mem_insert.mp b_in with hleft | hright
    · simpa only [hleft] using w_in
    · have same : w0 = right e (e i x) := Finset.mem_singleton.mp hright
      exact (right_out (same ▸ w_in)).elim

private theorem eq_of_card_and_off_point {A : Type*} [DecidableEq A] (S T : Finset A)
    (x : A) (card : S.card = T.card) (off : ∀ y ≠ x, y ∈ S ↔ y ∈ T) : S = T := by
  by_cases hx : x ∈ S
  · symm
    refine Finset.eq_of_subset_of_card_le ?_ card.le
    intro y hy
    by_cases same : y = x
    · simpa only [same] using hx
    · exact (off y same).mpr hy
  · refine Finset.eq_of_subset_of_card_le ?_ card.symm.le
    intro y hy
    have different : y ≠ x := fun same => hx (same ▸ hy)
    exact (off y different).mp hy

private theorem all_rules {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {W : Finset Triple} (sub : W ⊆ B e)
    (exactW : Exact (s := s) W) : ∀ (i : Fin 3) (x : Fin s),
    left x ∈ W ↔ right e (e i x) ∉ W := by
  classical
  let L : Finset (Fin s) := Finset.univ.filter (fun x => left x ∈ W)
  let R : Finset (Fin s) := Finset.univ.filter (fun y => right e y ∉ W)
  let moved (i : Fin 3) : Finset (Fin s) := Finset.univ.filter (fun x => right e (e i x) ∉ W)
  have count (i : Fin 3) : (moved i).card = R.card := by
    have map_eq : (moved i).map (e i).toEmbedding = R := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        simpa [moved, R] using hx
      · intro hy
        refine Finset.mem_map.mpr ⟨(e i).symm y, ?_, (e i).apply_symm_apply y⟩
        simpa [moved, R] using hy
    rw [← map_eq, Finset.card_map]
  have eq_one : L = moved 1 := by
    ext x
    simpa [L, moved] using rule_of_exact hs e ed sub exactW 1 x (Or.inl (by decide))
  let z : Fin s := ⟨0, hs⟩
  have eq_zero : L = moved 0 := by
    apply eq_of_card_and_off_point _ _ z
    · rw [eq_one, count, count]
    · intro x hx
      have nz : x.val ≠ 0 := fun hh => hx (Fin.ext hh)
      simpa [L, moved] using rule_of_exact hs e ed sub exactW 0 x (Or.inr nz)
  intro i x
  by_cases i0 : i = 0
  · subst i
    have membership : x ∈ L ↔ x ∈ moved 0 := by rw [eq_zero]
    simpa [L, moved] using membership
  · exact rule_of_exact hs e ed sub exactW i x (Or.inl i0)

theorem exact_iff {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {G : SimpleGraph (Fin s ⊕ Fin s)}
    (conn : G.Preconnected) (adj : ∀ u v, G.Adj u v ↔ Component.Colored e u v)
    (W : Finset Triple) (sub : W ⊆ B e) :
    Exact (s := s) W ↔ W = P (s := s) ∨ W = Q e := by
  constructor
  · intro exactW
    have rules := all_rules hs e ed sub exactW
    let on (u : Fin s ⊕ Fin s) : Prop :=
      Sum.elim (fun x => left x ∈ W) (fun y => right e y ∉ W) u
    have agree_edge (u v : Fin s ⊕ Fin s) (h : G.Adj u v) : on u ↔ on v := by
      rcases (adj u v).mp h with ⟨x, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact rules i x
      · exact (rules i x).symm
    have agree (u v : Fin s ⊕ Fin s) : on u ↔ on v := by
      obtain ⟨path⟩ := conn u v
      induction path with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (agree_edge _ _ h).trans ih
    let z : Fin s := ⟨0, hs⟩
    by_cases take_left : left z ∈ W
    · have left_all (x : Fin s) : left x ∈ W := (agree (.inl z) (.inl x)).mp take_left
      have right_none (y : Fin s) : right e y ∉ W := (agree (.inl z) (.inr y)).mp take_left
      refine Or.inl (Finset.Subset.antisymm ?_ ?_)
      · intro t ht
        rcases Finset.mem_union.mp (sub ht) with hp | hq
        · exact hp
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
          exact (right_none y ht).elim
      · intro t ht
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
        exact left_all x
    · have left_none (x : Fin s) : left x ∉ W := fun hx =>
        take_left ((agree (.inl z) (.inl x)).mpr hx)
      have right_all (y : Fin s) : right e y ∈ W := by
        by_contra none
        exact take_left ((agree (.inl z) (.inr y)).mpr none)
      refine Or.inr (Finset.Subset.antisymm ?_ ?_)
      · intro t ht
        rcases Finset.mem_union.mp (sub ht) with hp | hq
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
          exact (left_none x ht).elim
        · exact hq
      · intro t ht
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
        exact right_all y
  · rintro (rfl | rfl) i j inside_j nonport_j
    · simpa [nonport_j] using left_degree hs i j inside_j
    · simpa [nonport_j] using right_degree hs e i j inside_j

theorem exact_iff_raw {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {G : SimpleGraph (Fin s ⊕ Fin s)}
    (conn : G.Preconnected) (adj : ∀ u v, G.Adj u v ↔ Component.Colored e u v)
    (W : Finset Triple) (sub : W ⊆ B e) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (∀ (i : Fin 3) (j : Nat), (if i = 0 then j < s+1 else j < s) → ¬ (i = 0 ∧ j < 2) →
      (W.filter (fun t => t i = j)).card = 1) ↔ W = P (s := s) ∨ W = Q e := by
  rw [← exact_iff hs e ed conn adj W sub]
  constructor
  · intro raw i j inside_j nonport_j
    have hInside : @ite Prop (i = 0) (Classical.propDecidable _) (j < s+1) (j < s) := by
      by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using inside_j
    convert raw i j hInside nonport_j using 1 <;> congr
  · intro wrapped i j inside_j nonport_j
    have hInside : Labels.inside s i j := by
      by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using inside_j
    convert wrapped i j hInside nonport_j using 1 <;> congr

end PEqualNP.Outside.L_meta_61144.Spectrum
