namespace PEqualNP.Outside.L_lib_2696.Backward

open Finset Base
noncomputable section
open Classical

private abbrev Slot {t : ℕ} (b : Fin t → ℕ) := Σ i, Fin (b i)
private def load (k : ℕ) : ℕ := if k = 1 then 1 else 2

private theorem inside_load {k : ℕ} : inside k = k * load k := by
  by_cases h : k = 1 <;> simp [inside, load, h, Nat.mul_succ]

private theorem capacity {k D q : ℕ} (hk : 0 < k) (h : inside k + q ≤ D*k) :
    load k ≤ D ∧ q ≤ k*(D-load k) := by
  rw [inside_load, Nat.mul_comm D] at h
  have le : load k ≤ D := Nat.le_of_mul_le_mul_left (by omega) hk
  have add : k * load k + k * (D - load k) = k * D := by
    rw [← Nat.mul_add, Nat.add_sub_of_le le]
  exact ⟨le, by omega⟩

private abbrev Ticket {t : ℕ} (b : Fin t → ℕ) (C : Fin t → ℕ) :=
  Σ i, Fin (b i) × Fin (C i)

private def location {t : ℕ} {b C : Fin t → ℕ} (a : Ticket b C) : Slot b :=
  ⟨a.1, a.2.1⟩

private def fibEquiv {α β : Type} (S : Finset α) (w : α → β) (i : β) :
    {x : ↥S // w x.val = i} ≃ ↥(S.filter (fun x => w x = i)) where
  toFun x := ⟨x.val.val, mem_filter.mpr ⟨x.val.property, x.property⟩⟩
  invFun x := ⟨⟨x.val, (mem_filter.mp x.property).1⟩, (mem_filter.mp x.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def allocation {α : Type} {t : ℕ} {b C : Fin t → ℕ}
    (S : Finset α) (w : α → Fin t)
    (h : ∀ i, (S.filter (fun x => w x = i)).card ≤ b i * C i) :
    ↥S ↪ Ticket b C := by
  let p (i : Fin t) : {x : ↥S // w x.val = i} ↪ Fin (b i) × Fin (C i) := by
    let A := {x : ↥S // w x.val = i}
    have hcard : Fintype.card A ≤ b i * C i := by
      rw [Fintype.card_congr (fibEquiv S w i), Fintype.card_coe]
      convert h i using 2; apply filter_congr_decidable
    exact ⟨fun x => finProdFinEquiv.symm (Fin.castLE hcard (Fintype.equivFin A x)),
      fun _ _ he => (Fintype.equivFin A).injective (Fin.castLE_injective hcard
        (finProdFinEquiv.symm.injective he))⟩
  refine ⟨fun x => ⟨w x.val, p (w x.val) ⟨x, rfl⟩⟩, ?_⟩
  let split : ↥S → Σ i, {x : ↥S // w x.val = i} :=
    fun x => ⟨w x.val, ⟨x, rfl⟩⟩
  let pack : (Σ i, {x : ↥S // w x.val = i}) → Ticket b C := fun a => ⟨a.1, p a.1 a.2⟩
  change Function.Injective (pack ∘ split)
  apply Function.Injective.comp _ (fun x y eq => congrArg (fun a => a.2.val) eq)
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have hi : i = j := congrArg Sigma.fst eq
  subst j
  exact congrArg (Sigma.mk i) ((p i).injective (eq_of_heq (Sigma.mk.inj_iff.mp eq).2))

private theorem allocation_class {α : Type} {t : ℕ} {b C : Fin t → ℕ}
    (S : Finset α) (w : α → Fin t)
    (h : ∀ i, (S.filter (fun x => w x = i)).card ≤ b i * C i) (x : ↥S) :
    (location (allocation S w h x)).1 = w x.val := rfl

private def ticketEquiv {t : ℕ} {b C : Fin t → ℕ} (x : Slot b) :
    {a : Ticket b C // location a = x} ≃ Fin (C x.1) where
  toFun a := Fin.cast (congrArg C (congrArg Sigma.fst a.property)) a.val.2.2
  invFun a := ⟨⟨x.1,x.2,a⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨i,a,c⟩, hc⟩
    obtain ⟨j,u⟩ := x
    have eq : i = j := congrArg Sigma.fst hc
    subst j
    have he : a = u := eq_of_heq (Sigma.mk.inj_iff.mp hc).2
    subst u
    rfl
  right_inv := by intro a; apply Fin.ext; rfl

private theorem allocation_bound {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (a : ↥S ↪ Ticket b C) (x : Slot b) :
    ((univ : Finset ↥S).filter (fun h => location (a h) = x)).card ≤ C x.1 := by
  let A := ↥((univ : Finset ↥S).filter (fun h => location (a h) = x))
  let f : A → {q : Ticket b C // location q = x} := fun h =>
    ⟨a h.val, (mem_filter.mp h.property).2⟩
  have hi : Function.Injective f := fun _ _ eq => Subtype.ext (a.injective (congrArg Subtype.val eq))
  have hb := Fintype.card_le_of_injective f hi
  rw [Fintype.card_congr (ticketEquiv x), Fintype.card_fin] at hb
  change Fintype.card A ≤ C x.1 at hb
  rw [Fintype.card_coe] at hb
  exact hb

private def cycleNext {t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i) (x : Slot b) :
    Slot b :=
  ⟨x.1, ⟨(x.2.val+1) % b x.1, Nat.mod_lt _ (hb x.1)⟩⟩

private theorem cycle_injective {t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i) :
    Function.Injective (cycleNext hb) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ hc
  have he : i = j := congrArg Sigma.fst hc
  subst j
  apply congrArg (Sigma.mk i)
  apply Fin.ext
  have eq : (a.val + 1) % b i = (c.val + 1) % b i :=
    congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hc).2)
  have undo (v : Fin (b i)) : ((v.val + 1) % b i + (b i - 1)) % b i = v.val := by
    rw [Nat.mod_add_mod, show v.val + 1 + (b i-1) = v.val + b i by have := hb i; omega]
    simp [Nat.mod_eq_of_lt v.isLt]
  exact (undo a).symm.trans ((congrArg (fun k : ℕ => (k + (b i-1)) % b i) eq).trans (undo c))


private abbrev dim {t : ℕ} (b : Fin t → ℕ) := Fintype.card (Slot b ⊕ Slot b)

private def leftAt {t : ℕ} {b : Fin t → ℕ} (x : Slot b) : Fin (dim b) :=
  Fintype.equivFin (Slot b ⊕ Slot b) (Sum.inl x)
private def rightAt {t : ℕ} {b : Fin t → ℕ} (x : Slot b) : Fin (dim b) :=
  Fintype.equivFin (Slot b ⊕ Slot b) (Sum.inr x)

private theorem leftAt_inj {t : ℕ} {b : Fin t → ℕ} :
    Function.Injective (leftAt (b := b)) := fun _ _ h =>
  Sum.inl.inj ((Fintype.equivFin (Slot b ⊕ Slot b)).injective h)

private theorem rightAt_inj {t : ℕ} {b : Fin t → ℕ} :
    Function.Injective (rightAt (b := b)) := fun _ _ h =>
  Sum.inr.inj ((Fintype.equivFin (Slot b ⊕ Slot b)).injective h)

private theorem left_right {t : ℕ} {b : Fin t → ℕ} (x y : Slot b) :
    leftAt x ≠ rightAt y := fun h =>
  Sum.inl_ne_inr ((Fintype.equivFin (Slot b ⊕ Slot b)).injective h)

private theorem cover_vertices {t : ℕ} {b : Fin t → ℕ} (v : Fin (dim b)) :
    (∃ x : Slot b, leftAt x = v) ∨ (∃ x : Slot b, rightAt x = v) := by
  let e := Fintype.equivFin (Slot b ⊕ Slot b)
  rcases hc : e.symm v with x | y
  · exact Or.inl ⟨x, (congrArg e hc).symm.trans (e.apply_symm_apply v)⟩
  · exact Or.inr ⟨y, (congrArg e hc).symm.trans (e.apply_symm_apply v)⟩

private def pairAt {t : ℕ} {b : Fin t → ℕ} (x y : Slot b) :
    Fin (dim b) × Fin (dim b) := (leftAt x, rightAt y)

private def cycleDomain {t : ℕ} (b : Fin t → ℕ) : Finset (Slot b) :=
  univ.filter (fun x => b x.1 ≠ 1)

private theorem cycleDomain_card {t : ℕ} (b : Fin t → ℕ) :
    (cycleDomain b).card ≤ univ.sum (fun i => if b i = 1 then 0 else b i) := by
  let A := ↥(cycleDomain b)
  let f (a : A) : Σ i : Fin t, Fin (if b i = 1 then 0 else b i) :=
    ⟨a.val.1, Fin.cast (ite_eq_right ((mem_filter.mp a.property).2)).symm a.val.2⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ eq
    have h : i = j := congrArg Sigma.fst eq
    subst j
    apply Subtype.ext
    apply congrArg (Sigma.mk i)
    apply Fin.ext
    have he := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
    exact congrArg (fun z : Fin (if b i = 1 then 0 else b i) => z.val) he
  have hc := Fintype.card_le_of_injective f inj
  change Fintype.card ↥(cycleDomain b) ≤ _ at hc
  rw [Fintype.card_coe, Fintype.card_sigma] at hc
  simpa only [Fintype.card_fin] using hc

private def diag {t : ℕ} (b : Fin t → ℕ) : Finset (Fin (dim b) × Fin (dim b)) :=
  univ.image (fun x : Slot b => pairAt x x)

private def ring {t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i) :
    Finset (Fin (dim b) × Fin (dim b)) :=
  (cycleDomain b).image (fun x => pairAt x (cycleNext hb x))

private def cross {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (al ar : ↥S ↪ Ticket b C) : Finset (Fin (dim b) × Fin (dim b)) :=
  univ.image (fun h => pairAt (location (al h)) (location (ar h)))

private def graph {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) :
    Finset (Fin (dim b) × Fin (dim b)) := (diag b ∪ ring hb) ∪ cross al ar

private theorem dim_eq {t : ℕ} (b : Fin t → ℕ) : dim b = 2 * univ.sum b := by
  simp [Fintype.card_sum, Fintype.card_sigma, two_mul]

private theorem graph_card {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) :
    (graph hb al ar).card ≤ univ.sum (fun i => inside (b i)) + S.card := by
  have hd : (diag b).card ≤ univ.sum b := by
    unfold diag
    apply card_image_le.trans
    simp [Fintype.card_sigma]
  have hr : (ring hb).card ≤ univ.sum (fun i => if b i = 1 then 0 else b i) := by
    exact card_image_le.trans (cycleDomain_card b)
  have hc : (cross al ar).card ≤ S.card := by
    apply card_image_le.trans
    simp
  unfold graph
  have h := card_union_le (diag b ∪ ring hb) (cross al ar)
  have h' := card_union_le (diag b) (ring hb)
  simp only [inside, sum_add_distrib]
  change _ ≤ univ.sum b + _ + _
  omega

private theorem graph_cases {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) {z : Fin (dim b) × Fin (dim b)}
    (hz : z ∈ graph hb al ar) :
    ∃ x y : Slot b, z = pairAt x y ∧
      (x.1 = y.1 ∨ ∃ h : ↥S, x = location (al h) ∧ y = location (ar h)) := by
  rcases mem_union.mp hz with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨x, _, rfl⟩ := mem_image.mp h
      exact ⟨x,x,rfl,Or.inl rfl⟩
    · obtain ⟨x, _, rfl⟩ := mem_image.mp h
      exact ⟨x,cycleNext hb x,rfl,Or.inl rfl⟩
  · obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact ⟨_,_,rfl,Or.inr ⟨x,rfl,rfl⟩⟩

private theorem pair_filter {α : Type} {t : ℕ} {b : Fin t → ℕ} (S : Finset α)
    (f g : α → Slot b) (x : Slot b) :
    (((S.image (fun a => pairAt (f a) (g a))).filter
      (fun e => e.1 = leftAt x ∨ e.2 = leftAt x)).card ≤ (S.filter (fun a => f a = x)).card) ∧
    (((S.image (fun a => pairAt (f a) (g a))).filter
      (fun e => e.1 = rightAt x ∨ e.2 = rightAt x)).card ≤ (S.filter (fun a => g a = x)).card) := by
  constructor
  · rw [filter_image]
    apply card_image_le.trans (card_le_card ?_)
    intro a ha
    obtain ⟨ha, eq⟩ := mem_filter.mp ha
    rcases eq with eq | eq
    · exact mem_filter.mpr ⟨ha, leftAt_inj eq⟩
    · exact False.elim (left_right x (g a) eq.symm)
  · rw [filter_image]
    apply card_image_le.trans (card_le_card ?_)
    intro a ha
    obtain ⟨ha, eq⟩ := mem_filter.mp ha
    rcases eq with eq | eq
    · exact False.elim (left_right (f a) x eq)
    · exact mem_filter.mpr ⟨ha, rightAt_inj eq⟩

private theorem filter_unique {α β : Type} [DecidableEq β] (S : Finset α)
    (f : α → β) (hf : Function.Injective f) (v : β) :
    (S.filter (fun a => f a = v)).card ≤ 1 :=
  card_le_one.mpr (fun _ ha _ hb => hf ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))

private theorem ring_bound {t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i) (x : Slot b) :
    ((cycleDomain b).filter (fun a => a = x)).card ≤ load (b x.1)-1 ∧
    ((cycleDomain b).filter (fun a => cycleNext hb a = x)).card ≤ load (b x.1)-1 := by
  by_cases hi : b x.1 = 1
  · have hl : (cycleDomain b).filter (fun a => a = x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hm,rfl⟩ := mem_filter.mp ha
      exact (mem_filter.mp hm).2 hi
    have hr : (cycleDomain b).filter (fun a => cycleNext hb a = x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hm,hc⟩ := mem_filter.mp ha
      exact (mem_filter.mp hm).2 ((congrArg (fun y : Slot b => b y.1) hc).trans hi)
    simp [hl, hr, load, hi]
  · simpa [load, hi] using
      And.intro (filter_unique (cycleDomain b) id (fun _ _ h => h) x)
        (filter_unique (cycleDomain b) (cycleNext hb) (cycle_injective hb) x)

private theorem graph_degree {α : Type} {t D : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C)
    (budget : ∀ i, load (b i) + C i ≤ D) (v : Fin (dim b)) :
    ((graph hb al ar).filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ D := by
  have sums (v : Fin (dim b)) :
      ((graph hb al ar).filter (fun e => e.1 = v ∨ e.2 = v)).card ≤
        ((diag b).filter (fun e => e.1 = v ∨ e.2 = v)).card +
        ((ring hb).filter (fun e => e.1 = v ∨ e.2 = v)).card +
        ((cross al ar).filter (fun e => e.1 = v ∨ e.2 = v)).card := by
    rw [graph, filter_union, filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  rcases cover_vertices (b := b) v with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · have hd := (pair_filter univ id id x).1.trans (filter_unique univ id (fun _ _ h => h) x)
    have hr := (pair_filter (cycleDomain b) id (cycleNext hb) x).1.trans (ring_bound hb x).1
    have hc := (pair_filter univ (fun h => location (al h)) (fun h => location (ar h)) x).1.trans
      (allocation_bound al x)
    have final := (sums (leftAt x)).trans (Nat.add_le_add (Nat.add_le_add hd hr) hc)
    have hpos : 1 ≤ load (b x.1) := by unfold load; split <;> omega
    exact final.trans (by have := budget x.1; omega)
  · have hd := (pair_filter univ id id x).2.trans (filter_unique univ id (fun _ _ h => h) x)
    have hr := (pair_filter (cycleDomain b) id (cycleNext hb) x).2.trans (ring_bound hb x).2
    have hc := (pair_filter univ (fun h => location (al h)) (fun h => location (ar h)) x).2.trans
      (allocation_bound ar x)
    have final := (sums (rightAt x)).trans (Nat.add_le_add (Nat.add_le_add hd hr) hc)
    have hpos : 1 ≤ load (b x.1) := by unfold load; split <;> omega
    exact final.trans (by have := budget x.1; omega)


private def rootSlot {t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i) (i : Fin t) : Slot b :=
  ⟨i, ⟨0,hb i⟩⟩

private def port {n t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i)
    (p : Fin n → Fin t) (flip : Finset (Fin n)) (i : Fin n) : Fin (dim b) :=
  if i ∈ flip then leftAt (rootSlot hb (p i)) else rightAt (rootSlot hb (p i))

private theorem port_inj {n t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i)
    {p : Fin n → Fin t} (hp : Function.Injective p) (flip : Finset (Fin n)) :
    Function.Injective (port hb p flip) := by
  intro i j h
  by_cases hi : i ∈ flip <;> by_cases hj : j ∈ flip <;> simp only [port, hi, hj, ↓reduceIte] at h
  · exact hp (congrArg Sigma.fst (leftAt_inj h))
  · exact False.elim (left_right _ _ h)
  · exact False.elim (left_right _ _ h.symm)
  · exact hp (congrArg Sigma.fst (rightAt_inj h))

private def mkBits {t : ℕ} {b : Fin t → ℕ} (T : Finset (Fin t)) (x : Slot b) : Bool :=
  decide (x.1 ∈ T)

private theorem pattern_eq {n t : ℕ} {b : Fin t → ℕ} (hb : ∀ i, 0 < b i)
    (p : Fin n → Fin t) (flip : Finset (Fin n)) (T : Finset (Fin t)) :
    coverPattern (port hb p flip) (Match.choices leftAt rightAt (mkBits (b := b) T)) =
      idealPattern p flip T := by
  ext i
  rw [mem_coverPattern, mem_idealPattern]
  by_cases hf : i ∈ flip
  · simp [port, hf, Match.left_mem leftAt_inj left_right, mkBits, rootSlot]
  · simp [port, hf, Match.right_mem rightAt_inj left_right, mkBits, rootSlot]

private theorem constant_cycle {k : ℕ} (hk : 0 < k) (p : Fin k → Bool)
    (step : ∀ (j : Fin k), p j = false →
      p ⟨(j.val+1)%k, Nat.mod_lt _ hk⟩ = false) :
    ∀ j, p j = p ⟨0,hk⟩ := by
  let idx (a : ℕ) : Fin k := ⟨a % k, Nat.mod_lt _ hk⟩
  have atVal (j : Fin k) : idx j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have atZero : idx 0 = ⟨0,hk⟩ := Fin.ext (Nat.zero_mod k)
  have atPeriod : idx k = ⟨0,hk⟩ := Fin.ext (Nat.mod_self k)
  have forward (a c : ℕ) (ha : p (idx a) = false) : p (idx (a+c)) = false := by
    induction c with
    | zero => simpa using ha
    | succ c ih =>
      have he : idx (a+(c+1)) = ⟨((idx (a+c)).val+1)%k, Nat.mod_lt _ hk⟩ := by
        apply Fin.ext
        simp [idx, Nat.add_assoc, Nat.mod_add_mod]
      exact he ▸ step (idx (a+c)) ih
  intro j
  by_cases hz : p ⟨0,hk⟩ = false
  · have h := forward 0 j.val (atZero.symm ▸ hz)
    simpa [atVal, hz] using h
  · cases hj : p j with
    | true => cases he : p ⟨0,hk⟩ <;> simp_all
    | false =>
      have h := forward j.val (k - j.val) (atVal j |>.symm ▸ hj)
      rw [Nat.add_sub_of_le j.isLt.le, atPeriod] at h
      exact (hz h).elim

private theorem diag_mem {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) (x : Slot b) :
    pairAt x x ∈ graph hb al ar :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))

private theorem ring_mem {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) (x : Slot b) (hx : b x.1 ≠ 1) :
    pairAt x (cycleNext hb x) ∈ graph hb al ar :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)))

private theorem cross_mem {α : Type} {t : ℕ} {b C : Fin t → ℕ} {S : Finset α}
    (hb : ∀ i, 0 < b i) (al ar : ↥S ↪ Ticket b C) (h : ↥S) :
    pairAt (location (al h)) (location (ar h)) ∈ graph hb al ar :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

private theorem covered_iff {t : ℕ} {b C : Fin t → ℕ} {R : Fin t → Fin t → Prop}
    (hb : ∀ i, 0 < b i)
    (al ar : ↥(boundary R) ↪ Ticket b C)
    (alClass : ∀ h, (location (al h)).1 = h.val.1)
    (arClass : ∀ h, (location (ar h)).1 = h.val.2)
    (refl : ∀ i, R i i) (trans : ∀ i j k, R i j → R j k → R i k)
    (antisymm : ∀ i j, R i j → R j i → i = j) (bits : Slot b → Bool) :
    cover (graph hb al ar) (Match.choices leftAt rightAt bits) ↔
      ∃ T, ideal R T ∧ bits = mkBits T := by
  let E := graph hb al ar
  constructor
  · intro h
    have edge (x y : Slot b) (hh : pairAt x y ∈ E) :
        bits y = true → bits x = true := by
      intro hy
      rcases h (pairAt x y) hh with hl | hr
      · exact (Match.left_mem leftAt_inj left_right x bits).mp hl
      · exact Bool.noConfusion (((Match.right_mem rightAt_inj left_right y bits).mp hr).symm.trans hy)
    have uniform (x : Slot b) : bits x = bits (rootSlot hb x.1) := by
      rcases x with ⟨i,j⟩
      by_cases hi : b i = 1
      · have eq : j = (⟨0,hb i⟩ : Fin (b i)) := Fin.ext (by have := j.isLt; simp at *; omega)
        subst j
        rfl
      · apply constant_cycle (hb i) (fun j => bits ⟨i,j⟩) _ j
        intro j hfalse
        let x : Slot b := ⟨i,j⟩
        change bits (cycleNext hb x) = false
        cases he : bits (cycleNext hb x)
        · rfl
        · exact Bool.noConfusion (hfalse.symm.trans (edge x _ (ring_mem hb al ar x hi) he))
    let T : Finset (Fin t) := univ.filter (fun i => bits (rootSlot hb i) = true)
    have mT (i : Fin t) : i ∈ T ↔ bits (rootSlot hb i) = true := by simp [T]
    refine ⟨T, ?_, ?_⟩
    · intro i j hij hj
      have path := Quot.boundaryTrans R refl trans antisymm hij
      clear hij
      induction path using Relation.ReflTransGen.head_induction_on with
      | refl => exact hj
      | @head i k eh _ ih =>
        let v : ↥(boundary R) := ⟨(i,k),eh⟩
        have step := edge _ _ (cross_mem hb al ar v)
        have hl := uniform (location (al v))
        have hr := uniform (location (ar v))
        rw [alClass v] at hl
        rw [arClass v] at hr
        exact (mT i).mpr (hl.symm.trans (step (hr.trans ((mT k).mp ih))))
    · funext x
      rw [uniform x]
      cases he : bits (rootSlot hb x.1)
      · have hn : x.1 ∉ T := fun h => Bool.noConfusion (he.symm.trans ((mT x.1).mp h))
        simp [mkBits, hn]
      · simp [mkBits, (mT x.1).mpr he]
  · rintro ⟨T, hT, rfl⟩ z hz
    obtain ⟨x,y,rfl,hxy⟩ := graph_cases hb al ar hz
    by_cases hy : y.1 ∈ T
    · left
      apply (Match.left_mem leftAt_inj left_right x (mkBits T)).mpr
      have hx : x.1 ∈ T := by
        rcases hxy with he | ⟨w,rfl,rfl⟩
        · simpa [he] using hy
        · rw [alClass w]
          rw [arClass w] at hy
          exact hT _ _ (mem_boundary.mp w.property).2.1 hy
      simp [mkBits, hx]
    · right
      exact (Match.right_mem rightAt_inj left_right y (mkBits T)).mpr (by simp [mkBits, hy])

private theorem graph_count {n t : ℕ} {b C : Fin t → ℕ} {R : Fin t → Fin t → Prop}
    (p : Fin n → Fin t) (flip : Finset (Fin n)) (hb : ∀ i, 0 < b i)
    (al ar : ↥(boundary R) ↪ Ticket b C)
    (alClass : ∀ h, (location (al h)).1 = h.val.1)
    (arClass : ∀ h, (location (ar h)).1 = h.val.2)
    (refl : ∀ i, R i i) (trans : ∀ i j k, R i j → R j k → R i k)
    (antisymm : ∀ i j, R i j → R j i → i = j) (X : Finset (Fin n)) :
    coverCount (graph hb al ar) (port hb p flip) X = idealCount R p flip X := by
  let E := graph hb al ar
  let make (T : Finset (Fin t)) := Match.choices leftAt rightAt (mkBits (b := b) T)
  have closes (bits : Slot b → Bool) := covered_iff hb al ar alClass arClass refl trans antisymm bits
  have allCover : cover E (make univ) := (closes _).mpr ⟨univ, fun _ _ _ _ => mem_univ _, rfl⟩
  have allCard : (make univ).card ≤ Fintype.card (Slot b) :=
    (Match.card_choices leftAt_inj rightAt_inj left_right _).le
  have mn {Y : Finset (Fin (dim b))} :=
    Match.minimum_iff_choices leftAt rightAt leftAt_inj rightAt_inj left_right
      (diag_mem hb al ar) allCover allCard (C := Y)
  have make_inj : Function.Injective make := by
    intro T U eq
    ext i
    have h (V : Finset (Fin t)) : leftAt (rootSlot hb i) ∈ make V ↔ i ∈ V := by
      rw [show make V = Match.choices leftAt rightAt (mkBits V) from rfl,
        Match.left_mem leftAt_inj left_right]
      change decide (i ∈ V) = true ↔ i ∈ V
      exact ⟨of_decide_eq_true, decide_eq_true⟩
    rw [← h T, eq, h U]
  let targets : Finset (Finset (Fin (dim b))) :=
    univ.filter (fun Y => cover E Y ∧ coverPattern (port hb p flip) Y = X ∧
      ∀ V, cover E V → Y.card ≤ V.card)
  let sources : Finset (Finset (Fin t)) :=
    univ.filter (fun T => ideal R T ∧ idealPattern p flip T = X)
  have same : targets = sources.image make := by
    ext Y
    simp only [targets, sources, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hY, hPat, hMin⟩
      obtain ⟨_, bits, rfl⟩ := mn.mp ⟨hY,hMin⟩
      obtain ⟨T,hT,rfl⟩ := (closes bits).mp hY
      exact ⟨T, ⟨hT, (pattern_eq hb p flip T).symm.trans hPat⟩, rfl⟩
    · rintro ⟨T, ⟨hT,hPat⟩, rfl⟩
      have hCov : cover E (make T) := (closes _).mpr ⟨T,hT,rfl⟩
      exact ⟨hCov, (pattern_eq hb p flip T).trans hPat, (mn.mpr ⟨hCov, _, rfl⟩).2⟩
  change targets.card = sources.card
  rw [same, card_image_of_injective _ make_inj]

theorem backward {n D k e : ℕ} {m : Finset (Fin n) → ℕ} :
    PosetData n D k e m → Host n D k e m := by
  rintro ⟨t,R,p,flip,b,refl,trans,antisymm,hp,_,hb,hk,he,hbudget,hm⟩
  let H := boundary R
  let C (i : Fin t) := D - load (b i)
  have leftCap (i : Fin t) : (H.filter (fun z => z.1 = i)).card ≤ b i * C i :=
    (capacity (hb i) (hbudget i).1).2
  have rightCap (i : Fin t) : (H.filter (fun z => z.2 = i)).card ≤ b i * C i :=
    (capacity (hb i) (hbudget i).2).2
  have budget (i : Fin t) : load (b i) + C i ≤ D :=
    (Nat.add_sub_of_le (capacity (hb i) (hbudget i).1).1).le
  let al := allocation H Prod.fst leftCap
  let ar := allocation H Prod.snd rightCap
  let sh : Finset (Fin (dim b)) := univ.image (leftAt (b := b))
  refine ⟨dim b, graph hb al ar, sh, port hb p flip, ?_, ?_, ?_, ?_, port_inj hb hp flip, ?_⟩
  · simpa only [dim_eq] using hk
  · exact (graph_card hb al ar).trans he
  · intro z hz
    obtain ⟨x,y,rfl,_⟩ := graph_cases hb al ar hz
    refine ⟨mem_image_of_mem _ (mem_univ x), ?_⟩
    intro hy
    obtain ⟨x,_,hy⟩ := mem_image.mp hy
    exact left_right x y hy
  · exact graph_degree hb al ar budget
  · intro X
    exact (graph_count p flip hb al ar (allocation_class H Prod.fst leftCap)
      (allocation_class H Prod.snd rightCap) refl trans antisymm X).trans (hm X)

end
end PEqualNP.Outside.L_lib_2696.Backward
