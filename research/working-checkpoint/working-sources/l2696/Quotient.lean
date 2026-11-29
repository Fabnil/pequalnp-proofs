namespace PEqualNP.Outside.L_lib_2696.Quot

open Relation

structure Model {α : Type*} [Fintype α] (edge : α → α → Prop) where
  t : Nat
  index : α → Fin t
  onto : Function.Surjective index
  R : Fin t → Fin t → Prop
  reach : ∀ x y, R (index x) (index y) ↔ ReflTransGen edge x y
  refl : ∀ i, R i i
  trans : ∀ i j k, R i j → R j k → R i k
  antisymm : ∀ i j, R i j → R j i → i = j
  b : Fin t → Nat
  b_eq : ∀ i, b i = (Finset.univ.filter (fun x : α => index x = i)).card
  b_pos : ∀ i, 0 < b i
  sum_b : (∑ i, b i) = Fintype.card α
  cross : ∀ i j, i ≠ j → R i j → (∀ k, R i k → R k j → k = i ∨ k = j) →
    ∃ x y, index x = i ∧ index y = j ∧ edge x y
  insideOut : ∀ x, 1 < b (index x) → ∃ y, x ≠ y ∧ index y = index x ∧ edge x y
  insideIn : ∀ x, 1 < b (index x) → ∃ y, x ≠ y ∧ index y = index x ∧ edge y x

theorem Model.same {α : Type*} [Fintype α] {edge : α → α → Prop} (q : Model edge)
    (x y : α) : q.index x = q.index y ↔ ReflTransGen edge x y ∧ ReflTransGen edge y x := by
  rw [← q.reach x y, ← q.reach y x]
  constructor
  · intro eq
    rw [eq]
    exact ⟨q.refl _, q.refl _⟩
  · exact fun ⟨xy, yx⟩ => q.antisymm _ _ xy yx

private def components {α : Type*} (edge : α → α → Prop) : Setoid α where
  r x y := ReflTransGen edge x y ∧ ReflTransGen edge y x
  iseqv := by
    constructor
    · exact fun _ => ⟨.refl, .refl⟩
    · exact fun h => ⟨h.2, h.1⟩
    · exact fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩

private theorem crossing {α β : Type*} {edge : α → α → Prop} (idx : α → β) {x y : α}
    (path : ReflTransGen edge x y) (diff : idx x ≠ idx y)
    (between : ∀ z, ReflTransGen edge x z → ReflTransGen edge z y →
      idx z = idx x ∨ idx z = idx y) :
    ∃ a b, idx a = idx x ∧ idx b = idx y ∧ edge a b := by
  induction path with
  | refl => exact (diff rfl).elim
  | @tail w y first last ih =>
    rcases between w first (.single last) with left | right
    · exact ⟨w, y, left, rfl, last⟩
    · have diff' : idx x ≠ idx w := fun eq => diff (eq.trans right)
      have between' (z : α) (xz : ReflTransGen edge x z) (zw : ReflTransGen edge z w) :
          idx z = idx x ∨ idx z = idx w :=
        (between z xz (zw.tail last)).imp_right (fun h => h.trans right.symm)
      obtain ⟨a, b, ha, hb, ab⟩ := ih diff' between'
      exact ⟨a, b, ha, hb.trans right, ab⟩

private theorem firstNonloop {α : Type*} {edge : α → α → Prop} {x y : α}
    (path : ReflTransGen edge x y) (diff : x ≠ y) :
    ∃ z, x ≠ z ∧ edge x z ∧ ReflTransGen edge z y := by
  classical
  induction path with
  | refl => exact (diff rfl).elim
  | @tail w y _ last ih =>
    by_cases eq : x = w
    · subst w
      exact ⟨y, diff, last, .refl⟩
    · obtain ⟨z, hz, first, rest⟩ := ih eq
      exact ⟨z, hz, first, rest.tail last⟩

noncomputable def model {α : Type*} [Fintype α] (edge : α → α → Prop) : Model edge := by
  classical
  let Q := Quotient (components edge)
  letI : Fintype Q := Fintype.ofFinite Q
  let t := Fintype.card Q
  let label := Fintype.equivFin Q
  let idx (x : α) : Fin t := label (Quotient.mk (components edge) x)
  have onto : Function.Surjective idx := label.surjective.comp Quotient.mk_surjective
  have same (x y : α) : idx x = idx y ↔ ReflTransGen edge x y ∧ ReflTransGen edge y x :=
    ⟨fun eq => Quotient.exact (label.injective eq),
      fun both => congrArg label (Quotient.sound both)⟩
  let rep (i : Fin t) : α := Classical.choose (onto i)
  have index_rep (i : Fin t) : idx (rep i) = i := Classical.choose_spec (onto i)
  let R (i j : Fin t) := ReflTransGen edge (rep i) (rep j)
  have reach (x y : α) : R (idx x) (idx y) ↔ ReflTransGen edge x y := by
    have hx := (same x (rep (idx x))).mp (index_rep (idx x)).symm
    have hy := (same y (rep (idx y))).mp (index_rep (idx y)).symm
    exact ⟨fun h => hx.1.trans (h.trans hy.2), fun h => hx.2.trans (h.trans hy.1)⟩
  let fiber (i : Fin t) := Finset.univ.filter (fun x : α => idx x = i)
  have memFiber (i : Fin t) (x : α) : x ∈ fiber i ↔ idx x = i := by
    simp [fiber]
  have other (x : α) (large : 1 < (fiber (idx x)).card) : ∃ y, x ≠ y ∧ idx y = idx x := by
    obtain ⟨a, ha, c, hc, ac⟩ := Finset.one_lt_card.mp large
    by_cases eq : x = a
    · exact ⟨c, fun h => ac (eq.symm.trans h), (memFiber _ _).mp hc⟩
    · exact ⟨a, eq, (memFiber _ _).mp ha⟩
  refine
    { t := t, index := idx, onto := onto, R := R, reach := reach
      refl := fun _ => .refl, trans := fun _ _ _ first last => first.trans last
      antisymm := fun i j first last => by
        have eq := (same (rep i) (rep j)).mpr ⟨first,last⟩
        simpa only [index_rep] using eq
      b := fun i => (fiber i).card, b_eq := fun _ => rfl
      b_pos := fun i => Finset.card_pos.mpr ⟨rep i, (memFiber _ _).mpr (index_rep i)⟩
      sum_b := ?_, cross := ?_, insideOut := ?_, insideIn := ?_ }
  · symm
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (f := idx) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _))
  · intro i j diff r interval
    have diff' : idx (rep i) ≠ idx (rep j) := by simpa only [index_rep] using diff
    have between (z : α) (iz : ReflTransGen edge (rep i) z)
        (zj : ReflTransGen edge z (rep j)) : idx z = idx (rep i) ∨ idx z = idx (rep j) := by
      have left : R i (idx z) := by
        simpa only [index_rep] using (reach _ _).mpr iz
      have right : R (idx z) j := by
        simpa only [index_rep] using (reach _ _).mpr zj
      simpa only [index_rep] using interval _ left right
    simpa only [index_rep] using crossing idx r diff' between
  · intro x large
    obtain ⟨y, diff, sameIdx⟩ := other x large
    obtain ⟨xy, yx⟩ := (same x y).mp sameIdx.symm
    obtain ⟨z, xz, first, rest⟩ := firstNonloop xy diff
    exact ⟨z, xz, (same x z).mpr ⟨.single first, rest.trans yx⟩ |>.symm, first⟩
  · intro x large
    obtain ⟨y, diff, sameIdx⟩ := other x large
    obtain ⟨xy, yx⟩ := (same x y).mp sameIdx.symm
    have path : ReflTransGen (Function.swap edge) x y := reflTransGen_swap.mpr yx
    obtain ⟨z, xz, first, rest⟩ := firstNonloop path diff
    have yz : ReflTransGen edge y z := reflTransGen_swap.mp rest
    exact ⟨z, xz, (same x z).mpr ⟨xy.trans yz, .single first⟩ |>.symm, first⟩

theorem boundaryTrans {ι : Type} [Fintype ι] (R : ι → ι → Prop) (refl : ∀ i, R i i)
    (trans : ∀ i j k, R i j → R j k → R i k)
    (antisymm : ∀ i j, R i j → R j i → i = j) {i j : ι} (h : R i j) :
    ReflTransGen (fun a b => (a,b) ∈ Base.boundary R) i j := by
  classical
  let interval (a b : ι) := Finset.univ.filter (fun k => R a k ∧ R k b)
  have memInterval (a b k : ι) : k ∈ interval a b ↔ R a k ∧ R k b := by simp [interval]
  suffices go : ∀ (n : Nat) (a b : ι), (interval a b).card = n → R a b →
      ReflTransGen (fun x y => (x,y) ∈ Base.boundary R) a b by
    exact go _ i j rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b card ab
    by_cases eq : a = b
    · subst b
      exact .refl
    by_cases continuous : ∀ k, R a k → R k b → k = a ∨ k = b
    · exact .single (Base.mem_boundary.mpr ⟨eq, ab, continuous⟩)
    push Not at continuous
    obtain ⟨k, ak, kb, ka, kbn⟩ := continuous
    have leftSub : interval a k ⊆ interval a b := by
      intro x hx
      obtain ⟨ax, xk⟩ := (memInterval a k x).mp hx
      exact (memInterval a b x).mpr ⟨ax, trans _ _ _ xk kb⟩
    have rightSub : interval k b ⊆ interval a b := by
      intro x hx
      obtain ⟨kx, xb⟩ := (memInterval k b x).mp hx
      exact (memInterval a b x).mpr ⟨trans _ _ _ ak kx, xb⟩
    have leftSmaller : (interval a k).card < n := by
      rw [← card]
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset leftSub).mpr
      refine ⟨b, (memInterval a b b).mpr ⟨ab, refl b⟩, ?_⟩
      exact fun hm => kbn (antisymm _ _ kb ((memInterval a k b).mp hm).2)
    have rightSmaller : (interval k b).card < n := by
      rw [← card]
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset rightSub).mpr
      refine ⟨a, (memInterval a b a).mpr ⟨refl a, ab⟩, ?_⟩
      exact fun hm => ka (antisymm _ _ ((memInterval k b a).mp hm).1 ak)
    exact (ih _ leftSmaller a k rfl ak).trans (ih _ rightSmaller k b rfl kb)

end PEqualNP.Outside.L_lib_2696.Quot
