import DegreeLocalBase

namespace PEqualNP.ResolutionCover

open Classical
open PEqualNP.Outside.L_meta_61142_aux

variable {n m : Nat} (E : Fin m → Fin 3 → Fin n)

def degreeFiber (W : Finset (Fin 3 → Nat)) (i : Fin 3) (j : Nat) : Finset (Fin 3 → Nat) :=
  W.filter (fun t => t i = j)

theorem mem_degreeFiber {W : Finset (Fin 3 → Nat)} {i : Fin 3} {j : Nat} {t : Fin 3 → Nat} :
    t ∈ degreeFiber W i j ↔ t ∈ W ∧ t i = j := Finset.mem_filter

def suffixHit (S : Finset (Fin m)) (i : Fin 3) (r : Fin m) : Prop :=
  ∃ u ∈ S, r ≤ u ∧ E u i = E r i

def laterHit (S : Finset (Fin m)) (i : Fin 3) (r : Fin m) : Prop :=
  ∃ u ∈ S, r < u ∧ E u i = E r i

theorem suffixHit_step (S : Finset (Fin m)) (i : Fin 3) (r : Fin m) :
    suffixHit E S i r ↔ r ∈ S ∨ laterHit E S i r := by
  constructor
  · rintro ⟨u,mem,order,same⟩
    rcases lt_or_eq_of_le order with lt | rfl
    · exact Or.inr ⟨u,mem,lt,same⟩
    · exact Or.inl mem
  · rintro (here | ⟨u,mem,order,same⟩)
    · exact ⟨r,here,le_rfl,rfl⟩
    · exact ⟨u,mem,order.le,same⟩

theorem degree_link_false (S : Finset (Fin m)) (i : Fin 3) (r : Fin m) :
    linkF n m E i r false ∈ liftF n m E S ↔ suffixHit E S i r := by
  rw [mem_lift_link_iff,eq_comm,decide_eq_false_iff_not,not_not]
  rfl

theorem degree_link_true (S : Finset (Fin m)) (i : Fin 3) (r : Fin m) :
    linkF n m E i r true ∈ liftF n m E S ↔ ¬ suffixHit E S i r := by
  rw [mem_lift_link_iff,eq_comm,decide_eq_true_eq]
  rfl

theorem degree_link_agree (i : Fin 3) (r : Fin m) (b : Bool) {S T : Finset (Fin m)}
    (agree : ∀ u, E u i = E r i → (u ∈ S ↔ u ∈ T)) :
    linkF n m E i r b ∈ liftF n m E S ↔ linkF n m E i r b ∈ liftF n m E T := by
  have same : suffixHit E S i r ↔ suffixHit E T i r :=
    ⟨fun ⟨u,mem,order,e⟩ => ⟨u,(agree u e).mp mem,order,e⟩,
      fun ⟨u,mem,order,e⟩ => ⟨u,(agree u e).mpr mem,order,e⟩⟩
  cases b
  · exact (degree_link_false E S i r).trans (same.trans (degree_link_false E T i r).symm)
  · exact (degree_link_true E S i r).trans (not_congr same |>.trans (degree_link_true E T i r).symm)

private theorem fiber_as_filter (S : Finset (Fin m)) (i : Fin 3) (j : Nat)
    (rows : Finset (Fin 3 → Nat)) (shape : ∀ t, t ∈ degreeFiber (BF n m E) i j ↔ t ∈ rows) :
    degreeFiber (liftF n m E S) i j = rows.filter (fun t => t ∈ liftF n m E S) := by
  ext t
  rw [mem_degreeFiber,Finset.mem_filter]
  constructor
  · rintro ⟨mem,coord⟩
    exact ⟨(shape t).mp (mem_degreeFiber.mpr ⟨(lift_subset_and_ext n m E S).1 mem,coord⟩),mem⟩
  · rintro ⟨mem,selected⟩
    exact ⟨selected,(mem_degreeFiber.mp ((shape t).mpr mem)).2⟩

private theorem two_filtered {α : Type} [DecidableEq α] (a b : α) (distinct : a ≠ b)
    (p : α → Prop) [DecidablePred p] :
    (({a,b} : Finset α).filter p).card = (if p a then 1 else 0)+(if p b then 1 else 0) := by
  by_cases ha : p a <;> by_cases hb : p b <;>
    simp [Finset.filter_insert,Finset.filter_singleton,ha,hb,distinct]

private theorem three_filtered {α : Type} [DecidableEq α] (a b c : α)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (p : α → Prop) [DecidablePred p] :
    (({a,b,c} : Finset α).filter p).card =
      (if p a then 1 else 0)+(if p b then 1 else 0)+(if p c then 1 else 0) := by
  by_cases ha : p a <;> by_cases hb : p b <;> by_cases hc : p c <;>
    simp [Finset.filter_insert,Finset.filter_singleton,ha,hb,hc,ab,ac,bc]

theorem degree_count_low (S : Finset (Fin m)) (i : Fin 3) (j : Fin n) :
    (degreeFiber (liftF n m E S) i j.val).card = if ∃ u ∈ S, E u i = j then 1 else 0 := by
  have sub : degreeFiber (liftF n m E S) i j.val ⊆ degreeFiber (BF n m E) i j.val := by
    intro t ht
    have hit := mem_degreeFiber.mp ht
    exact mem_degreeFiber.mpr ⟨(lift_subset_and_ext n m E S).1 hit.1,hit.2⟩
  have bound := (Finset.card_le_card sub).trans (BF_deg n m E i j.val)
  rw [ite_eq_left j.isLt] at bound
  have hit : 0 < (degreeFiber (liftF n m E S) i j.val).card ↔ ∃ u ∈ S, E u i = j := by
    rw [Finset.card_pos]
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨r,prev,rfl⟩ := (BF_filter_lt_n n m E j.isLt t).mp (sub ht)
      have label : E r i = j := Fin.ext ((prev_eq_lt_n_iff n m E i r j.isLt).mp prev).1
      obtain ⟨u,mem,_,same⟩ := (degree_link_false E S i r).mp (mem_degreeFiber.mp ht).1
      exact ⟨u,mem,same.trans label⟩
    · rintro ⟨u,mem,label⟩
      obtain ⟨r,prev,first⟩ := exists_min_index n m E i j ⟨u,label⟩
      have same : E r i = j := Fin.ext ((prev_eq_lt_n_iff n m E i r j.isLt).mp prev).1
      let t := linkF n m E i r false
      have coord := ((BF_filter_lt_n n m E j.isLt t).mpr ⟨r,prev,rfl⟩)
      exact ⟨t,mem_degreeFiber.mpr ⟨(degree_link_false E S i r).mpr
        ⟨u,mem,first u label,label.trans same.symm⟩,(mem_degreeFiber.mp coord).2⟩⟩
  by_cases yes : ∃ u ∈ S, E u i = j
  · rw [ite_eq_left yes]
    exact le_antisymm bound (hit.mpr yes)
  · rw [ite_eq_right yes]
    exact Nat.eq_zero_of_not_pos (fun pos => yes (hit.mp pos))

/-- This formula also covers the last row in a fiber, for which the later hit is false. -/
theorem degree_count_middle (S : Finset (Fin m)) (i : Fin 3) (r : Fin m) :
    (degreeFiber (liftF n m E S) i (n+r.val)).card =
      1 + (if r ∈ S ∧ laterHit E S i r then 1 else 0) := by
  let head := extF n m r
  let stay := linkF n m E i r true
  have head_ne_stay : head ≠ stay := ext_ne_link n m E r r i true
  have selected := (lift_subset_and_ext n m E S).2 r
  have staying := degree_link_true E S i r
  by_cases hasLater : ∃ u : Fin m, r < u ∧ E u i = E r i
  · obtain ⟨u,prev,tail⟩ := exists_succ_index n m E i r hasLater
    let advance := linkF n m E i u false
    have head_ne_advance : head ≠ advance := ext_ne_link n m E r u i false
    have stay_ne_advance : stay ≠ advance := fun eq =>
      (Ne.symm Bool.false_ne_true) (link_inj n m E eq).2.2
    have advancing : advance ∈ liftF n m E S ↔ laterHit E S i r := by
      unfold advance laterHit
      rw [degree_link_false]
      exact ⟨fun ⟨a,mem,ha,ea⟩ => ⟨a,mem,(tail a).mpr ⟨ha,ea⟩⟩,
        fun ⟨a,mem,ha,ea⟩ => ⟨a,mem,(tail a).mp ⟨ha,ea⟩⟩⟩
    have shape (t : Fin 3 → Nat) : t ∈ degreeFiber (BF n m E) i (n+r.val) ↔
        t ∈ ({head,stay,advance} : Finset (Fin 3 → Nat)) := by
      change t ∈ (BF n m E).filter (fun z => z i = n+r.val) ↔ _
      rw [BF_filter_mid n m E r t]
      have third : (∃ q, prevF n m E i q = n+r.val ∧ t = linkF n m E i q false) ↔ t = advance := by
        constructor
        · rintro ⟨q,hq,eq⟩
          simpa [advance,prev_unique_succ n m E i hq prev] using eq
        · exact fun eq => ⟨u,prev,eq⟩
      rw [third]
      simp only [Finset.mem_insert,Finset.mem_singleton,head,stay]
    rw [fiber_as_filter E S i (n+r.val) _ shape,
      three_filtered _ _ _ head_ne_stay head_ne_advance stay_ne_advance]
    change ((if head ∈ liftF n m E S then 1 else 0)+(if stay ∈ liftF n m E S then 1 else 0))+
      (if advance ∈ liftF n m E S then 1 else 0) = _
    simp only [show head ∈ liftF n m E S ↔ r ∈ S from selected,
      show stay ∈ liftF n m E S ↔ ¬ suffixHit E S i r from staying,advancing,suffixHit_step]
    by_cases here : r ∈ S <;> by_cases later : laterHit E S i r <;> simp [here,later]
  · have never : ¬ laterHit E S i r := fun ⟨u,_,lt,e⟩ => hasLater ⟨u,lt,e⟩
    have noPrev (q : Fin m) (prev : prevF n m E i q = n+r.val) : False := by
      have h := (prev_eq_n_plus_iff n m E i q r).mp prev
      exact hasLater ⟨q,h.1,h.2.1.symm⟩
    have shape (t : Fin 3 → Nat) : t ∈ degreeFiber (BF n m E) i (n+r.val) ↔
        t ∈ ({head,stay} : Finset (Fin 3 → Nat)) := by
      change t ∈ (BF n m E).filter (fun z => z i = n+r.val) ↔ _
      rw [BF_filter_mid n m E r t]
      have no : ¬ ∃ q, prevF n m E i q = n+r.val ∧ t = linkF n m E i q false :=
        fun ⟨q,hq,_⟩ => noPrev q hq
      simp [no,head,stay]
    rw [fiber_as_filter E S i (n+r.val) _ shape,two_filtered _ _ head_ne_stay]
    simp only [show head ∈ liftF n m E S ↔ r ∈ S from selected,
      show stay ∈ liftF n m E S ↔ ¬ suffixHit E S i r from staying,suffixHit_step]
    by_cases here : r ∈ S <;> simp [here,never]

theorem degree_count_high (S : Finset (Fin m)) (i : Fin 3) {j : Nat}
    (lo : n+m ≤ j) (hi : j < n+3*m) : (degreeFiber (liftF n m E S) i j).card = 1 := by
  obtain ⟨h,r,_,atLabel⟩ := BF_filter_high n m E (i := i) lo hi
  let off := linkF n m E h r false
  let on := linkF n m E h r true
  have distinct : off ≠ on := fun eq => Bool.false_ne_true (link_inj n m E eq).2.2
  have shape (t : Fin 3 → Nat) : t ∈ degreeFiber (BF n m E) i j ↔
      t ∈ ({off,on} : Finset (Fin 3 → Nat)) := by
    simpa only [degreeFiber,Finset.mem_insert,Finset.mem_singleton,off,on] using atLabel t
  rw [fiber_as_filter E S i j _ shape,two_filtered _ _ distinct]
  simp only [show off ∈ liftF n m E S ↔ suffixHit E S h r from degree_link_false E S h r,
    show on ∈ liftF n m E S ↔ ¬ suffixHit E S h r from degree_link_true E S h r]
  by_cases hit : suffixHit E S h r <;> simp [hit]

theorem degree_count_outside (S : Finset (Fin m)) (i : Fin 3) {j : Nat}
    (outside : n+3*m ≤ j) : (degreeFiber (liftF n m E S) i j).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨mem,coord⟩ := mem_degreeFiber.mp ht
  have inside := BF_bound n m E t ((lift_subset_and_ext n m E S).1 mem) i
  exact (Nat.not_lt_of_ge outside) (coord ▸ inside)

/-- All the flags of a lifted vertex use just one original fiber, unless it has no rows. -/
theorem degree_fiber_support (i : Fin 3) (j : Nat) :
    degreeFiber (BF n m E) i j = ∅ ∨
      ∃ (h : Fin 3) (a : Fin n), ∀ t ∈ degreeFiber (BF n m E) i j,
        ∀ S T : Finset (Fin m), (∀ u, E u h = a → (u ∈ S ↔ u ∈ T)) →
          (t ∈ liftF n m E S ↔ t ∈ liftF n m E T) := by
  by_cases low : j < n
  · refine Or.inr ⟨i,⟨j,low⟩,?_⟩
    intro t ht S T agree
    obtain ⟨r,prev,rfl⟩ := (BF_filter_lt_n n m E low t).mp ht
    have label : E r i = ⟨j,low⟩ := Fin.ext ((prev_eq_lt_n_iff n m E i r low).mp prev).1
    exact degree_link_agree E i r false (fun u hu => agree u (hu.trans label))
  by_cases mid : j < n+m
  · let r : Fin m := ⟨j-n,by omega⟩
    have label : j = n+r.val := by dsimp [r]; omega
    rw [label]
    refine Or.inr ⟨i,E r i,?_⟩
    intro t ht S T agree
    rcases (BF_filter_mid n m E r t).mp ht with rfl | rfl | ⟨u,prev,rfl⟩
    · exact ((lift_subset_and_ext n m E S).2 r).trans
        ((agree r rfl).trans ((lift_subset_and_ext n m E T).2 r).symm)
    · exact degree_link_agree E i r true agree
    · have same := ((prev_eq_n_plus_iff n m E i u r).mp prev).2.1.symm
      exact degree_link_agree E i u false (fun v hv => agree v (hv.trans same))
  by_cases high : j < n+3*m
  · obtain ⟨h,r,_,shape⟩ := BF_filter_high n m E (i := i) (Nat.le_of_not_gt mid) high
    refine Or.inr ⟨h,E r h,?_⟩
    intro t ht S T agree
    rcases (shape t).mp ht with rfl | rfl
    · exact degree_link_agree E h r false agree
    · exact degree_link_agree E h r true agree
  · apply Or.inl
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have info := mem_degreeFiber.mp ht
    exact high (info.2 ▸ BF_bound n m E t info.1 i)

/-- The constraints on other raw coordinates are irrelevant to a lifted vertex. -/
theorem degree_vertex_exact_of_local (x : Fin 3 → Finset (Fin n)) (S : Finset (Fin m))
    (i : Fin 3) (j : Nat)
    (low : ∀ a : Fin n, j = a.val →
      (S.filter (fun u => E u i = a)).card = if a ∈ x i then 1 else 0)
    (middle : ∀ r : Fin m, j = n+r.val → (S.filter (fun u => E u i = E r i)).card ≤ 1) :
    (degreeFiber (liftF n m E S) i j).card = if activeF n m x i j then 1 else 0 := by
  by_cases below : j < n
  · let a : Fin n := ⟨j,below⟩
    have demand : activeF n m x i a.val ↔ a ∈ x i := by
      constructor
      · rintro (⟨b,hb,eq⟩ | ⟨ge,_⟩)
        · exact (Fin.ext eq) ▸ hb
        · exact (Nat.not_le_of_gt a.isLt ge).elim
      · exact fun mem => Or.inl ⟨a,mem,rfl⟩
    have pos : 0 < (S.filter (fun u => E u i = a)).card ↔ ∃ u ∈ S, E u i = a := by
      rw [Finset.card_pos]
      simp [Finset.Nonempty,Finset.mem_filter]
    have hit : (∃ u ∈ S, E u i = a) ↔ a ∈ x i := by
      rw [←pos,low a rfl]
      by_cases needed : a ∈ x i <;> simp [needed]
    change (degreeFiber (liftF n m E S) i a.val).card = _
    rw [degree_count_low E S i a]
    by_cases needed : a ∈ x i
    · rw [ite_eq_left (hit.mpr needed),ite_eq_left (demand.mpr needed)]
    · rw [ite_eq_right (fun h => needed (hit.mp h)),ite_eq_right (fun h => needed (demand.mp h))]
  by_cases beforeNew : j < n+m
  · let r : Fin m := ⟨j-n,by omega⟩
    have label : j = n+r.val := by dsimp [r]; omega
    have needed : activeF n m x i j := Or.inr ⟨by omega,by omega⟩
    have noDouble : ¬ (r ∈ S ∧ laterHit E S i r) := by
      rintro ⟨here,u,mem,before,same⟩
      have equal := Finset.card_le_one.mp (middle r label) r
        (Finset.mem_filter.mpr ⟨here,rfl⟩) u (Finset.mem_filter.mpr ⟨mem,same⟩)
      exact (ne_of_lt before) equal
    rw [ite_eq_left needed,label,degree_count_middle E S i r,ite_eq_right noDouble]
  by_cases inside : j < n+3*m
  · have needed : activeF n m x i j := Or.inr ⟨by omega,inside⟩
    rw [ite_eq_left needed]
    exact degree_count_high E S i (Nat.le_of_not_gt beforeNew) inside
  · have inactive : ¬ activeF n m x i j := by
      rintro (⟨a,_,eq⟩ | ⟨_,bad⟩)
      · exact below (eq ▸ a.isLt)
      · exact inside bad
    rw [ite_eq_right inactive]
    exact degree_count_outside E S i (Nat.le_of_not_gt inside)

end PEqualNP.ResolutionCover
