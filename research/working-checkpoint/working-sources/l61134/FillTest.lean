import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61134.Clause

def Allowed {v : Nat} (l : Fin v → Bool) (i : Fin v) (a : Nat) : Prop :=
  (a = 0 ∧ l i = true) ∨
    (i.val + 1 < v ∧ a = i.val + 1 ∧ l i = false) ∨
    (0 < i.val ∧ a = i.val)

private theorem true_of_zero {v : Nat} {l : Fin v → Bool} {i : Fin v}
    (allow : Allowed l i 0) : l i = true := by
  rcases allow with root | next | stay
  · exact root.2
  · have := next.2.1
    omega
  · have := stay.1
    have := stay.2
    omega

theorem satisfies {v : Nat} (hv : 0 < v) (l : Fin v → Bool) (f : Fin v → Fin v)
    (inj : Function.Injective f) (ok : ∀ i, Allowed l i (f i).val) :
    ∃ i, l i = true := by
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj ⟨0, hv⟩
  exact ⟨i, true_of_zero (by simpa only [hi] using ok i)⟩

/-- Before the preimage of zero, staying would collide with the preceding shift. -/
private theorem before_pivot {v : Nat} {l : Fin v → Bool} {f : Fin v → Fin v}
    (inj : Function.Injective f) (ok : ∀ i, Allowed l i (f i).val)
    {p : Fin v} (hp : (f p).val = 0) (i : Fin v) (hi : i.val < p.val) :
    (f i).val = i.val + 1 ∧ l i = false := by
  suffices ∀ k (hk : k < v), k < p.val →
      (f ⟨k, hk⟩).val = k + 1 ∧ l ⟨k, hk⟩ = false from this i.val i.isLt hi
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk hkp
      rcases ok ⟨k, hk⟩ with root | next | stay
      · have same : (⟨k, hk⟩ : Fin v) = p := inj (Fin.ext (root.1.trans hp.symm))
        have eq : k = p.val := congrArg Fin.val same
        omega
      · exact next.2
      · have positive : 0 < k := stay.1
        have hpred : k - 1 < v := by omega
        obtain ⟨shift, _⟩ := ih (k - 1) (by omega) hpred (by omega)
        have hval : (f ⟨k - 1, hpred⟩).val = (f ⟨k, hk⟩).val := by
          have current : (f ⟨k, hk⟩).val = k := stay.2
          omega
        have eq : k - 1 = k := congrArg Fin.val (inj (Fin.ext hval))
        omega

/-- After the preimage of zero, surjectivity forces every index to stay. -/
private theorem after_pivot {v : Nat} {l : Fin v → Bool} {f : Fin v → Fin v}
    (inj : Function.Injective f) (ok : ∀ i, Allowed l i (f i).val)
    {p : Fin v} (hp : (f p).val = 0) (i : Fin v) (hi : p.val < i.val) :
    (f i).val = i.val := by
  suffices ∀ k (hk : k < v), p.val < k → (f ⟨k, hk⟩).val = k from
    this i.val i.isLt hi
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk hpk
      obtain ⟨j, hj⟩ := Finite.surjective_of_injective inj ⟨k, hk⟩
      have value : (f j).val = k := congrArg Fin.val hj
      rcases ok j with root | next | stay
      · have := root.1
        omega
      · have step : j.val + 1 = k := next.2.1.symm.trans value
        by_cases atPivot : j.val = p.val
        · have same : j = p := Fin.ext atPivot
          rw [same, hp] at value
          omega
        · have fixed := ih j.val (by omega) j.isLt (by omega)
          change (f j).val = j.val at fixed
          omega
      · have same : j = ⟨k, hk⟩ := Fin.ext (stay.2.symm.trans value)
        simpa only [same] using value

private def place {v : Nat} (p i : Fin v) : Fin v :=
  if hi : i.val < p.val then ⟨i.val + 1, by omega⟩
  else if i.val = p.val then ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  else i

private theorem place_val {v : Nat} (p i : Fin v) :
    (place p i).val = if i.val < p.val then i.val + 1 else if i.val = p.val then 0 else i.val := by
  unfold place
  split_ifs <;> rfl

private theorem place_injective {v : Nat} (p : Fin v) : Function.Injective (place p) := by
  intro i j same
  apply Fin.ext
  have eq : (place p i).val = (place p j).val := congrArg Fin.val same
  rw [place_val p i, place_val p j] at eq
  split_ifs at eq <;> omega

theorem exists_unique {v : Nat} (hv : 0 < v) (l : Fin v → Bool)
    (hl : ∃ i, l i = true) :
    ∃! f : Fin v → Fin v, Function.Injective f ∧ ∀ i, Allowed l i (f i).val := by
  classical
  have hasTrue : ∃ k : Nat, ∃ j : Fin v, j.val = k ∧ l j = true := by
    obtain ⟨i, hi⟩ := hl
    exact ⟨i.val, i, rfl, hi⟩
  obtain ⟨p, hpval, hptrue⟩ := Nat.find_spec hasTrue
  have earlier : ∀ i : Fin v, i.val < p.val → l i = false := by
    intro i hi
    cases hbit : l i with
    | false => rfl
    | true =>
        exact (Nat.find_min hasTrue (hpval ▸ hi) ⟨i, rfl, hbit⟩).elim
  refine ⟨place p, ⟨place_injective p, ?_⟩, ?_⟩
  · intro i
    by_cases before : i.val < p.val
    · exact Or.inr (Or.inl ⟨by omega, by simp [place, before], earlier i before⟩)
    · by_cases atPivot : i.val = p.val
      · have same : i = p := Fin.ext atPivot
        exact Or.inl ⟨by simp [place, atPivot], same ▸ hptrue⟩
      · exact Or.inr (Or.inr ⟨by omega, by simp [place, before, atPivot]⟩)
  · rintro f ⟨inj, ok⟩
    obtain ⟨q, hq⟩ := Finite.surjective_of_injective inj ⟨0, hv⟩
    have zero : (f q).val = 0 := congrArg Fin.val hq
    have qtrue : l q = true := true_of_zero (by simpa only [zero] using ok q)
    have p_le_q : p.val ≤ q.val := by
      by_contra! h
      simpa only [qtrue, Bool.true_eq_false] using earlier q h
    have q_le_p : q.val ≤ p.val := by
      by_contra! h
      simpa only [hptrue, Bool.true_eq_false] using (before_pivot inj ok zero p h).2
    have same : q = p := Fin.ext (by omega)
    subst q
    funext i
    apply Fin.ext
    by_cases before : i.val < p.val
    · simpa [place, before] using (before_pivot inj ok zero i before).1
    · by_cases atPivot : i.val = p.val
      · have same : i = p := Fin.ext atPivot
        subst i
        simpa [place] using zero
      · simpa [place, before, atPivot] using
          after_pivot inj ok zero i (by omega)

end PEqualNP.Outside.L_meta_61134.Clause

namespace PEqualNP.Outside.L_meta_61134.Core

open Finset

abbrev D (v m : Nat) := v * (m + 1)
abbrev Q (v m : Nat) := 2 * D v m
abbrev N (v m : Nat) := Q v m + v

abbrev Slot (v m : Nat) := Fin v × Fin (m+1)
abbrev Trip (v m : Nat) := Fin 3 → Fin (N v m)

def slot {v m : Nat} (i : Fin v) (j : Nat) : Nat := i.val * (m+1) + j
def slotEquiv (v m : Nat) : Slot v m ≃ Fin (D v m) := finProdFinEquiv

theorem slot_val {v m : Nat} (i : Fin v) (j : Fin (m+1)) :
    (slotEquiv v m (i,j)).val = slot (m := m) i j.val := by
  simp [slotEquiv, finProdFinEquiv, slot, Nat.mul_comm, Nat.add_comm]

theorem slot_lt {v m : Nat} (i : Fin v) (j : Nat) (hj : j < m+1) :
    slot (m := m) i j < D v m := by
  rw [← slot_val i (⟨j,hj⟩ : Fin (m+1))]
  exact (slotEquiv v m (i,⟨j,hj⟩)).isLt

theorem slot_inj {v m : Nat} {i i' : Fin v} {j j' : Nat} (hj : j < m+1) (hj' : j' < m+1)
    (he : slot (m := m) i j = slot (m := m) i' j') : i = i' ∧ j = j' := by
  have hpair : (i, (⟨j,hj⟩ : Fin (m+1))) = (i',⟨j',hj'⟩) := by
    apply (slotEquiv v m).injective
    exact Fin.ext ((slot_val i ⟨j,hj⟩).trans (he.trans (slot_val i' ⟨j',hj'⟩).symm))
  exact ⟨congrArg Prod.fst hpair, congrArg (fun p : Slot v m => p.2.val) hpair⟩

theorem slot_surj {v m : Nat} (a : Nat) (ha : a < D v m) :
    ∃ (i : Fin v) (j : Fin (m+1)), slot (m := m) i j.val = a := by
  obtain ⟨⟨i,j⟩, eq⟩ := (slotEquiv v m).surjective ⟨a, ha⟩
  exact ⟨i,j,(slot_val i j).symm.trans (congrArg Fin.val eq)⟩

def next {m : Nat} (j : Fin (m+1)) : Fin (m+1) :=
  ⟨(j.val+1)%(m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩

def low {v m : Nat} (j : Fin (m+1)) (i : Fin v) : Nat := j.val*v+i.val

def lowEquiv (v m : Nat) : Fin (m+1) × Fin v ≃ Fin (D v m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm (m+1) v))

theorem low_val {v m : Nat} (j : Fin (m+1)) (i : Fin v) :
    (lowEquiv v m (j,i)).val = low j i := by
  simp [lowEquiv, finProdFinEquiv, low, Nat.mul_comm, Nat.add_comm]

theorem low_inj {v m : Nat} {i i' : Fin v} {j j' : Fin (m+1)}
    (he : low j i = low j' i') : j = j' ∧ i = i' := by
  have hpair : (j,i) = (j',i') :=
    (lowEquiv v m).injective (Fin.ext ((low_val j i).trans (he.trans (low_val j' i').symm)))
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

theorem low_lt {v m : Nat} (j : Fin (m+1)) (i : Fin v) : low j i < D v m := by
  rw [← low_val j i]
  exact (lowEquiv v m (j,i)).isLt

theorem low_surj {v m : Nat} (a : Nat) (ha : a < D v m) :
    ∃ (j : Fin (m+1)) (i : Fin v), low j i = a := by
  obtain ⟨⟨j,i⟩, eq⟩ := (lowEquiv v m).surjective ⟨a, ha⟩
  exact ⟨j,i,(low_val j i).symm.trans (congrArg Fin.val eq)⟩

def clauseSlot {m : Nat} (h : Fin m) : Fin (m+1) := h.succ

theorem clause_low {v m : Nat} (h : Fin m) (i : Fin v) :
    low (clauseSlot h) i = v+h.val*v+i.val := by
  simp [low, clauseSlot, Nat.add_mul, Nat.add_comm, Nat.add_left_comm]

def pinVal {v m : Nat} (i : Fin v) (z : Bool) : Nat := if z then Q v m+i.val else i.val

theorem pinVal_lt {v m : Nat} (i : Fin v) (z : Bool) : pinVal (m := m) i z < N v m := by
  unfold N Q
  cases z <;> simp [pinVal] <;> omega

theorem front_lt {v m : Nat} (i : Fin v) : i.val < D v m := by
  have h := Nat.mul_le_mul_left v (show 1 ≤ m+1 by omega)
  rw [Nat.mul_one] at h
  exact i.isLt.trans_le h

def triple {v m : Nat} (a b c : Nat) (ha : a < N v m) (hb : b < N v m)
    (hc : c < N v m) : Trip v m := ![⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩]

theorem ext3 {v m : Nat} {t u : Trip v m}
    (a : (t 0).val = (u 0).val) (b : (t 1).val = (u 1).val)
    (c : (t 2).val = (u 2).val) : t = u := by
  funext i
  fin_cases i
  · exact Fin.ext a
  · exact Fin.ext b
  · exact Fin.ext c

def cyc {v m : Nat} (i : Fin v) (j : Fin (m+1)) (straight : Bool) : Trip v m :=
  let j' := if straight then j else next j
  triple (D v m + slot (m := m) i j.val) (D v m + slot (m := m) i j'.val)
    (2 * slot (m := m) i j.val + (!straight).toNat)
    (by unfold N Q; have := slot_lt i j.val j.isLt; omega)
    (by unfold N Q; have := slot_lt i j'.val j'.isLt; omega)
    (by unfold N Q; have := slot_lt i j.val j.isLt; cases straight <;> simp <;> omega)

def pinTrip {v m : Nat} (i : Fin v) (z y : Bool) : Trip v m :=
  triple (pinVal (m := m) i z) i.val (2 * slot (m := m) i 0 + y.toNat)
    (pinVal_lt i z) (by unfold N Q; have := i.isLt; omega)
    (by unfold N Q; have := slot_lt i 0 (Nat.succ_pos m); cases y <;> simp <;> omega)

def clauseTrip {v m : Nat} (h : Fin m) (i a : Fin v) (y : Bool) : Trip v m :=
  triple (low (clauseSlot h) a) (low (clauseSlot h) a)
    (2 * slot (m := m) i (h.val+1) + y.toNat)
    (by unfold N Q; have := low_lt (clauseSlot h) a; omega)
    (by unfold N Q; have := low_lt (clauseSlot h) a; omega)
    (by unfold N Q; have := slot_lt i (h.val+1) (Nat.succ_lt_succ h.isLt); cases y <;> simp <;> omega)

theorem cyc_coords {v m : Nat} (i : Fin v) (j : Fin (m+1)) (p : Bool) :
    ((cyc i j p 0).val = D v m + slot (m := m) i j.val) ∧
    ((cyc i j p 1).val = D v m + slot (m := m) i (if p then j else next j).val) ∧
    ((cyc i j p 2).val = 2 * slot (m := m) i j.val + (!p).toNat) := ⟨rfl,rfl,rfl⟩

theorem pin_coords {v m : Nat} (i : Fin v) (z y : Bool) :
    ((pinTrip (m := m) i z y 0).val = pinVal (m := m) i z) ∧
    ((pinTrip (m := m) i z y 1).val = i.val) ∧
    ((pinTrip (m := m) i z y 2).val = 2 * slot (m := m) i 0 + y.toNat) := ⟨rfl,rfl,rfl⟩

theorem clause_coords {v m : Nat} (h : Fin m) (i a : Fin v) (y : Bool) :
    ((clauseTrip h i a y 0).val = low (clauseSlot h) a) ∧
    ((clauseTrip h i a y 1).val = low (clauseSlot h) a) ∧
    ((clauseTrip h i a y 2).val = 2 * slot (m := m) i (h.val+1) + y.toNat) := ⟨rfl,rfl,rfl⟩

theorem bank2_eq {v m : Nat} {i i' : Fin v} {j j' : Nat} {p p' : Bool}
    (hj : j < m+1) (hj' : j' < m+1)
    (h : 2*slot (m := m) i j + p.toNat = 2*slot (m := m) i' j' + p'.toNat) :
    i = i' ∧ j = j' ∧ p = p' := by
  have hp : p.toNat ≤ 1 := by cases p <;> decide
  have hp' : p'.toNat ≤ 1 := by cases p' <;> decide
  have he : slot (m := m) i j = slot (m := m) i' j' := by omega
  have hs := slot_inj hj hj' he
  refine ⟨hs.1,hs.2,?_⟩
  cases p <;> cases p' <;> simp_all

def Requested {v m : Nat} (X : Fin v → Bool) (bank : Fin 3) (j : Fin (N v m)) : Prop :=
  if bank.val = 0 then (v ≤ j.val ∧ j.val < Q v m) ∨
    ∃ h : Fin v, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = Q v m+h.val)
  else j.val < Q v m

def Covers {v m : Nat} (X : Fin v → Bool) (W : Finset (Trip v m)) : Prop :=
  W.card ≤ Q v m ∧ ∀ bank j, Requested X bank j ↔ ∃ t ∈ W, t bank = j

def Reads {v m : Nat} (W : Finset (Trip v m)) (i : Fin v) : Prop :=
  ∃ t ∈ W, (t 0).val = D v m + slot (m := m) i 0 ∧ (t 2).val = 2*slot (m := m) i 0

end PEqualNP.Outside.L_meta_61134.Core

namespace PEqualNP.Outside.L_meta_61134.Core

open Finset

theorem base_le {v m : Nat} : v ≤ D v m := by
  simpa using (Nat.mul_le_mul_left v (show 1 ≤ m+1 by omega))

theorem sign_eq {v m : Nat} {X : Fin v → Bool} {W : Finset (Trip v m)}
    (cover : Covers X W) {i : Fin v} {z y : Bool}
    (ht : pinTrip (m := m) i z y ∈ W) : z = X i := by
  have qv : v ≤ 2 * D v m := (base_le (v:=v) (m:=m)).trans (by omega)
  have hi := i.isLt
  have req := (cover.2 0 (pinTrip (m := m) i z y 0)).2 ⟨_, ht, rfl⟩
  have hval := (pin_coords (m:=m) i z y).1
  simp only [Requested, Fin.val_zero, if_true, hval] at req
  rcases req with left | ⟨j, hj⟩
  · unfold Q at left
    cases z <;> simp [pinVal] at left <;> omega
  · have hjlt := j.isLt
    rcases hj with ⟨hj, eq⟩ | ⟨hj, eq⟩
    · cases z with
      | true =>
          simp only [pinVal, if_true, Q] at eq
          omega
      | false =>
          simp only [pinVal, Bool.false_eq_true, if_false] at eq
          have he : i = j := Fin.ext eq
          exact (he ▸ hj).symm
    · cases z with
      | false =>
          simp only [pinVal, Bool.false_eq_true, if_false, Q] at eq
          omega
      | true =>
          simp only [pinVal, if_true, Q] at eq
          have he : i = j := Fin.ext (by omega)
          exact (he ▸ hj).symm

def Shaped {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (t : Trip v m) : Prop :=
  (∃ i j p, t = cyc i j p) ∨
  (∃ i z y, (i ∈ U → y = z) ∧ t = pinTrip (m := m) i z y) ∨
  (∃ (h : Fin m) (i a : Fin v) (y : Bool),
    Clause.Allowed (fun j => L h j y) i a.val ∧ t = clauseTrip h i a y)

theorem leftover {v m : Nat} {X Y : Fin v → Bool} {W : Finset (Trip v m)}
    {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    (cover : Covers X W) (separate : Set.InjOn (fun t : Trip v m => t 0) W)
    (cycs : ∀ (i : Fin v) (j : Fin (m+1)), cyc i j (Y i) ∈ W)
    (shape : ∀ t ∈ W, Shaped U L t)
    (i : Fin v) (j : Fin (m+1)) :
    (j.val = 0 ∧ (i ∈ U → Y i = X i) ∧ pinTrip (m := m) i (X i) (Y i) ∈ W) ∨
    ∃ (h : Fin m) (a : Fin v), j.val = h.val+1 ∧
      Clause.Allowed (fun l => L h l (Y i)) i a.val ∧ clauseTrip h i a (Y i) ∈ W := by
  let key := 2*slot (m := m) i j.val+(Y i).toNat
  have hbit : (Y i).toNat ≤ 1 := by cases Y i <;> decide
  have hkey : key < Q v m := by
    unfold key Q
    have := slot_lt i j.val j.isLt
    omega
  let wire : Fin (N v m) := ⟨key,by unfold N; omega⟩
  have req : Requested X 2 wire := by simp [Requested, wire, hkey]
  obtain ⟨t, ht, he⟩ := (cover.2 2 wire).1 req
  have htval : (t 2).val = key := congrArg Fin.val he
  rcases shape t ht with ⟨i',j',p,rfl⟩ | ⟨i',z,y,hpin,rfl⟩ | ⟨h,i',a,y,hcl,rfl⟩
  · rw [(cyc_coords i' j' p).2.2] at htval
    obtain ⟨hi,hj,hp⟩ := bank2_eq j'.isLt j.isLt htval
    have hje : j' = j := Fin.ext hj
    subst i'
    subst j'
    have hsame : cyc i j p = cyc i j (Y i) :=
      separate ht (cycs i j) (Fin.ext
        ((cyc_coords i j p).1.trans (cyc_coords i j (Y i)).1.symm))
    have hout := congrArg (fun t : Trip v m => (t 2).val) hsame
    rw [(cyc_coords i j p).2.2,(cyc_coords i j (Y i)).2.2] at hout
    have hb := (bank2_eq j.isLt j.isLt hout).2.2
    rw [hp] at hb
    cases Y i <;> simp_all
  · rw [(pin_coords (m:=m) i' z y).2.2] at htval
    obtain ⟨hi,hj,hy⟩ := bank2_eq (Nat.succ_pos m) j.isLt htval
    subst i'
    subst y
    obtain rfl := sign_eq cover ht
    exact Or.inl ⟨hj.symm, hpin, ht⟩
  · rw [(clause_coords h i' a y).2.2] at htval
    obtain ⟨hi,hj,hy⟩ := bank2_eq (Nat.succ_lt_succ h.isLt) j.isLt htval
    subst i'
    subst y
    exact Or.inr ⟨h,a,hj.symm,hcl,ht⟩

theorem chooseFills {v m : Nat} {X Y : Fin v → Bool} {W : Finset (Trip v m)}
    {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    (cover : Covers X W) (separate0 : Set.InjOn (fun t : Trip v m => t 0) W)
    (separate1 : Set.InjOn (fun t : Trip v m => t 1) W)
    (cycs : ∀ (i : Fin v) (j : Fin (m+1)), cyc i j (Y i) ∈ W)
    (shape : ∀ t ∈ W, Shaped U L t) :
    (∀ i, i ∈ U → Y i = X i) ∧
    (∀ i, pinTrip (m := m) i (X i) (Y i) ∈ W) ∧
    ∃ f : Fin m → Fin v → Fin v, (∀ h, Function.Injective (f h)) ∧
      (∀ h i, Clause.Allowed (fun l => L h l (Y l)) i (f h i).val) ∧
      ∀ h i, clauseTrip h i (f h i) (Y i) ∈ W := by
  have hp (i : Fin v) : (i ∈ U → Y i = X i) ∧ pinTrip (m:=m) i (X i) (Y i) ∈ W := by
    rcases leftover cover separate0 cycs shape i (0 : Fin (m+1)) with ⟨_,h₁,h₂⟩ | ⟨h,_,he,_,_⟩
    · exact ⟨h₁,h₂⟩
    · simp at he
  have hcl (h : Fin m) (i : Fin v) : ∃ a : Fin v,
      Clause.Allowed (fun l => L h l (Y l)) i a.val ∧ clauseTrip h i a (Y i) ∈ W := by
    rcases leftover cover separate0 cycs shape i (clauseSlot h) with ⟨he,_,_⟩ | ⟨h',a,he,ok,hm⟩
    · have : h.val+1 = 0 := he
      omega
    · have eqv : h.val+1 = h'.val+1 := he
      have eq : h = h' := Fin.ext (by omega)
      subst h'
      exact ⟨a,ok,hm⟩
  choose f hf using hcl
  refine ⟨fun i => (hp i).1, fun i => (hp i).2, f, ?_, fun h i => (hf h i).1, fun h i => (hf h i).2⟩
  intro h i j he
  have eq : clauseTrip h i (f h i) (Y i) = clauseTrip h j (f h j) (Y j) :=
    separate1 (hf h i).2 (hf h j).2 (by rw [he]; rfl)
  have eq2 := congrArg (fun t : Trip v m => (t 2).val) eq
  rw [(clause_coords h i (f h i) (Y i)).2.2,
    (clause_coords h j (f h j) (Y j)).2.2] at eq2
  exact (bank2_eq (Nat.succ_lt_succ h.isLt) (Nat.succ_lt_succ h.isLt) eq2).1

end PEqualNP.Outside.L_meta_61134.Core
