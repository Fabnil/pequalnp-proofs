import PEqualNP.Defs

/-!
Occurrence-sized pinned three-dimensional matching and circuit transfer.
The construction adapts the accepted L-meta-61134 and L-meta-61135
(pull requests 66369 and 66397) and retains the Apache-2.0 license.
Changes replace variable-by-clause slots with occurrence slots, add empty
clause ports, and account separately for prefix and flag gates.
-/
-- Reused from the accepted L-meta-61134 (PR 66369), Apache-2.0.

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

-- Clause position lemmas reused verbatim from L-meta-61135 (PR 66397), Apache-2.0.

namespace PEqualNP.Outside.L_meta_61135.Clause

def Allowed {v : Nat} (l : Fin v → Bool) (i : Fin v) (a : Nat) : Prop :=
  (a = 0 ∧ l i = true) ∨
    (i.val + 1 < v ∧ a = i.val + 1 ∧ l i = false) ∨
    (0 < i.val ∧ a = i.val)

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

end PEqualNP.Outside.L_meta_61135.Clause

namespace PEqualNP.Outside.L_meta_61135.Clause

private abbrev TrueAt {v : Nat} (l : Fin v → Bool) (k : Nat) : Prop :=
  ∃ j : Fin v, j.val = k ∧ l j = true

private theorem some_true_index {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) :
    ∃ k, TrueAt l k := by
  obtain ⟨i, hi⟩ := hl
  exact ⟨i.val, i, rfl, hi⟩

private def firstTrue {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) : Fin v :=
  ⟨Nat.find (some_true_index hl), by
    obtain ⟨j, hj, _⟩ := Nat.find_spec (some_true_index hl)
    rw [← hj]
    exact j.isLt⟩

private theorem firstTrue_true {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) :
    l (firstTrue hl) = true := by
  obtain ⟨j, hj, ht⟩ := Nat.find_spec (some_true_index hl)
  have same : j = firstTrue hl := Fin.ext hj
  exact same ▸ ht

private theorem firstTrue_le {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    {i : Fin v} (hi : l i = true) : (firstTrue hl).val ≤ i.val :=
  Nat.find_min' (some_true_index hl) ⟨i, rfl, hi⟩

private theorem false_before_first {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    {i : Fin v} (hi : i.val < (firstTrue hl).val) : l i = false := by
  cases bit : l i with
  | false => rfl
  | true => exact ((Nat.not_lt_of_ge (firstTrue_le hl bit)) hi).elim

private theorem no_earlier_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    (i : Fin v) : (∀ j : Fin v, j.val < i.val → l j = false) ↔
      i.val ≤ (firstTrue hl).val := by
  constructor
  · intro before
    by_contra! late
    have bit := before (firstTrue hl) late
    rw [firstTrue_true hl] at bit
    contradiction
  · intro bound j hj
    exact false_before_first hl (hj.trans_le bound)

private theorem earlier_true_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    (i : Fin v) : (∃ j : Fin v, j.val < i.val ∧ l j = true) ↔
      (firstTrue hl).val < i.val := by
  constructor
  · rintro ⟨j, hj, bit⟩
    exact (firstTrue_le hl bit).trans_lt hj
  · intro hi
    exact ⟨firstTrue hl, hi, firstTrue_true hl⟩

def loc {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) : Fin v :=
  place (firstTrue hl) i

theorem loc_injective {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) :
    Function.Injective (loc hl) :=
  place_injective (firstTrue hl)

theorem loc_zero_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) :
    (loc hl i).val = 0 ↔ (∀ j : Fin v, j.val < i.val → l j = false) ∧ l i = true := by
  have isPivot : (loc hl i).val = 0 ↔ i.val = (firstTrue hl).val := by
    rw [loc, place_val]
    split_ifs <;> first | omega | (simp only [false_iff]; omega)
  rw [isPivot, no_earlier_iff hl i]
  constructor
  · intro sameVal
    have same : i = firstTrue hl := Fin.ext sameVal
    exact ⟨sameVal.le, same ▸ firstTrue_true hl⟩
  · rintro ⟨bound, bit⟩
    exact Nat.le_antisymm bound (firstTrue_le hl bit)

theorem loc_succ_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) :
    (loc hl i).val = i.val + 1 ↔ (∀ j : Fin v, j.val < i.val → l j = false) ∧
      l i = false := by
  have isBefore : (loc hl i).val = i.val + 1 ↔ i.val < (firstTrue hl).val := by
    rw [loc, place_val]
    split_ifs <;> first | omega | (simp only [false_iff]; omega)
  rw [isBefore, no_earlier_iff hl i]
  constructor
  · intro before
    exact ⟨before.le, false_before_first hl before⟩
  · rintro ⟨bound, bit⟩
    rcases lt_or_eq_of_le bound with before | sameVal
    · exact before
    · have same : i = firstTrue hl := Fin.ext sameVal
      have atPivot : l i = true := same ▸ firstTrue_true hl
      rw [bit] at atPivot
      contradiction

theorem loc_self_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v)
    (hi : 0 < i.val) :
    (loc hl i).val = i.val ↔ ∃ j : Fin v, j.val < i.val ∧ l j = true := by
  rw [loc, place_val, earlier_true_iff hl i]
  split_ifs <;> omega

theorem loc_allowed {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) :
    Allowed l i (loc hl i).val := by
  by_cases before : i.val < (firstTrue hl).val
  · have bound := (firstTrue hl).isLt
    exact Or.inr (Or.inl ⟨by omega, by simp [loc, place_val, before],
      false_before_first hl before⟩)
  · by_cases sameVal : i.val = (firstTrue hl).val
    · have same : i = firstTrue hl := Fin.ext sameVal
      exact Or.inl ⟨by simp [loc, place_val, sameVal], same ▸ firstTrue_true hl⟩
    · exact Or.inr (Or.inr ⟨by omega, by simp [loc, place_val, before, sameVal]⟩)

end PEqualNP.Outside.L_meta_61135.Clause

namespace PEqualNP.SparseTriples

-- The finite-cycle argument is adapted from the accepted L-meta-61134.
private theorem cycleUniform (m : Nat) (p : Fin (m+1) → Bool)
    (h : Function.Injective (fun j : Fin (m+1) =>
      if p j then j.val else (j.val+1)%(m+1))) : ∀ j, p j = p 0 := by
  let idx (a : Nat) : Fin (m+1) := ⟨a % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have atVal (j : Fin (m+1)) : idx j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have atZero : idx 0 = 0 := by
    apply Fin.ext
    simp [idx]
  have atPeriod : idx (m+1) = 0 := by
    apply Fin.ext
    simp [idx]
  have step (a : Nat) (ha : p (idx a) = false) : p (idx (a+1)) = false := by
    cases hb : p (idx (a+1)) with
    | false => rfl
    | true =>
        have same : idx a = idx (a+1) := h (by simp [ha, hb, idx, Nat.mod_add_mod])
        have impossible : (false : Bool) = true :=
          ha.symm.trans ((congrArg p same).trans hb)
        cases impossible
  have forward (a b : Nat) (ha : p (idx a) = false) : p (idx (a+b)) = false := by
    induction b with
    | zero => simpa using ha
    | succ b ih => exact step (a+b) ih
  intro j
  by_cases h0 : p 0 = false
  · have hj := forward 0 j.val (atZero.symm ▸ h0)
    simpa [atVal, h0] using hj
  · cases hj : p j with
    | false =>
        have endFalse := forward j.val (m+1-j.val) (atVal j |>.symm ▸ hj)
        have endIndex : j.val + (m+1-j.val) = m+1 := by have := j.isLt; omega
        rw [endIndex, atPeriod] at endFalse
        exact (h0 endFalse).elim
    | true => cases hz : p 0 <;> simp_all

private def rotate {m : Nat} (j : Fin (m+1)) : Fin (m+1) :=
  ⟨(j.val+1)%(m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem rotate_injective (m : Nat) : Function.Injective (@rotate m) := by
  intro j k equal
  have same : (j.val+1)%(m+1) = (k.val+1)%(m+1) := congrArg Fin.val equal
  have undo (i : Fin (m+1)) : (((i.val+1)%(m+1))+m)%(m+1) = i.val := by
    rw [Nat.mod_add_mod, show i.val+1+m = i.val+(m+1) by omega]
    simp [Nat.mod_eq_of_lt i.isLt]
  exact Fin.ext ((undo j).symm.trans
    ((congrArg (fun w : Nat => (w+m)%(m+1)) same).trans (undo k)))

section

variable {S : Type} [Fintype S] {v : Nat}
variable (owner : S → Fin v) (home : Fin v → S) (home_owner : ∀ i, owner (home i) = i)

private abbrev Slots (i : Fin v) := {s : S // owner s = i}

private abbrev lastIndex (i : Fin v) := Fintype.card (Slots owner i) - 1

include home home_owner in
private theorem lastIndex_size (i : Fin v) : Fintype.card (Slots owner i) =
    lastIndex owner i + 1 := by
  have positive : 0 < Fintype.card (Slots owner i) :=
    Fintype.card_pos_iff.mpr ⟨⟨home i,home_owner i⟩⟩
  change _ = Fintype.card (Slots owner i) - 1 + 1
  omega

private noncomputable def fiberOrder (i : Fin v) :
    Slots owner i ≃ Fin (lastIndex owner i + 1) :=
  (Fintype.equivFin _).trans (finCongr (lastIndex_size owner home home_owner i))

private noncomputable def stepWithin (i : Fin v) (s : Slots owner i) : Slots owner i :=
  let e := fiberOrder owner home home_owner i
  e.symm (rotate (e s))

noncomputable def fiberNext (s : S) : S :=
  (stepWithin owner home home_owner (owner s) ⟨s,rfl⟩).val

theorem fiberNext_owner (s : S) : owner (fiberNext owner home home_owner s) = owner s :=
  (stepWithin owner home home_owner (owner s) ⟨s,rfl⟩).property

private theorem fiberNext_within (i : Fin v) (s : Slots owner i) :
    fiberNext owner home home_owner s.val = (stepWithin owner home home_owner i s).val := by
  obtain ⟨s,hs⟩ := s
  subst i
  rfl

theorem uniform_choice (p : S → Bool)
    (injective : Function.Injective (fun s => if p s then s else fiberNext owner home home_owner s)) :
    ∀ s, p s = p (home (owner s)) := by
  intro s
  let i := owner s
  let e := fiberOrder owner home home_owner i
  let q (j : Fin (lastIndex owner i + 1)) : Bool := p (e.symm j).val
  have transfer (j : Fin (lastIndex owner i + 1)) :
      (e.symm (if q j then j else rotate j)).val =
        if p (e.symm j).val then (e.symm j).val else fiberNext owner home home_owner (e.symm j).val := by
    change (e.symm (if p (e.symm j).val then j else rotate j)).val = _
    cases p (e.symm j).val
    · simp only [Bool.false_eq_true, ite_false]
      rw [fiberNext_within owner home home_owner i (e.symm j)]
      change _ = (e.symm (rotate (e (e.symm j)))).val
      rw [e.apply_symm_apply]
    · simp
  have injectiveIdx : Function.Injective (fun j : Fin (lastIndex owner i + 1) =>
      if q j then j.val else (j.val+1)%(lastIndex owner i + 1)) := by
    intro j k equal
    have indexEqual : (if q j then j else rotate j) = (if q k then k else rotate k) := by
      apply Fin.ext
      simpa only [apply_ite Fin.val, rotate] using equal
    have inputEqual := injective ((transfer j).symm.trans ((congrArg
      (fun z => (e.symm z).val) indexEqual).trans (transfer k)))
    exact e.symm.injective (Subtype.ext inputEqual)
  have uniform := cycleUniform (lastIndex owner i) q injectiveIdx
  let current : Slots owner i := ⟨s,rfl⟩
  let first : Slots owner i := ⟨home i,home_owner i⟩
  have equal := (uniform (e current)).trans (uniform (e first)).symm
  simpa only [q, Equiv.symm_apply_apply] using equal

theorem uniform_choice_injective (Y : Fin v → Bool) :
    Function.Injective (fun s => if Y (owner s) then s else fiberNext owner home home_owner s) := by
  have preserves (s : S) :
      owner (if Y (owner s) then s else fiberNext owner home home_owner s) = owner s := by
    cases Y (owner s) <;> simp [fiberNext_owner]
  intro s t equal
  have sameOwner : owner s = owner t :=
    (preserves s).symm.trans ((congrArg owner equal).trans (preserves t))
  change (if Y (owner s) then s else fiberNext owner home home_owner s) =
    (if Y (owner t) then t else fiberNext owner home home_owner t) at equal
  rw [← sameOwner] at equal
  cases h : Y (owner s)
  · simp only [h, Bool.false_eq_true, ite_false] at equal
    let a : Slots owner (owner s) := ⟨s,rfl⟩
    let b : Slots owner (owner s) := ⟨t,sameOwner.symm⟩
    have stepEqual : stepWithin owner home home_owner (owner s) a =
        stepWithin owner home home_owner (owner s) b := by
      apply Subtype.ext
      rw [← fiberNext_within owner home home_owner, ← fiberNext_within owner home home_owner]
      exact equal
    let e := fiberOrder owner home home_owner (owner s)
    have rotated : rotate (e a) = rotate (e b) := e.symm.injective stepEqual
    exact congrArg Subtype.val (e.injective (rotate_injective _ rotated))
  · simpa [h] using equal

end

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

abbrev Formula (v m : Nat) (len : Fin m → Nat) :=
  (h : Fin m) → Fin (len h) → Fin v × Bool

abbrev Occurrence {m : Nat} (len : Fin m → Nat) := Σ h : Fin m, Fin (len h)
abbrev Slot (v : Nat) {m : Nat} (len : Fin m → Nat) := Fin v ⊕ Occurrence len

def occurrences {m : Nat} (len : Fin m → Nat) : Nat := ∑ h, len h
def slots (v : Nat) {m : Nat} (len : Fin m → Nat) : Nat := v + occurrences len
def budget (v : Nat) {m : Nat} (len : Fin m → Nat) : Nat := 2 * slots v len

def Satisfies {v m : Nat} {len : Fin m → Nat} (U : Finset (Fin v))
    (F : Formula v m len) (X Y : Fin v → Bool) : Prop :=
  (∀ i ∈ U, Y i = X i) ∧ ∀ h : Fin m, ∃ j : Fin (len h), Y (F h j).1 = (F h j).2

def owner {v m : Nat} {len : Fin m → Nat} (F : Formula v m len) :
    Slot v len → Fin v
  | .inl i => i
  | .inr ⟨h, j⟩ => (F h j).1

def literal {v m : Nat} {len : Fin m → Nat} (F : Formula v m len)
    (h : Fin m) (j : Fin (len h)) (y : Bool) : Bool :=
  decide (y = (F h j).2)

abbrev Left (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Slot v len ⊕ ((Fin v × Bool) ⊕ (Occurrence len ⊕ Fin m))
abbrev Middle (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Slot v len ⊕ (Fin v ⊕ Occurrence len)
abbrev Right (v : Nat) {m : Nat} (len : Fin m → Nat) := Slot v len × Bool
abbrev Triple (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Left v len × Middle v len × Right v len

def pinPort {v m : Nat} {len : Fin m → Nat} (i : Fin v) (z : Bool) : Left v len :=
  .inr (.inl (i, z))

def clausePort {v m : Nat} {len : Fin m → Nat} (o : Occurrence len) : Left v len :=
  .inr (.inr (.inl o))

def emptyPort {v m : Nat} {len : Fin m → Nat} (h : Fin m) : Left v len :=
  .inr (.inr (.inr h))

def liftPort {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) : Middle v len → Left v len
  | .inl s => .inl s
  | .inr (.inl i) => pinPort i (X i)
  | .inr (.inr o) => clausePort o

def Required {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) : Left v len → Prop
  | .inl _ => True
  | .inr (.inl (i, z)) => z = X i
  | .inr (.inr (.inl _)) => True
  | .inr (.inr (.inr h)) => len h = 0

theorem liftPort_required {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool)
    (b : Middle v len) : Required X (liftPort X b) := by
  rcases b with s | (i | o) <;> simp [liftPort, Required, pinPort, clausePort]

theorem liftPort_injective {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) :
    Function.Injective (liftPort (len := len) X) := by
  intro a b h
  rcases a with s | (i | o) <;> rcases b with t | (j | p) <;>
    simp_all [liftPort, pinPort, clausePort]

theorem card_occurrences {m : Nat} (len : Fin m → Nat) :
    Fintype.card (Occurrence len) = occurrences len := by
  simp [occurrences, Occurrence, Fintype.card_sigma]

theorem card_parts {v m : Nat} {len : Fin m → Nat} :
    Fintype.card (Left v len) + Fintype.card (Middle v len) + Fintype.card (Right v len) =
      7*v + 6*occurrences len + m := by
  simp only [Left, Middle, Right, Slot, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, card_occurrences]
  omega

theorem card_middle {v m : Nat} {len : Fin m → Nat} :
    Fintype.card (Middle v len) = budget v len := by
  simp only [Middle, Slot, Fintype.card_sum, Fintype.card_fin, card_occurrences, budget, slots]
  omega

theorem card_right {v m : Nat} {len : Fin m → Nat} :
    Fintype.card (Right v len) = budget v len := by
  simp [Right, Slot, Fintype.card_prod, budget, slots, occurrences]
  omega

def Covers {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) (W : Finset (Triple v len)) : Prop :=
  W.card ≤ budget v len ∧
  (∀ a, Required X a ↔ ∃ t ∈ W, t.1 = a) ∧
  (∀ b, ∃ t ∈ W, t.2.1 = b) ∧
  (∀ c, ∃ t ∈ W, t.2.2 = c)

private theorem card_image_lower {α β ρ : Type} [Fintype ρ] {W : Finset α}
    {coord : α → β} [DecidableEq β] (place : ρ → β) (inj : Function.Injective place)
    (covers : ∀ i, ∃ t ∈ W, coord t = place i) :
    Fintype.card ρ ≤ (W.image coord).card := by
  have sub : Finset.univ.image place ⊆ W.image coord := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, he⟩ := covers i
    exact Finset.mem_image.mpr ⟨t, ht, he⟩
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub

theorem cover_card {v m : Nat} {len : Fin m → Nat} {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : W.card = budget v len := by
  have h := card_image_lower id Function.injective_id cover.2.2.1
  rw [card_middle] at h
  exact le_antisymm cover.1 (h.trans Finset.card_image_le)

theorem separate_left {v m : Nat} {len : Fin m → Nat} {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : Set.InjOn (fun t : Triple v len => t.1) W := by
  have h := card_image_lower (liftPort X) (liftPort_injective X)
    (fun i => (cover.2.1 (liftPort X i)).1 (liftPort_required X i))
  rw [card_middle] at h
  exact Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le (cover.1.trans h))

theorem separate_middle {v m : Nat} {len : Fin m → Nat} {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : Set.InjOn (fun t : Triple v len => t.2.1) W := by
  have h := card_image_lower id Function.injective_id cover.2.2.1
  rw [card_middle] at h
  exact Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le (cover.1.trans h))

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61134

variable {v m : Nat} {len : Fin m → Nat}

noncomputable def nextSlot (F : Formula v m len) (s : Slot v len) : Slot v len :=
  fiberNext (owner F) Sum.inl (fun _ => rfl) s

noncomputable def cycleTrip (F : Formula v m len) (s : Slot v len) (y : Bool) : Triple v len :=
  (.inl s, .inl (if y then s else nextSlot F s), (s, !y))

def pinTrip (i : Fin v) (z y : Bool) : Triple v len :=
  (pinPort i z, .inr (.inl i), (.inl i, y))

def clauseTrip (h : Fin m) (j a : Fin (len h)) (y : Bool) : Triple v len :=
  (clausePort ⟨h, a⟩, .inr (.inr ⟨h, a⟩), (.inr ⟨h, j⟩, y))

abbrev Choice (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  (Slot v len × Bool) ⊕ ((Fin v × Bool × Bool) ⊕ (Occurrence len × Bool × Bool))

private def placeOption {n : Nat} (j : Fin n) (lit stay : Bool) : Option (Fin n) :=
  if stay then
    if 0 < j.val then some j else none
  else if lit then some ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  else if h : j.val + 1 < n then some ⟨j.val + 1, h⟩ else none

private theorem place_option_spec {n : Nat} (j a : Fin n) (l : Bool) :
    (∃ stay : Bool, placeOption j l stay = some a) ↔
      Clause.Allowed (fun _ => l) j a.val := by
  constructor
  · rintro ⟨stay, hs⟩
    cases stay
    · cases l
      · by_cases h : j.val + 1 < n
        · simp [placeOption, h] at hs
          exact Or.inr (Or.inl ⟨h, (congrArg Fin.val hs).symm, rfl⟩)
        · simp [placeOption, h] at hs
      · simp [placeOption] at hs
        exact Or.inl ⟨(congrArg Fin.val hs).symm, rfl⟩
    · by_cases h : 0 < j.val
      · simp [placeOption, h] at hs
        exact Or.inr (Or.inr ⟨h, (congrArg Fin.val hs).symm⟩)
      · simp [placeOption, h] at hs
  · rintro (⟨zero, h⟩ | ⟨next, hn, h⟩ | ⟨pos, he⟩)
    · change l = true at h
      refine ⟨false, ?_⟩
      simp only [placeOption, Bool.false_eq_true, ite_false, h, ite_true, Option.some.injEq]
      apply Fin.ext
      exact zero.symm
    · change l = false at h
      refine ⟨false, ?_⟩
      simp only [placeOption, h, Bool.false_eq_true, ite_false, dite_eq_left next, Option.some.injEq]
      apply Fin.ext
      exact hn.symm
    · exact ⟨true, by simp [placeOption, pos, Fin.ext he]⟩

noncomputable def candidate (U : Finset (Fin v)) (F : Formula v m len) :
    Choice v len → Option (Triple v len)
  | .inl (s, y) => some (cycleTrip F s y)
  | .inr (.inl (i, z, y)) =>
      if i ∈ U → y = z then some (pinTrip i z y) else none
  | .inr (.inr (⟨h, j⟩, y, stay)) =>
      (placeOption j (literal F h j y) stay).map (fun a => clauseTrip h j a y)

noncomputable def Board (U : Finset (Fin v)) (F : Formula v m len) : Finset (Triple v len) := by
  classical
  exact Finset.univ.biUnion fun w : Choice v len => (candidate U F w).toFinset

theorem mem_board {U : Finset (Fin v)} {F : Formula v m len} {t : Triple v len} :
    t ∈ Board U F ↔
      (∃ s y, t = cycleTrip F s y) ∨
      (∃ i z y, (i ∈ U → y = z) ∧ t = pinTrip i z y) ∨
      (∃ h j a y, Clause.Allowed (fun _ => literal F h j y) j a.val ∧
        t = clauseTrip h j a y) := by
  classical
  simp only [Board, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset]
  constructor
  · rintro ⟨⟨s, y⟩ | (⟨i, z, y⟩ | ⟨⟨h, j⟩, y, stay⟩), ht⟩
    · exact Or.inl ⟨s, y, by simpa [candidate, eq_comm] using ht⟩
    · by_cases hp : i ∈ U → y = z
      · simp only [candidate, ite_eq_left hp, Option.mem_some_iff] at ht
        exact Or.inr (Or.inl ⟨i, z, y, hp, ht.symm⟩)
      · simp [candidate, hp] at ht
    · cases q : placeOption j (literal F h j y) stay with
      | none => simp [candidate, q] at ht
      | some a =>
        simp only [candidate, q, Option.map_some, Option.mem_some_iff] at ht
        exact Or.inr (Or.inr ⟨h, j, a, y, (place_option_spec j a _).mp ⟨stay, q⟩, ht.symm⟩)
  · rintro (⟨s, y, rfl⟩ | ⟨i, z, y, hp, rfl⟩ | ⟨h, j, a, y, hok, rfl⟩)
    · exact ⟨.inl (s, y), by simp [candidate]⟩
    · exact ⟨.inr (.inl (i, z, y)), by simpa [candidate] using hp⟩
    · obtain ⟨stay, stay_ok⟩ := (place_option_spec j a _).mpr hok
      exact ⟨.inr (.inr (⟨h, j⟩, y, stay)), by simp [candidate, stay_ok]⟩

theorem board_card (U : Finset (Fin v)) (F : Formula v m len) :
    (Board U F).card ≤ 6 * slots v len := by
  classical
  unfold Board
  calc
    _ ≤ ∑ w : Choice v len, ((candidate U F w).toFinset).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _w : Choice v len, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro w _
      cases candidate U F w <;> simp
    _ = 6 * slots v len := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Choice, Slot,
        Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        card_occurrences, slots]
      norm_num
      omega

def Solves (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool)
    (W : Finset (Triple v len)) : Prop :=
  W ⊆ Board U F ∧ Covers X W ∧ ∀ i, Y i = true ↔ cycleTrip F (.inl i) true ∈ W

def Placement (F : Formula v m len) (Y : Fin v → Bool)
    (p : (h : Fin m) → Fin (len h) → Fin (len h)) : Prop :=
  (∀ h, Function.Injective (p h)) ∧
  ∀ h j, Clause.Allowed (fun k => literal F h k (Y (F h k).1)) j (p h j).val

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61134

variable {v m : Nat} {len : Fin m → Nat}
variable {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
variable {W : Finset (Triple v len)}

private theorem cycle_bit {s : Slot v len} {a b : Bool}
    (same : cycleTrip F s a = cycleTrip F s b) : a = b := by
  have bit : (!a) = (!b) := congrArg (fun t : Triple v len => t.2.2.2) same
  cases a <;> cases b <;> simp_all

theorem cycles_present (H : Solves U F X Y W) :
    ∀ s : Slot v len, cycleTrip F s (Y (owner F s)) ∈ W := by
  classical
  have available (s : Slot v len) : ∃ b, cycleTrip F s b ∈ W := by
    obtain ⟨t,ht,left⟩ := (H.2.1.2.1 (.inl s)).1 trivial
    rcases mem_board.mp (H.1 ht) with ⟨r,b,rfl⟩ | ⟨i,z,y,_,rfl⟩ |
        ⟨h,j,a,y,_,rfl⟩
    · have equal : r = s := Sum.inl.inj left
      exact ⟨b,equal ▸ ht⟩
    · simp [pinTrip, pinPort] at left
    · simp [clauseTrip, clausePort] at left
  choose bit present using available
  have injective : Function.Injective (fun s => if bit s then s else nextSlot F s) := by
    intro s t same
    have mid : (cycleTrip F s (bit s)).2.1 = (cycleTrip F t (bit t)).2.1 :=
      congrArg Sum.inl same
    have equal := separate_middle H.2.1 (present s) (present t) mid
    exact Sum.inl.inj (congrArg (fun t : Triple v len => t.1) equal)
  have uniform := uniform_choice (owner F) Sum.inl (fun _ => rfl) bit injective
  have pinBit (i : Fin v) : bit (.inl i) = Y i := by
    have read : Y i = true ↔ bit (.inl i) = true := by
      rw [H.2.2 i]
      constructor
      · intro positive
        exact cycle_bit (separate_left H.2.1 (present (.inl i)) positive rfl)
      · intro value
        simpa only [value] using present (.inl i)
    cases ha : bit (.inl i) <;> cases hb : Y i
    · rfl
    · exact False.elim (Bool.false_ne_true (ha.symm.trans (read.mp hb)))
    · exact False.elim (Bool.false_ne_true (hb.symm.trans (read.mpr ha)))
    · rfl
  intro s
  simpa only [uniform s, pinBit (owner F s)] using present s

private theorem no_empty (H : Solves U F X Y W) (h : Fin m) : 0 < len h := by
  by_contra hn
  have empty : len h = 0 := by omega
  obtain ⟨t,ht,left⟩ := (H.2.1.2.1 (emptyPort h)).mp empty
  rcases mem_board.mp (H.1 ht) with ⟨s,b,rfl⟩ | ⟨i,z,y,_,rfl⟩ |
      ⟨h',j,a,y,_,rfl⟩ <;>
    simp [cycleTrip, pinTrip, clauseTrip, emptyPort, pinPort, clausePort] at left

private theorem leftover_not_cycle (H : Solves U F X Y W)
    (cycles : ∀ s : Slot v len, cycleTrip F s (Y (owner F s)) ∈ W)
    {s r : Slot v len} {b : Bool}
    (on : cycleTrip F r b ∈ W)
    (right : (cycleTrip F r b).2.2 = (s,Y (owner F s))) : False := by
  have sameSlot : r = s := congrArg Prod.fst right
  subst r
  have same := separate_left H.2.1 on (cycles s) rfl
  have bit := cycle_bit same
  have neg : (!b) = Y (owner F s) := congrArg Prod.snd right
  rw [bit] at neg
  cases h : Y (owner F s) <;> simp [h] at neg

private theorem pin_present (H : Solves U F X Y W)
    (cycles : ∀ s : Slot v len, cycleTrip F s (Y (owner F s)) ∈ W) (i : Fin v) :
    (i ∈ U → Y i = X i) ∧ pinTrip (len := len) i (X i) (Y i) ∈ W := by
  obtain ⟨t,ht,right⟩ := H.2.1.2.2.2 (.inl i,Y i)
  rcases mem_board.mp (H.1 ht) with ⟨s,b,rfl⟩ | ⟨r,z,y,pins,rfl⟩ |
      ⟨h,j,a,y,_,rfl⟩
  · exact (leftover_not_cycle H cycles ht right).elim
  · have same : r = i := Sum.inl.inj (congrArg Prod.fst right)
    have bit : y = Y i := congrArg Prod.snd right
    subst r
    subst y
    have sign : z = X i := (H.2.1.2.1 (pinPort i z)).2
      ⟨_,ht,rfl⟩
    subst z
    exact ⟨pins,ht⟩
  · have conflict := congrArg Prod.fst right
    simp [clauseTrip] at conflict

private theorem clause_present (H : Solves U F X Y W)
    (cycles : ∀ s : Slot v len, cycleTrip F s (Y (owner F s)) ∈ W)
    (h : Fin m) (j : Fin (len h)) :
    ∃ a : Fin (len h), Clause.Allowed (fun k => literal F h k (Y (F h k).1)) j a.val ∧
      clauseTrip h j a (Y (F h j).1) ∈ W := by
  obtain ⟨t,ht,right⟩ := H.2.1.2.2.2 (.inr ⟨h,j⟩,Y (F h j).1)
  rcases mem_board.mp (H.1 ht) with ⟨s,b,rfl⟩ | ⟨i,z,y,_,rfl⟩ |
      ⟨h',j',a,y,allowed,rfl⟩
  · exact (leftover_not_cycle H cycles ht right).elim
  · have conflict := congrArg Prod.fst right
    simp [pinTrip] at conflict
  · have same : (⟨h',j'⟩ : Occurrence len) = ⟨h,j⟩ :=
      Sum.inr.inj (congrArg Prod.fst right)
    have sameClause : h' = h := congrArg Sigma.fst same
    subst h'
    have sameIndex : j' = j := eq_of_heq ((Sigma.mk.inj_iff.mp same).2)
    have bit : y = Y (F h j).1 := congrArg Prod.snd right
    subst j'
    subst y
    exact ⟨a,allowed,ht⟩

theorem recover_fills (H : Solves U F X Y W) :
    Satisfies U F X Y ∧
      (∀ i, pinTrip (len := len) i (X i) (Y i) ∈ W) ∧
      ∃ p, Placement F Y p ∧ ∀ h j, clauseTrip h j (p h j) (Y (F h j).1) ∈ W := by
  classical
  have cycles := cycles_present H
  have pins := pin_present H cycles
  choose p hp using clause_present H cycles
  have injective (h : Fin m) : Function.Injective (p h) := by
    intro j k same
    have mid : (clauseTrip (v := v) h j (p h j) (Y (F h j).1)).2.1 =
        (clauseTrip (v := v) h k (p h k) (Y (F h k).1)).2.1 := by
      simp only [clauseTrip,same]
    have equal := separate_middle H.2.1 (hp h j).2 (hp h k).2 mid
    have occ : (⟨h,j⟩ : Occurrence len) = ⟨h,k⟩ :=
      Sum.inr.inj (congrArg (fun t : Triple v len => t.2.2.1) equal)
    exact eq_of_heq ((Sigma.mk.inj_iff.mp occ).2)
  refine ⟨⟨fun i => (pins i).1, ?_⟩,fun i => (pins i).2,
    p,⟨injective,fun h j => (hp h j).1⟩,fun h j => (hp h j).2⟩
  intro h
  obtain ⟨j,hj⟩ := Clause.satisfies (no_empty H h)
    (fun k => literal F h k (Y (F h k).1)) (p h) (injective h) (fun j => (hp h j).1)
  exact ⟨j,of_decide_eq_true hj⟩

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61134

variable {v m : Nat} {len : Fin m → Nat}

abbrev Places (len : Fin m → Nat) := (h : Fin m) → Fin (len h) → Fin (len h)

noncomputable def layout (F : Formula v m len) (X Y : Fin v → Bool) (p : Places len) :
    Slot v len × Bool → Triple v len
  | (s, true) => cycleTrip F s (Y (owner F s))
  | (.inl i, false) => pinTrip i (X i) (Y i)
  | (.inr ⟨h, j⟩, false) => clauseTrip h j (p h j) (Y (F h j).1)

noncomputable def witness (F : Formula v m len) (X Y : Fin v → Bool) (p : Places len) :
    Finset (Triple v len) := by
  classical
  exact Finset.univ.image (layout F X Y p)

theorem layout_mem (F : Formula v m len) (X Y : Fin v → Bool) (p : Places len)
    (s : Slot v len) (b : Bool) : layout F X Y p (s, b) ∈ witness F X Y p := by
  classical
  exact Finset.mem_image.mpr ⟨(s, b), Finset.mem_univ _, rfl⟩

theorem mem_witness {F : Formula v m len} {X Y : Fin v → Bool} {p : Places len} {t : Triple v len} :
    t ∈ witness F X Y p ↔
      (∃ s, t = cycleTrip F s (Y (owner F s))) ∨
      (∃ i, t = pinTrip i (X i) (Y i)) ∨
      (∃ h j, t = clauseTrip h j (p h j) (Y (F h j).1)) := by
  classical
  constructor
  · intro ht
    obtain ⟨⟨s, b⟩, -, rfl⟩ := Finset.mem_image.mp ht
    cases b
    · rcases s with i | ⟨h,j⟩
      · exact Or.inr (Or.inl ⟨i,rfl⟩)
      · exact Or.inr (Or.inr ⟨h,j,rfl⟩)
    · exact Or.inl ⟨s,rfl⟩
  · rintro (⟨s,rfl⟩ | ⟨i,rfl⟩ | ⟨h,j,rfl⟩)
    · exact layout_mem F X Y p s true
    · exact layout_mem F X Y p (.inl i) false
    · exact layout_mem F X Y p (.inr ⟨h,j⟩) false

theorem card_witness_le (F : Formula v m len) (X Y : Fin v → Bool) (p : Places len) :
    (witness F X Y p).card ≤ budget v len := by
  classical
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Slot v len × Bool)))
    (f := layout F X Y p)
  simpa only [witness, Finset.card_univ, Right, card_right] using h

theorem witness_cycle_iff {F : Formula v m len} {X Y : Fin v → Bool} {p : Places len}
    (s : Slot v len) (y : Bool) :
    cycleTrip F s y ∈ witness F X Y p ↔ y = Y (owner F s) := by
  constructor
  · intro ht
    rcases mem_witness.mp ht with ⟨r, eq⟩ | ⟨i, eq⟩ | ⟨h, j, eq⟩
    · have same : s = r := Sum.inl.inj (congrArg Prod.fst eq)
      subst r
      have hbit : (!y) = (!(Y (owner F s))) := congrArg (fun t : Triple v len => t.2.2.2) eq
      cases y <;> cases h : Y (owner F s) <;> simp_all
    · have invalid := congrArg Prod.fst eq
      simp [cycleTrip, pinTrip, pinPort] at invalid
    · have invalid := congrArg Prod.fst eq
      simp [cycleTrip, clauseTrip, clausePort] at invalid
  · rintro rfl
    exact layout_mem F X Y p s true

theorem witness_pin_iff {F : Formula v m len} {X Y : Fin v → Bool} {p : Places len}
    (i : Fin v) (z y : Bool) :
    pinTrip i z y ∈ witness F X Y p ↔ z = X i ∧ y = Y i := by
  constructor
  · intro ht
    rcases mem_witness.mp ht with ⟨s, eq⟩ | ⟨i', eq⟩ | ⟨h,j,eq⟩
    · have invalid := congrArg Prod.fst eq
      simp [pinTrip, pinPort, cycleTrip] at invalid
    · have e : (i,z) = (i', X i') :=
        Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst eq))
      have same : i = i' := congrArg Prod.fst e
      subst i'
      exact ⟨congrArg Prod.snd e, congrArg (fun t : Triple v len => t.2.2.2) eq⟩
    · have invalid := congrArg Prod.fst eq
      simp [pinTrip, pinPort, clauseTrip, clausePort] at invalid
  · rintro ⟨rfl, rfl⟩
    exact layout_mem F X Y p (.inl i) false

theorem witness_clause_iff {F : Formula v m len} {X Y : Fin v → Bool} {p : Places len}
    (h : Fin m) (j a : Fin (len h)) (y : Bool) :
    clauseTrip h j a y ∈ witness F X Y p ↔ y = Y (F h j).1 ∧ a = p h j := by
  constructor
  · intro ht
    rcases mem_witness.mp ht with ⟨s,eq⟩ | ⟨i,eq⟩ | ⟨h',j',eq⟩
    · have invalid := congrArg Prod.fst eq
      simp [clauseTrip, clausePort, cycleTrip] at invalid
    · have invalid := congrArg Prod.fst eq
      simp [clauseTrip, clausePort, pinTrip, pinPort] at invalid
    · have source : (⟨h,j⟩ : Occurrence len) = ⟨h',j'⟩ :=
        Sum.inr.inj (congrArg (fun t : Triple v len => t.2.2.1) eq)
      have hh : h = h' := congrArg Sigma.fst source
      subst h'
      have same : j = j' := eq_of_heq (Sigma.mk.inj_iff.mp source).2
      subst j'
      have dest : (⟨h,a⟩ : Occurrence len) = ⟨h,p h j⟩ :=
        Sum.inr.inj (Sum.inr.inj (congrArg (fun t : Triple v len => t.2.1) eq))
      exact ⟨congrArg (fun t : Triple v len => t.2.2.2) eq,
        eq_of_heq (Sigma.mk.inj_iff.mp dest).2⟩
  · rintro ⟨rfl, rfl⟩
    exact layout_mem F X Y p (.inr ⟨h,j⟩) false

theorem witness_solves {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) {p : Places len} (hp : Placement F Y p) :
    Solves U F X Y (witness F X Y p) := by
  have cyc (s : Slot v len) : cycleTrip F s (Y (owner F s)) ∈ witness F X Y p :=
    layout_mem F X Y p s true
  have pin (i : Fin v) : pinTrip i (X i) (Y i) ∈ witness F X Y p :=
    layout_mem F X Y p (.inl i) false
  have fill (h : Fin m) (j : Fin (len h)) : clauseTrip h j (p h j) (Y (F h j).1) ∈ witness F X Y p :=
    layout_mem F X Y p (.inr ⟨h,j⟩) false
  have dest (h : Fin m) : Function.Surjective (p h) := Finite.surjective_of_injective (hp.1 h)
  refine ⟨?_, ⟨card_witness_le F X Y p, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    apply mem_board.mpr
    rcases mem_witness.mp ht with ⟨s,rfl⟩ | ⟨i,rfl⟩ | ⟨h,j,rfl⟩
    · exact Or.inl ⟨s,_,rfl⟩
    · exact Or.inr (Or.inl ⟨i,_,_,sat.1 i,rfl⟩)
    · exact Or.inr (Or.inr ⟨h,j,p h j,_,hp.2 h j,rfl⟩)
  · intro a
    constructor
    · intro ha
      rcases a with s | (⟨i,z⟩ | (⟨h,a⟩ | h))
      · exact ⟨_,cyc s,rfl⟩
      · change z = X i at ha
        exact ⟨_,pin i,by rw [ha]; rfl⟩
      · obtain ⟨j,hj⟩ := dest h a
        exact ⟨_,fill h j,by rw [show (clauseTrip h j (p h j) (Y (F h j).1)).1 =
          clausePort ⟨h,p h j⟩ from rfl, hj]; rfl⟩
      · obtain ⟨j,-⟩ := sat.2 h
        change len h = 0 at ha
        exact (by have := j.isLt; omega)
    · rintro ⟨t,ht,rfl⟩
      rcases mem_witness.mp ht with ⟨s,rfl⟩ | ⟨i,rfl⟩ | ⟨h,j,rfl⟩ <;> trivial
  · rintro (s | (i | ⟨h,a⟩))
    · have surj := Finite.surjective_of_injective
        (uniform_choice_injective (owner F) Sum.inl (fun _ => rfl) Y)
      obtain ⟨s', hs'⟩ := surj s
      exact ⟨_,cyc s',congrArg Sum.inl hs'⟩
    · exact ⟨_,pin i,rfl⟩
    · obtain ⟨j,hj⟩ := dest h a
      exact ⟨_,fill h j,by change Sum.inr (Sum.inr (⟨h,p h j⟩ : Occurrence len)) = _; rw [hj]⟩
  · rintro ⟨s,b⟩
    by_cases he : b = Y (owner F s)
    · rcases s with i | ⟨h,j⟩
      · exact ⟨_,pin i,by rw [he]; rfl⟩
      · exact ⟨_,fill h j,by rw [he]; rfl⟩
    · have other : b = !(Y (owner F s)) := by cases b <;> cases h : Y (owner F s) <;> simp_all
      exact ⟨_,cyc s,by rw [other]; rfl⟩
  · intro i
    exact eq_comm.trans (witness_cycle_iff (.inl i) true).symm

private theorem some_literal {U : Finset (Fin v)} (F : Formula v m len)
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) (h : Fin m) :
    ∃ j, literal F h j (Y (F h j).1) = true := by
  simpa [literal] using sat.2 h

noncomputable def canonical {U : Finset (Fin v)} (F : Formula v m len)
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) : Places len :=
  fun h => PEqualNP.Outside.L_meta_61135.Clause.loc (some_literal F sat h)

theorem canonical_placement {U : Finset (Fin v)} (F : Formula v m len)
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) : Placement F Y (canonical F sat) :=
  ⟨fun h => PEqualNP.Outside.L_meta_61135.Clause.loc_injective (some_literal F sat h),
    fun h j => PEqualNP.Outside.L_meta_61135.Clause.loc_allowed (some_literal F sat h) j⟩

noncomputable def selected {U : Finset (Fin v)} (F : Formula v m len)
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) : Finset (Triple v len) :=
  witness F X Y (canonical F sat)

theorem selected_solves {U : Finset (Fin v)} (F : Formula v m len)
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) : Solves U F X Y (selected F sat) :=
  witness_solves sat (canonical_placement F sat)

theorem selected_cycle_mem {U : Finset (Fin v)} (F : Formula v m len) {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) (s : Slot v len) (y : Bool) :
    cycleTrip F s y ∈ selected F sat ↔ y = Y (owner F s) :=
  witness_cycle_iff s y

theorem selected_pin_mem {U : Finset (Fin v)} (F : Formula v m len) {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) (i : Fin v) (z y : Bool) :
    pinTrip i z y ∈ selected F sat ↔ z = X i ∧ y = Y i :=
  witness_pin_iff i z y

private theorem loc_matches {d : Nat} {l : Fin d → Bool} (hl : ∃ k, l k = true)
    (j a : Fin d) (valid : Clause.Allowed l j a.val) :
    a = PEqualNP.Outside.L_meta_61135.Clause.loc hl j ↔
    if 0 < j.val ∧ a.val = j.val then ∃ k : Fin d, k.val < j.val ∧ l k = true
    else ¬ ∃ k : Fin d, k.val < j.val ∧ l k = true := by
  rcases valid with ⟨zero, hit⟩ | ⟨bound, next, miss⟩ | ⟨pos, same⟩
  · rw [ite_eq_right (by omega), Fin.ext_iff, zero, eq_comm,
      PEqualNP.Outside.L_meta_61135.Clause.loc_zero_iff, hit]
    simp
  · rw [ite_eq_right (by omega), Fin.ext_iff, next, eq_comm,
      PEqualNP.Outside.L_meta_61135.Clause.loc_succ_iff, miss]
    simp
  · rw [ite_eq_left ⟨pos, same⟩, Fin.ext_iff, same, eq_comm]
    exact PEqualNP.Outside.L_meta_61135.Clause.loc_self_iff hl j pos

theorem selected_clause_mem {U : Finset (Fin v)} (F : Formula v m len) {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) (h : Fin m) (j a : Fin (len h)) (y : Bool)
    (valid : Clause.Allowed (fun _ => literal F h j y) j a.val) :
    clauseTrip h j a y ∈ selected F sat ↔
    y = Y (F h j).1 ∧
      (if 0 < j.val ∧ a.val = j.val then
        ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (Y (F h k).1) = true
      else ¬ ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (Y (F h k).1) = true) := by
  rw [selected, witness_clause_iff]
  apply and_congr_right
  intro eq
  subst y
  exact loc_matches (some_literal F sat h) j a valid

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61134

variable {v m : Nat} {len : Fin m → Nat}

theorem solves_requires_sat {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (Triple v len)} (ok : Solves U F X Y W) : Satisfies U F X Y :=
  (recover_fills ok).1

theorem solves_iff_selected {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) (W : Finset (Triple v len)) :
    Solves U F X Y W ↔ W = selected F sat := by
  constructor
  · intro ok
    obtain ⟨_, pins, p, places, fills⟩ := recover_fills ok
    have eq : p = canonical F sat := by
      funext h
      let l (j : Fin (len h)) := literal F h j (Y (F h j).1)
      obtain ⟨j, hit⟩ := sat.2 h
      have someTrue : ∃ j, l j = true := ⟨j, by simp only [l, literal, decide_eq_true_eq, hit]⟩
      obtain ⟨_, _, same⟩ := Clause.exists_unique (Nat.zero_lt_of_lt j.isLt) l someTrue
      exact (same _ ⟨places.1 h, places.2 h⟩).trans
        (same _ ⟨(canonical_placement F sat).1 h, (canonical_placement F sat).2 h⟩).symm
    subst p
    have sub : selected F sat ⊆ W := by
      intro t ht
      change t ∈ witness F X Y (canonical F sat) at ht
      rcases mem_witness.mp ht with ⟨s,rfl⟩ | ⟨i,rfl⟩ | ⟨h,j,rfl⟩
      · exact cycles_present ok s
      · exact pins i
      · exact fills h j
    exact (Finset.eq_of_subset_of_card_le sub (by
      rw [cover_card ok.2.1, cover_card (selected_solves F sat).2.1])).symm
  · rintro rfl
    exact selected_solves F sat

noncomputable def solutions (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool) :
    Finset (Finset (Triple v len)) := by
  classical
  exact (Board U F).powerset.filter (Solves U F X Y)

theorem mem_solutions {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (Triple v len)} : W ∈ solutions U F X Y ↔ Solves U F X Y W := by
  classical
  simp only [solutions, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1,h⟩⟩

theorem count_solutions (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool) :
    letI : Decidable (Satisfies U F X Y) := Classical.propDecidable _
    (solutions U F X Y).card = if Satisfies U F X Y then 1 else 0 := by
  classical
  by_cases sat : Satisfies U F X Y
  · rw [ite_eq_left sat]
    have eq : solutions U F X Y = {selected F sat} := by
      ext W
      rw [mem_solutions, Finset.mem_singleton, solves_iff_selected sat]
    rw [eq, Finset.card_singleton]
  · rw [ite_eq_right sat]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro W h
    exact sat (solves_requires_sat (mem_solutions.mp h))

/-- One fixed board for every pin assignment, with occurrence-sized parts and exactly one
covering set per satisfying extension. List witnesses all have the same cardinality. -/
theorem sparse_encoding (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Fintype.card (Left v len) + Fintype.card (Middle v len) + Fintype.card (Right v len) =
      7*v + 6*occurrences len + m ∧
    (Board U F).card ≤ 6 * slots v len ∧
    (∀ X Y, (solutions U F X Y).card = if Satisfies U F X Y then 1 else 0) ∧
    ∀ X Y W, Solves U F X Y W → W.card = budget v len := by
  classical
  exact ⟨card_parts, board_card U F, count_solutions U F, fun _ _ _ h => cover_card h.2.1⟩

end PEqualNP.SparseTriples

-- The scheduling and gate composition proofs adapt ovolee37's L-clb-068 from pull request 38901.
-- This reusable extraction is from the accepted L-meta-61135 (PR 66397).
-- The original sources use the project's Apache-2.0 license.

namespace PEqualNP.Outside.L_meta_61135.Compiler

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

abbrev Sig (v : Nat) := (Fin v → Bool) → Bool

def input {v : Nat} (X : Fin v → Bool) : List Bool := List.ofFn X ++ [false, true]

def Scheduled (v k : Nat) (S : Set (Sig v)) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack (v+2) ⟨gs,0⟩ ∧ FanInTwo ⟨gs,0⟩ ∧
    ∀ f ∈ S, ∃ i : Nat, i < v+2+k ∧
      ∀ X, ((Circuit.mk gs 0).wires (input X)).getD i false = f X

private theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem restrict {v k : Nat} {S T : Set (Sig v)} (h : Scheduled v k S)
    (sub : T ⊆ S) : Scheduled v k T := by
  obtain ⟨gs, hg, hr, hf, hw⟩ := h
  exact ⟨gs, hg, hr, hf, fun a ha => hw a (sub ha)⟩

private theorem realizeDeps {v k : Nat} {S : Set (Sig v)} {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : Nat, i < v+2+k ∧
      ∀ X, ((Circuit.mk gs 0).wires (input X)).getD i false = a X)
    (deps : List (Sig v)) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List Nat, is.length = deps.length ∧ (∀ i ∈ is, i < v+2+k) ∧
      ∀ X : Fin v → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (input X)).getD i false) =
          deps.map (fun a => a X) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun X => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval X, hvals X]

private theorem push {v k : Nat} {S : Set (Sig v)}
    (h : Scheduled v k S) (op : GateOp) (deps : List (Sig v)) (out : Sig v)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ X, out X = op.eval (deps.map fun a => a X)) :
    Scheduled v (k + 1) (insert out S) := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (X : Fin v → Bool) :
      ((Circuit.mk gs 0).wires (input X)).length = v+2+k := by
    rw [wireLength]
    simp [input, hgs]
  have hsnoc (X : Fin v → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (input X) =
        (Circuit.mk gs 0).wires (input X) ++ [out X] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (input X) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (input X)).getD i false)] =
        (Circuit.mk gs 0).wires (input X) ++ [out X]
    rw [hvalues X, hval X]
  refine ⟨gs ++ [g], by simp [hgs], ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases earlier : j < gs.length
    · rw [List.getD_append _ _ _ _ earlier] at hi
      exact hr j earlier i hi
    · have heq : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    change g' ∈ gs ++ [g] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · have heq : g' = g := List.mem_singleton.mp hg'
      subst g'
      refine ⟨hop, ?_⟩
      change is.length ≤ 2
      simpa only [his] using hlen
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨v+2+k, by omega, fun X => ?_⟩
      rw [hsnoc X, List.getD_append_right _ _ _ _ (by simp [hlength X])]
      simp [hlength X]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun X => ?_⟩
      rw [hsnoc X, List.getD_append _ _ _ _ (by simpa [hlength X] using hi), hval' X]

def Build {v : Nat} (A B : Set (Sig v)) (cost : Nat) : Prop :=
  True ∧ (∀ {k S}, Scheduled v k S → A ⊆ S → ∃ c ≤ cost, Scheduled v (k+c) (S ∪ B))

theorem Build.run {v : Nat} {A B : Set (Sig v)} {b k S} (H : Build A B b)
    (HS : Scheduled v k S) (hA : A ⊆ S) : ∃ c ≤ b, Scheduled v (k+c) (S ∪ B) :=
  H.2 HS hA

theorem idle {v : Nat} {A B : Set (Sig v)} (h : B ⊆ A) : Build A B 0 := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  refine ⟨0, Nat.le_refl _, ?_⟩
  simpa [Set.union_eq_left.mpr (h.trans hA)] using HS

theorem relax {v : Nat} {A B C D : Set (Sig v)} {b d : Nat}
    (H : Build A B b) (hA : A ⊆ C) (hB : D ⊆ B) (h : b ≤ d) : Build C D d := by
  refine ⟨trivial, ?_⟩
  intro k S HS hC
  obtain ⟨c, hc, HS'⟩ := H.run HS (hA.trans hC)
  exact ⟨c, hc.trans h, restrict HS' (Set.union_subset_union le_rfl hB)⟩

theorem seq {v : Nat} {A B C : Set (Sig v)} {b c : Nat}
    (H : Build A B b) (J : Build (A ∪ B) C c) : Build A (B ∪ C) (b+c) := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  obtain ⟨d, hd, K⟩ := H.run HS hA
  obtain ⟨e, he, K'⟩ := J.run K (Set.union_subset_union hA le_rfl)
  exact ⟨d+e, Nat.add_le_add hd he, by simpa [Nat.add_assoc, Set.union_assoc] using K'⟩

private theorem one {v : Nat} {A : Set (Sig v)} (op : GateOp) (deps : List (Sig v))
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : deps.length ≤ 2)
    (hd : ∀ g ∈ deps, g ∈ A) (f : Sig v)
    (hv : ∀ X, f X = op.eval (deps.map fun g => g X)) : Build A {f} 1 := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  refine ⟨1, le_rfl, ?_⟩
  have h := push HS op deps f hop hlen (fun g hg => hA (hd g hg)) hv
  rw [Set.insert_eq] at h
  exact restrict h (fun g hg => hg.elim Or.inr Or.inl)

def ban {v : Nat} (f g : Sig v) : Sig v := fun X => f X && g X

def bor {v : Nat} (f g : Sig v) : Sig v := fun X => f X || g X

def bnt {v : Nat} (f : Sig v) : Sig v := fun X => !f X

theorem andG {v : Nat} {A : Set (Sig v)} {f g : Sig v} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {ban f g} 1 :=
  one .and [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (ban f g)
    (by simp [GateOp.eval, ban])

theorem orG {v : Nat} {A : Set (Sig v)} {f g : Sig v} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {bor f g} 1 :=
  one .or [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (bor f g)
    (by simp [GateOp.eval, bor])

theorem notG {v : Nat} {A : Set (Sig v)} {f : Sig v} (hf : f ∈ A) :
    Build A {bnt f} 1 :=
  one .not [f] (by simp) (by simp) (by simpa using hf) (bnt f) (by simp [GateOp.eval, bnt])

private theorem listSets {v : Nat} {ι : Type*} {A : Set (Sig v)} (xs : List ι)
    (F : ι → Set (Sig v)) (c : Nat) (H : ∀ a ∈ xs, Build A (F a) c) :
    Build A {f | ∃ a ∈ xs, f ∈ F a} (xs.length * c) := by
  induction xs with
  | nil =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp)
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ F a) Set.subset_union_left le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_
    · rintro f ⟨b, hb, hf⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl hf
      · exact Or.inr ⟨b, hb, hf⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

theorem finSets {v k : Nat} {A : Set (Sig v)} (F : Fin k → Set (Sig v)) (c : Nat)
    (H : ∀ i, Build A (F i) c) : Build A (⋃ i, F i) (k * c) := by
  have h := listSets (List.finRange k) F c (fun i _ => H i)
  rw [List.length_finRange] at h
  refine relax h le_rfl ?_ le_rfl
  intro f hf
  obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp hf
  exact ⟨i, List.mem_finRange i, hfi⟩

theorem finG {v k : Nat} {A : Set (Sig v)} (F : Fin k → Sig v) (c : Nat)
    (H : ∀ i, Build A {F i} c) : Build A (Set.range F) (k * c) := by
  refine relax (finSets (fun i => {F i}) c H) le_rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact Set.mem_iUnion.mpr ⟨i, rfl⟩

end PEqualNP.Outside.L_meta_61135.Compiler

namespace PEqualNP.Outside.L_meta_61135

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

def Admissible (v g : Nat) (C : Circuit) : Prop :=
  FanInTwo C ∧ ReadsBack (v+2) C ∧ C.output < v+2+C.size ∧ C.size ≤ g

def BitCircuit {v : Nat} (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C, Admissible v g C ∧ ∃ tap : Fin v → Fin (v+2+C.size),
    ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i

end PEqualNP.Outside.L_meta_61135

namespace PEqualNP.Outside.L_meta_61135.Inputs

open PEqualNP.CircuitLowerBounds
open Compiler

def raw {v : Nat} (i : Fin v) : Sig v := fun X => X i

def assigned {v : Nat} (f : (Fin v → Bool) → Fin v → Bool) (i : Fin v) : Sig v :=
  fun X => f X i

def constSignal {v : Nat} (b : Bool) : Sig v := fun _ => b

def basis {v : Nat} (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  Set.range raw ∪ (Set.range (assigned f) ∪ Set.range constSignal)

theorem wire_prefix (C : Circuit) (w : List Bool) {i : Nat} (hi : i < w.length) :
    (C.wires w).getD i false = w.getD i false := by
  rcases C with ⟨gs, out⟩
  unfold Circuit.wires
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    · exact List.getD_append _ _ _ _ hi
    · simp only [List.length_append, List.length_singleton]
      omega

theorem seed_basis_wires {v : Nat} {f : (Fin v → Bool) → Fin v → Bool} {C : Circuit}
    (tap : Fin v → Fin (v+2+C.size))
    (he : ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i) :
    ∀ signal ∈ basis f, ∃ i : Nat, i < v+2+C.size ∧
      ∀ X, (C.wires (Compiler.input X)).getD i false = signal X := by
  intro s hs
  rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨i.val, by have := i.isLt; omega, fun X => ?_⟩
    have before : i.val < (Compiler.input X).length := by
      simp only [Compiler.input, List.length_append, List.length_ofFn]
      have := i.isLt
      omega
    rw [wire_prefix _ _ before]
    change (List.ofFn X ++ [false, true]).getD i.val false = X i
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn]
  · exact ⟨(tap i).val, (tap i).isLt, fun X => he X i⟩
  · have bit_lt : b.toNat < 2 := by cases b <;> decide
    refine ⟨v+b.toNat, by omega, fun X => ?_⟩
    have before : v+b.toNat < (Compiler.input X).length := by
      simpa [Compiler.input] using Nat.add_lt_add_left bit_lt v
    rw [wire_prefix _ _ before]
    change (List.ofFn X ++ [false, true]).getD (v+b.toNat) false = b
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
    cases b <;> rfl

theorem seed {v g : Nat} {f : (Fin v → Bool) → Fin v → Bool} {C : Circuit}
    (ok : Admissible v g C) (tap : Fin v → Fin (v+2+C.size))
    (he : ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i) :
    Compiler.Scheduled v C.size (basis f) := by
  refine ⟨C.gates, rfl, ok.2.1, ok.1, ?_⟩
  exact seed_basis_wires tap he

end PEqualNP.Outside.L_meta_61135.Inputs

namespace PEqualNP.Outside.L_meta_61135.Scan

open PEqualNP.Outside.L_meta_61135.Compiler

def prefixSignal {v k : Nat} (L : Fin k → Sig v) : Nat → Sig v
  | 0 => fun _ => false
  | n + 1 => if h : n < k then bor (prefixSignal L n) (L ⟨n,h⟩) else prefixSignal L n

theorem prefix_true {v k : Nat} (L : Fin k → Sig v) (n : Nat) (x : Fin v → Bool) :
    prefixSignal L n x = true ↔ ∃ i : Fin k, i.val < n ∧ L i x = true := by
  induction n with
  | zero => simp [prefixSignal]
  | succ n ih =>
      by_cases hn : n < k
      · rw [prefixSignal, dite_eq_left hn]
        change (prefixSignal L n x || L ⟨n,hn⟩ x) = true ↔ _
        rw [Bool.or_eq_true, ih]
        constructor
        · rintro (⟨i,hi,hit⟩ | hit)
          · exact ⟨i, by omega, hit⟩
          · exact ⟨⟨n,hn⟩, Nat.lt_succ_self _, hit⟩
        · rintro ⟨i,hi,hit⟩
          by_cases before : i.val < n
          · exact Or.inl ⟨i,before,hit⟩
          · have same : i = (⟨n,hn⟩ : Fin k) := by
              apply Fin.ext
              change i.val = n
              omega
            exact Or.inr (same ▸ hit)
      · rw [prefixSignal, dite_eq_right hn, ih]
        constructor
        · rintro ⟨i,hi,hit⟩
          exact ⟨i, by omega, hit⟩
        · rintro ⟨i,_,hit⟩
          exact ⟨i, by have := i.isLt; omega, hit⟩

private def through {v k : Nat} (L : Fin k → Sig v) (n : Nat) : Set (Sig v) :=
  {f | ∃ j : Nat, j ≤ n ∧ f = prefixSignal L j}

private theorem build_through {v k : Nat} (L : Fin k → Sig v) {A : Set (Sig v)}
    (hf : ∀ i, L i ∈ A) (hfalse : (fun _ => false) ∈ A) :
    ∀ n ≤ k, Build A (through L n) n := by
  intro n
  induction n with
  | zero =>
      intro _
      apply idle
      rintro _ ⟨j,hj,rfl⟩
      have jzero : j = 0 := by omega
      simpa [jzero, prefixSignal] using hfalse
  | succ n ih =>
      intro hn
      have hit : n < k := by omega
      have prior : Build A (through L n) n := ih (by omega)
      have inStock : prefixSignal L n ∈ A ∪ through L n := Or.inr ⟨n,le_rfl,rfl⟩
      have nextGate := orG (A := A ∪ through L n) inStock (Or.inl (hf ⟨n,hit⟩))
      have nextEq : prefixSignal L (n+1) = bor (prefixSignal L n) (L ⟨n,hit⟩) := by
        rw [prefixSignal, dite_eq_left hit]
      rw [← nextEq] at nextGate
      refine relax (seq prior nextGate) le_rfl ?_ le_rfl
      rintro _ ⟨j,hj,rfl⟩
      by_cases earlier : j ≤ n
      · exact Or.inl ⟨j,earlier,rfl⟩
      · have last : j = n+1 := by omega
        exact Or.inr (congrArg (prefixSignal L) last)

theorem plan {v k : Nat} (L : Fin k → Sig v) {A : Set (Sig v)}
    (hf : ∀ i, L i ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A ({f | ∃ i : Fin k, f = prefixSignal L i.val} ∪
      {f | ∃ i : Fin k, f = bnt (prefixSignal L i.val)}) (2*k) := by
  have positives := build_through L hf hfalse (k-1) (by omega)
  let neg (i : Fin k) : Sig v := bnt (prefixSignal L i.val)
  have negatives : Build (A ∪ through L (k-1)) (Set.range neg) (k*1) := by
    apply finG neg 1
    intro i
    exact notG (Or.inr ⟨i.val, by have := i.isLt; omega, rfl⟩)
  refine relax (seq positives negatives) le_rfl ?_ (by omega)
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact Or.inl ⟨i.val, by have := i.isLt; omega, rfl⟩
  · exact Or.inr ⟨i,rfl⟩

end PEqualNP.Outside.L_meta_61135.Scan

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61135.Compiler

private theorem listSets_varCost {v : Nat} {ι : Type*} {A : Set (Sig v)}
    (xs : List ι) (B : ι → Set (Sig v)) (cost : ι → Nat)
    (plan : ∀ i ∈ xs, Build A (B i) (cost i)) :
    Build A {f | ∃ i ∈ xs, f ∈ B i} (xs.map cost).sum := by
  induction xs with
  | nil =>
    exact idle (by simp)
  | cons i xs ih =>
    have first := plan i List.mem_cons_self
    have rest := ih (fun j hj => plan j (List.mem_cons_of_mem i hj))
    have after := relax rest (C := A ∪ B i) Set.subset_union_left le_rfl le_rfl
    refine relax (seq first after) le_rfl ?_ (by simp)
    rintro f ⟨j, hj, hf⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inl hf
    · exact Or.inr ⟨j, hj, hf⟩

theorem finSets_varCost {v k : Nat} {A : Set (Sig v)}
    (B : Fin k → Set (Sig v)) (cost : Fin k → Nat)
    (plan : ∀ i, Build A (B i) (cost i)) :
    Build A (⋃ i, B i) (∑ i, cost i) := by
  have h := listSets_varCost (List.finRange k) B cost (fun i _ => plan i)
  rw [← Fin.sum_univ_def] at h
  refine relax h le_rfl ?_ le_rfl
  intro f hf
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
  exact ⟨i, List.mem_finRange i, hi⟩

theorem image_flags {v : Nat} {α : Type*} [Fintype α] {A : Set (Sig v)}
    (F : α → Sig v) (cost : Nat) (plan : ∀ a, Build A {F a} cost) :
    Build A (Set.range F) (Fintype.card α * cost) := by
  classical
  let e := (Fintype.equivFin α).symm
  refine relax (finG (F ∘ e) cost (fun i => plan (e i))) le_rfl ?_ le_rfl
  rintro _ ⟨a, rfl⟩
  obtain ⟨i, hi⟩ := e.surjective a
  exact ⟨i, congrArg F hi⟩

open PEqualNP.Outside.L_meta_61135.Scan

def sparsePrefixes {v k : Nat} (L : Fin k → Sig v) : Set (Sig v) :=
  {f | ∃ i : Fin k, f = prefixSignal L i.val} ∪
    {f | ∃ i : Fin k, f = bnt (prefixSignal L i.val)}

theorem sparseScans {v m : Nat} (k : Fin m → Nat) (L : ∀ h, Fin (k h) → Sig v)
    {A : Set (Sig v)} (hL : ∀ h i, L h i ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A (⋃ h, sparsePrefixes (L h)) (2 * ∑ h, k h) := by
  rw [Finset.mul_sum]
  exact finSets_varCost (fun h => sparsePrefixes (L h)) (fun h => 2 * k h)
    (fun h => plan (L h) (hL h) hfalse)

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs
open PEqualNP.Outside.L_meta_61135.Scan

variable {v m : Nat} {len : Fin m → Nat}

noncomputable def WireList (C : Circuit) (tap : Triple v len → Fin (v+2+C.size))
    (X : Fin v → Bool) : Finset (Triple v len) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun t => (C.wires (input X)).getD (tap t).val false = true)

theorem mem_wireList {C : Circuit} {tap : Triple v len → Fin (v+2+C.size)}
    {X : Fin v → Bool} {t : Triple v len} :
    t ∈ WireList C tap X ↔ (C.wires (input X)).getD (tap t).val false = true := by
  unfold WireList
  simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_univ, true_and]

def ListCircuit (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C, Admissible v g C ∧ ∃ tap : Triple v len → Fin (v+2+C.size),
    ∀ X, Solves U F X (f X) (WireList C tap X)

theorem lists_to_bits {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat}
    (h : ListCircuit U F f g) : BitCircuit f g := by
  obtain ⟨C, ok, tap, hsolves⟩ := h
  refine ⟨C, ok, fun i => tap (cycleTrip F (.inl i) true), fun X i => ?_⟩
  exact Bool.eq_iff_iff.mpr (mem_wireList.symm.trans ((hsolves X).2.2 i).symm)

private def sign (s : Sig v) (b : Bool) : Sig v := if b then s else bnt s

private theorem sign_true (s : Sig v) (b : Bool) (X : Fin v → Bool) :
    sign s b X = true ↔ b = s X := by
  cases b <;> cases hs : s X <;> simp [sign, bnt, hs]

private def signs (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  Set.range (fun i => bnt (raw i)) ∪ Set.range (fun i => bnt (assigned f i))

private def signedBasis (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  basis f ∪ signs f

private theorem signs_plan (f : (Fin v → Bool) → Fin v → Bool) :
    Build (basis f) (signs f) (2*v) := by
  have a := finG (fun i : Fin v => bnt (raw i)) 1
    (fun i => notG (A := basis f) (Or.inl ⟨i,rfl⟩))
  have b := finG (fun i : Fin v => bnt (assigned f i)) 1
    (fun i => notG (A := basis f ∪ Set.range (fun i => bnt (raw i)))
      (Or.inl (Or.inr (Or.inl ⟨i,rfl⟩))))
  exact relax (seq a b) le_rfl le_rfl (by omega)

private theorem raw_sign (f : (Fin v → Bool) → Fin v → Bool) (i : Fin v) (b : Bool) :
    sign (raw i) b ∈ signedBasis f := by
  cases b
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inl (Or.inl ⟨i,rfl⟩)

private theorem assigned_sign (f : (Fin v → Bool) → Fin v → Bool) (i : Fin v) (b : Bool) :
    sign (assigned f i) b ∈ signedBasis f := by
  cases b
  · exact Or.inr (Or.inr ⟨i,rfl⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨i,rfl⟩))

private def litSignal (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool)
    (h : Fin m) (j : Fin (len h)) : Sig v := sign (assigned f (F h j).1) (F h j).2

private theorem lit_true (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool)
    (h : Fin m) (j : Fin (len h)) (X : Fin v → Bool) :
    litSignal F f h j X = true ↔ literal F h j (f X (F h j).1) = true := by
  rw [litSignal, sign_true]
  simp [assigned, literal, eq_comm]

private def scans (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  ⋃ h, sparsePrefixes (litSignal F f h)

private def stock (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  signedBasis f ∪ scans F f

private theorem scans_plan (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) :
    Build (signedBasis f) (scans F f) (2 * occurrences len) :=
  sparseScans len (litSignal F f) (fun h j => assigned_sign f (F h j).1 (F h j).2)
    (Or.inl (Or.inr (Or.inr ⟨false,rfl⟩)))

private def pinSignal (f : (Fin v → Bool) → Fin v → Bool)
    (a : Fin v × Bool × Bool) : Sig v :=
  ban (sign (raw a.1) a.2.1) (sign (assigned f a.1) a.2.2)

private def clauseSignal (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool)
    (a : Occurrence len × Bool × Bool) : Sig v :=
  let h := a.1.1
  let j := a.1.2
  let p := prefixSignal (litSignal F f h) j.val
  ban (sign (assigned f (F h j).1) a.2.1) (sign p a.2.2)

private noncomputable def flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (t : Triple v len) (X : Fin v → Bool) : Bool :=
  @decide (t ∈ selected F (hs X)) (Classical.propDecidable _)

private theorem flag_true {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (t : Triple v len) (X : Fin v → Bool) :
    flag F hs t X = true ↔ t ∈ selected F (hs X) := by
  unfold flag
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private def flags {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X)) : Set (Sig v) :=
  {s | ∃ t ∈ Board U F, s = flag F hs t}

private theorem cycle_flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (s : Slot v len) (y : Bool) :
    flag F hs (cycleTrip F s y) = sign (assigned f (owner F s)) y := by
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [flag_true, selected_cycle_mem F (hs X), sign_true, assigned]

private theorem pin_flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (i : Fin v) (z y : Bool) :
    flag F hs (pinTrip i z y) = pinSignal f (i,z,y) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [flag_true, selected_pin_mem F (hs X)]
  simp only [pinSignal, ban, Bool.and_eq_true, sign_true, raw, assigned]

private theorem clause_flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (h : Fin m) (j a : Fin (len h)) (y : Bool)
    (valid : PEqualNP.Outside.L_meta_61134.Clause.Allowed (fun _ => literal F h j y) j a.val) :
    flag F hs (clauseTrip h j a y) = clauseSignal F f (⟨h,j⟩,y,decide (0 < j.val ∧ a.val = j.val)) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [flag_true, selected_clause_mem F (hs X) h j a y valid]
  have pref : prefixSignal (litSignal F f h) j.val X = true ↔
      ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := by
    simp only [prefix_true, lit_true]
  have prefNeg : bnt (prefixSignal (litSignal F f h) j.val) X = true ↔
      ¬ ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := by
    change (!(prefixSignal (litSignal F f h) j.val X)) = true ↔ _
    rw [Bool.not_eq_true']
    constructor
    · intro falseValue hit
      have trueValue := pref.mpr hit
      rw [falseValue] at trueValue
      contradiction
    · intro miss
      cases value : prefixSignal (litSignal F f h) j.val X with
      | false => rfl
      | true => exact (miss (pref.mp value)).elim
  have assignedBit : sign (assigned f (F h j).1) y X = true ↔ y = f X (F h j).1 :=
    sign_true (assigned f (F h j).1) y X
  have earlier : sign (prefixSignal (litSignal F f h) j.val) true X = true ↔
      ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := pref
  have noEarlier : sign (prefixSignal (litSignal F f h) j.val) false X = true ↔
      ¬ ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := prefNeg
  by_cases stay : 0 < j.val ∧ a.val = j.val
  · have guard : decide (0 < j.val ∧ a.val = j.val) = true := by simp [stay]
    simp only [ite_eq_left stay, clauseSignal, ban, Bool.and_eq_true, assignedBit, guard, earlier]
  · have guard : decide (0 < j.val ∧ a.val = j.val) = false := by simp [stay]
    simp only [ite_eq_right stay, clauseSignal, ban, Bool.and_eq_true, assignedBit, guard, noEarlier]

private theorem candidate_plan (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) :
    Build (stock F f)
      (stock F f ∪ (Set.range (pinSignal f) ∪ Set.range (clauseSignal F f))) (4 * slots v len) := by
  classical
  let A := stock F f
  have pins : Build A (Set.range (pinSignal f)) (4*v) := by
    refine relax (image_flags (A := A) (pinSignal f) 1 (fun ⟨i,z,y⟩ => ?_)) le_rfl le_rfl ?_
    · exact andG (Or.inl (raw_sign f i z)) (Or.inl (assigned_sign f i y))
    · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      omega
  have clauses : Build A (Set.range (clauseSignal F f)) (4*occurrences len) := by
    refine relax (image_flags (A := A) (clauseSignal F f) 1 (fun ⟨⟨h,j⟩,y,b⟩ => ?_)) le_rfl le_rfl ?_
    · apply andG (Or.inl (assigned_sign f (F h j).1 y))
      apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨h,?_⟩
      cases b
      · exact Or.inr ⟨j,rfl⟩
      · exact Or.inl ⟨j,rfl⟩
    · simp only [Fintype.card_prod, Fintype.card_bool, card_occurrences]
      omega
  have filled := seq pins (relax clauses (C := A ∪ Set.range (pinSignal f))
    Set.subset_union_left le_rfl le_rfl)
  have keep : Build A A 0 := idle le_rfl
  refine relax (seq keep (relax filled (C := A ∪ A) Set.subset_union_left le_rfl le_rfl))
    le_rfl le_rfl (by unfold slots; omega)

private theorem flags_plan {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X)) :
    Build (stock F f) (flags F hs) (4 * slots v len) := by
  refine relax (candidate_plan F f) le_rfl ?_ le_rfl
  rintro _ ⟨t,ht,rfl⟩
  rcases mem_board.mp ht with ⟨s,y,rfl⟩ | ⟨i,z,y,_,rfl⟩ | ⟨h,j,a,y,valid,rfl⟩
  · rw [cycle_flag]
    exact Or.inl (Or.inl (assigned_sign f (owner F s) y))
  · rw [pin_flag]
    exact Or.inr (Or.inl ⟨(i,z,y),rfl⟩)
  · rw [clause_flag F hs h j a y valid]
    exact Or.inr (Or.inr ⟨_,rfl⟩)

private theorem transfer_plan {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X)) :
    Build (basis f) (flags F hs) (6 * slots v len) := by
  have prebuilt := seq (signs_plan f) (scans_plan F f)
  have last := relax (flags_plan F hs)
    (show stock F f ⊆ basis f ∪ (signs f ∪ scans F f) by
      rw [stock, signedBasis, Set.union_assoc]) le_rfl le_rfl
  exact relax (seq prebuilt last) le_rfl Set.subset_union_right (by unfold slots; omega)

theorem bits_to_lists {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat}
    (hs : ∀ X, Satisfies U F X (f X)) (h : BitCircuit f g) :
    ListCircuit U F f (g+6*slots v len) := by
  classical
  obtain ⟨C,ok,tap,he⟩ := h
  have seeded := seed ok tap he
  obtain ⟨cost,hcost,gs,hgs,back,fan,signals⟩ := (transfer_plan F hs).run seeded le_rfl
  let C' : Circuit := ⟨gs,0⟩
  have hsize : C'.size = C.size + cost := hgs
  have ad : Admissible v (g+6*slots v len) C' := by
    have hg := ok.2.2.2
    refine ⟨fan,back,?_,?_⟩
    · change 0 < v+2+C'.size
      omega
    · omega
  have representative (t : Triple v len) : ∃ w : Fin (v+2+C'.size),
      ∀ X, (C'.wires (input X)).getD w.val false = flag F hs t X := by
    by_cases ht : t ∈ Board U F
    · obtain ⟨i,hi,correct⟩ := signals (flag F hs t) (Or.inr ⟨t,ht,rfl⟩)
      exact ⟨⟨i,by omega⟩,correct⟩
    · have constant : constSignal (v:=v) false ∈ basis f := Or.inr (Or.inr ⟨false,rfl⟩)
      obtain ⟨i,hi,correct⟩ := signals _ (Or.inl constant)
      refine ⟨⟨i,by omega⟩,fun X => (correct X).trans ?_⟩
      change false = flag F hs t X
      cases hval : flag F hs t X
      · rfl
      · exact (ht ((selected_solves F (hs X)).1 ((flag_true F hs t X).mp hval))).elim
  choose wires hw using representative
  refine ⟨C',ad,wires,fun X => ?_⟩
  have eq : WireList C' wires X = selected F (hs X) := by
    ext t
    rw [mem_wireList,hw t X,flag_true]
  rw [eq]
  exact selected_solves F (hs X)

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples.PrefixExample

/-- The chain has one initial position and `n` successor positions. -/
def variableCount (n : Nat) : Nat := (n + 1) + (n + 1)

def clauses (n : Nat) : Nat := 2 + n * 3

abbrev ClauseIndex (n : Nat) := Fin 2 ⊕ (Fin n × Fin 3)

def raw {n : Nat} (i : Fin (n + 1)) : Fin (variableCount n) :=
  Fin.castAdd (n + 1) i

def aux {n : Nat} (i : Fin (n + 1)) : Fin (variableCount n) :=
  Fin.natAdd (n + 1) i

def pins (n : Nat) : Finset (Fin (variableCount n)) :=
  Finset.univ.image raw

def clauseIndex (n : Nat) : ClauseIndex n ≃ Fin (clauses n) :=
  (Equiv.sumCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finSumFinEquiv

def clauseLength {n : Nat} : ClauseIndex n → Nat
  | .inl _ => 2
  | .inr (_, c) => if c.val = 2 then 3 else 2

def lengths (n : Nat) (h : Fin (clauses n)) : Nat :=
  clauseLength ((clauseIndex n).symm h)

def literal {n : Nat} (c : ClauseIndex n) (j : Fin (clauseLength c)) :
    Fin (variableCount n) × Bool :=
  match c with
  | .inl k =>
      if j.val = 0 then (raw 0, decide (k.val = 1)) else (aux 0, decide (k.val = 0))
  | .inr (i, k) =>
      if k.val = 0 then
        if j.val = 0 then (aux i.castSucc, false) else (aux i.succ, true)
      else if k.val = 1 then
        if j.val = 0 then (raw i.succ, false) else (aux i.succ, true)
      else if j.val = 0 then (aux i.castSucc, true)
      else if j.val = 1 then (raw i.succ, true)
      else (aux i.succ, false)

def formula (n : Nat) : Formula (variableCount n) (clauses n) (lengths n) :=
  fun h => literal ((clauseIndex n).symm h)

private def Holds {n : Nat} (Y : Fin (variableCount n) → Bool) (c : ClauseIndex n) : Prop :=
  ∃ j : Fin (clauseLength c), Y (literal c j).1 = (literal c j).2

private theorem base_clauses {n : Nat} (Y : Fin (variableCount n) → Bool) :
    (∀ c : Fin 2, Holds Y (.inl c)) ↔ Y (aux 0) = Y (raw 0) := by
  cases ha : Y (aux 0) <;> cases hx : Y (raw 0) <;>
    simp [Holds, literal, clauseLength, Fin.forall_fin_succ, Fin.exists_fin_succ, ha, hx]

private theorem step_clauses {n : Nat} (Y : Fin (variableCount n) → Bool) (i : Fin n) :
    (∀ c : Fin 3, Holds Y (.inr (i, c))) ↔
      Y (aux i.succ) = (Y (aux i.castSucc) || Y (raw i.succ)) := by
  have all_three (P : Fin 3 → Prop) :
      (∀ c, P c) ↔ P 0 ∧ P 1 ∧ P 2 := by
    refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
    rintro ⟨first, second, last⟩ c
    fin_cases c
    · exact first
    · exact second
    · exact last
  have first : Holds Y (.inr (i, 0)) ↔
      Y (aux i.castSucc) = false ∨ Y (aux i.succ) = true := by
    simp [Holds, literal, clauseLength, Fin.exists_fin_succ]
  have second : Holds Y (.inr (i, 1)) ↔
      Y (raw i.succ) = false ∨ Y (aux i.succ) = true := by
    simp [Holds, literal, clauseLength, Fin.exists_fin_succ]
  have last : Holds Y (.inr (i, 2)) ↔
      Y (aux i.castSucc) = true ∨ Y (raw i.succ) = true ∨ Y (aux i.succ) = false := by
    simp [Holds, literal, clauseLength, Fin.exists_fin_succ]
  rw [all_three, first, second, last]
  cases hp : Y (aux i.castSucc) <;> cases hx : Y (raw i.succ) <;>
    cases ha : Y (aux i.succ) <;> simp

theorem satisfies_iff {n : Nat} (X Y : Fin (variableCount n) → Bool) :
    Satisfies (pins n) (formula n) X Y ↔
      (∀ i : Fin (n + 1), Y (raw i) = X (raw i)) ∧
      Y (aux 0) = Y (raw 0) ∧
      ∀ i : Fin n, Y (aux i.succ) = (Y (aux i.castSucc) || Y (raw i.succ)) := by
  constructor
  · intro h
    have allClauses (c : ClauseIndex n) : Holds Y c := by
      have hc := h.2 (clauseIndex n c)
      change Holds Y ((clauseIndex n).symm (clauseIndex n c)) at hc
      simpa only [Equiv.symm_apply_apply] using hc
    refine ⟨?_, (base_clauses Y).mp (fun c => allClauses (.inl c)), ?_⟩
    · intro i
      exact h.1 (raw i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · intro i
      exact (step_clauses Y i).mp (fun c => allClauses (.inr (i, c)))
  · rintro ⟨hp, hb, hs⟩
    constructor
    · intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact hp i
    · intro h
      change Holds Y ((clauseIndex n).symm h)
      rcases (clauseIndex n).symm h with c | ⟨i,c⟩
      · exact (base_clauses Y).mpr hb c
      · exact (step_clauses Y i).mpr (hs i) c

/-- The input modulo operation only matters outside the chain. -/
def prefixValue {n : Nat} (X : Fin (variableCount n) → Bool) : Nat → Bool
  | 0 => X (raw 0)
  | k + 1 => prefixValue X k || X (raw (Fin.ofNat (n + 1) (k + 1)))

def selector {n : Nat} (X : Fin (variableCount n) → Bool) : Fin (variableCount n) → Bool :=
  Fin.addCases (fun i => X (raw i)) (fun i => prefixValue X i.val)

theorem selector_raw {n : Nat} (X : Fin (variableCount n) → Bool) (i : Fin (n + 1)) :
    selector X (raw i) = X (raw i) := by
  simp [selector, raw]

theorem selector_aux {n : Nat} (X : Fin (variableCount n) → Bool) (i : Fin (n + 1)) :
    selector X (aux i) = prefixValue X i.val := by
  unfold selector aux
  rw [Fin.addCases_right]

theorem selector_satisfies {n : Nat} (X : Fin (variableCount n) → Bool) :
    Satisfies (pins n) (formula n) X (selector X) := by
  apply (satisfies_iff X (selector X)).mpr
  refine ⟨selector_raw X, ?_, ?_⟩
  · rw [selector_aux, selector_raw]
    rfl
  · intro i
    rw [selector_aux, selector_aux, selector_raw]
    have index : Fin.ofNat (n + 1) (i.val + 1) = i.succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.succ.isLt
    change (prefixValue X i.val || X (raw (Fin.ofNat (n + 1) (i.val + 1)))) =
      (prefixValue X i.val || X (raw i.succ))
    rw [index]

theorem selector_unique {n : Nat} (X Y : Fin (variableCount n) → Bool)
    (h : Satisfies (pins n) (formula n) X Y) : Y = selector X := by
  obtain ⟨hp, hb, hs⟩ := (satisfies_iff X Y).mp h
  obtain ⟨_, hbase, hstep⟩ := (satisfies_iff X (selector X)).mp (selector_satisfies X)
  have hAux : ∀ i : Fin (n + 1), Y (aux i) = selector X (aux i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hb, hbase, hp, selector_raw]
    | succ i ih =>
      rw [hs i, hstep i, ih, hp, selector_raw]
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact (hp i).trans (selector_raw X i).symm
  · exact hAux i

theorem unique_satisfying_assignment {n : Nat} (X : Fin (variableCount n) → Bool) :
    ∃! Y, Satisfies (pins n) (formula n) X Y :=
  ⟨selector X, selector_satisfies X, fun Y h => selector_unique X Y h⟩

theorem lengths_positive {n : Nat} (h : Fin (clauses n)) : 0 < lengths n h := by
  unfold lengths
  rcases (clauseIndex n).symm h with c | ⟨i,c⟩
  · simp [clauseLength]
  · simp only [clauseLength]
    split <;> decide

theorem occurrences_eq (n : Nat) : occurrences (lengths n) = 7 * n + 4 := by
  unfold occurrences lengths
  calc
    (∑ h : Fin (clauses n), clauseLength ((clauseIndex n).symm h)) =
        ∑ c : ClauseIndex n, clauseLength c :=
      (clauseIndex n).symm.sum_comp _
    _ = 7 * n + 4 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [clauseLength, Fin.sum_univ_three, Nat.mul_comm, Nat.add_comm]

theorem list_lengths (n : Nat) :
    2 * (variableCount n * (clauses n + 1)) = 12 * (n + 1)^2 ∧
      2 * (variableCount n + occurrences (lengths n)) = 18 * (n + 1) - 6 := by
  rw [occurrences_eq]
  constructor
  · unfold variableCount clauses
    ring
  · unfold variableCount
    omega

end PEqualNP.SparseTriples.PrefixExample

namespace PEqualNP.SparseTriples.PrefixExample

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135
open PEqualNP.Outside.L_meta_61135.Compiler

private def seedSignals (n : Nat) : Set (Sig (variableCount n)) :=
  Inputs.basis (fun X => X)

private theorem raw_mem_seed {n : Nat} (i : Fin (variableCount n)) :
    Inputs.raw i ∈ seedSignals n := Or.inl ⟨i, rfl⟩

private def prefixWire (n k : Nat) : Sig (variableCount n) :=
  fun X => prefixValue X k

private def prefixes (n k : Nat) : Set (Sig (variableCount n)) :=
  {f | ∃ j ≤ k, f = prefixWire n j}

private theorem initial (n : Nat) : Scheduled (variableCount n) 0 (seedSignals n) := by
  let C : Circuit := ⟨[], 0⟩
  let tap (i : Fin (variableCount n)) : Fin (variableCount n + 2 + C.size) :=
    ⟨i.val, by have := i.isLt; omega⟩
  have ok : Admissible (variableCount n) 0 C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [C, FanInTwo]
    · simp [C, ReadsBack]
    · simp [C, Circuit.size]
    · simp [C, Circuit.size]
  have value (X : Fin (variableCount n) → Bool) (i : Fin (variableCount n)) :
      (C.wires (input X)).getD (tap i).val false = X i := by
    change (List.ofFn X ++ [false, true]).getD i.val false = X i
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn]
  simpa [C, Circuit.size, seedSignals] using Inputs.seed (f := fun X => X) ok tap value

/-- The first prefix is already an input. Each successor uses a single OR gate. -/
private theorem prefix_plan (n k : Nat) : Build (seedSignals n) (prefixes n k) k := by
  induction k with
  | zero =>
    apply idle
    rintro f ⟨j, hj, rfl⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact raw_mem_seed (raw 0)
  | succ k ih =>
    let i : Fin (n + 1) := Fin.ofNat (n + 1) (k+1)
    have prev : prefixWire n k ∈ seedSignals n ∪ prefixes n k :=
      Or.inr ⟨k, le_rfl, rfl⟩
    have next : Inputs.raw (raw i) ∈ seedSignals n ∪ prefixes n k :=
      Or.inl (raw_mem_seed (raw i))
    have add : Build (seedSignals n ∪ prefixes n k) {prefixWire n (k+1)} 1 :=
      orG prev next
    refine relax (seq ih add) le_rfl ?_ le_rfl
    rintro f ⟨j, hj, rfl⟩
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr rfl

private theorem out_signal {n : Nat} (i : Fin (variableCount n)) :
    Inputs.assigned (@selector n) i ∈ seedSignals n ∪ prefixes n n := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : Inputs.assigned (@selector n) (raw j) = Inputs.raw (raw j) :=
      funext fun X => selector_raw X j
    change Inputs.assigned (@selector n) (raw j) ∈ seedSignals n ∪ prefixes n n
    rw [h]
    exact Or.inl (raw_mem_seed (raw j))
  · change Inputs.assigned (@selector n) (aux j) ∈ seedSignals n ∪ prefixes n n
    exact Or.inr ⟨j.val, by have := j.isLt; omega, funext fun X => selector_aux X j⟩

theorem selector_circuit (n : Nat) : BitCircuit (@selector n) n := by
  classical
  obtain ⟨cost, hcost, gates, hsize, hback, hfan, wires⟩ :=
    (prefix_plan n n).run (initial n) le_rfl
  let C : Circuit := ⟨gates, 0⟩
  have size : C.size = cost := by simpa [C, Circuit.size] using hsize
  have taps (i : Fin (variableCount n)) :
      ∃ w : Fin (variableCount n + 2 + C.size), ∀ X,
        (C.wires (input X)).getD w.val false = selector X i := by
    obtain ⟨w, hw, he⟩ := wires _ (out_signal i)
    exact ⟨⟨w, by simpa [size] using hw⟩, he⟩
  choose tap values using taps
  refine ⟨C, ⟨hfan, hback, ?_, size ▸ hcost⟩, tap, ?_⟩
  · change 0 < variableCount n + 2 + C.size
    omega
  · intro X i
    exact values i X

theorem list_circuit_budget (n : Nat) :
    n + 6 * slots (variableCount n) (lengths n) = 55 * (n+1) - 19 := by
  unfold slots variableCount
  rw [occurrences_eq]
  omega

end PEqualNP.SparseTriples.PrefixExample

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61135 (BitCircuit)

def denseLiteral {v m : Nat} {len : Fin m → Nat} (F : Formula v m len)
    (h : Fin m) (i : Fin v) (b : Bool) : Bool :=
  decide (∃ j : Fin (len h), F h j = (i,b))

theorem satisfies_dense_iff {v m : Nat} {len : Fin m → Nat}
    (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool) :
    Satisfies U F X Y ↔
      (∀ i ∈ U, Y i = X i) ∧ ∀ h, ∃ i, denseLiteral F h i (Y i) = true := by
  constructor
  · rintro ⟨pin,clauses⟩
    refine ⟨pin, fun h => ?_⟩
    obtain ⟨j,bit⟩ := clauses h
    exact ⟨(F h j).1, decide_eq_true ⟨j,Prod.ext rfl bit.symm⟩⟩
  · rintro ⟨pin,clauses⟩
    refine ⟨pin, fun h => ?_⟩
    obtain ⟨i,hit⟩ := clauses h
    obtain ⟨j,eq⟩ := of_decide_eq_true hit
    exact ⟨j, by rw [eq]⟩

theorem sparse_reduction {v m : Nat} {len : Fin m → Nat}
    (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Fintype.card (Left v len) + Fintype.card (Middle v len) + Fintype.card (Right v len) =
      7*v + 6*occurrences len + m ∧
    (Board U F).card ≤ 6 * slots v len ∧
    (∀ X Y, (solutions U F X Y).card = if Satisfies U F X Y then 1 else 0) ∧
    (∀ X Y W, Solves U F X Y W → W.card = budget v len) ∧
    ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, Satisfies U F X (f X)) → ∀ g,
      (ListCircuit U F f g → BitCircuit f g) ∧
      (BitCircuit f g → ListCircuit U F f (g + 6*slots v len)) := by
  classical
  refine ⟨card_parts, board_card U F, count_solutions U F, ?_, ?_⟩
  · intro X Y W h
    exact cover_card h.2.1
  · intro f total g
    exact ⟨lists_to_bits, bits_to_lists total⟩

theorem listCircuit_mono {v m : Nat} {len : Fin m → Nat} {U : Finset (Fin v)}
    {F : Formula v m len} {f : (Fin v → Bool) → Fin v → Bool} {g g' : Nat}
    (le : g ≤ g') (fit : ListCircuit U F f g) : ListCircuit U F f g' := by
  obtain ⟨C, ⟨basis, back, out, size⟩, tap, ok⟩ := fit
  exact ⟨C, ⟨basis, back, out, size.trans le⟩, tap, ok⟩

theorem three_cnf_bounds {v m : Nat} {len : Fin m → Nat}
    (U : Finset (Fin v)) (F : Formula v m len) (width : ∀ h, len h ≤ 3) :
    (Board U F).card ≤ 6 * (v + 3*m) ∧
    (∀ X Y W, Solves U F X Y W → W.card ≤ 2 * (v + 3*m)) ∧
    ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, Satisfies U F X (f X)) → ∀ g,
      (ListCircuit U F f g → BitCircuit f g) ∧
      (BitCircuit f g → ListCircuit U F f (g + 6 * (v + 3*m))) := by
  have occ : occurrences len ≤ 3*m := by
    unfold occurrences
    calc
      _ ≤ ∑ _ : Fin m, (3 : Nat) := Finset.sum_le_sum fun h _ => width h
      _ = _ := by simp [Nat.mul_comm]
  have leSlots : slots v len ≤ v + 3*m := Nat.add_le_add_left occ _
  refine ⟨(board_card U F).trans (Nat.mul_le_mul_left 6 leSlots), ?_, ?_⟩
  · intro X Y W sol
    rw [cover_card sol.2.1]
    exact Nat.mul_le_mul_left 2 leSlots
  · intro f total g
    exact ⟨lists_to_bits, fun fit =>
      listCircuit_mono (Nat.add_le_add_left (Nat.mul_le_mul_left 6 leSlots) _) (bits_to_lists total fit)⟩

namespace PrefixExample

theorem unique_covering_list {n : Nat} (X : Fin (variableCount n) → Bool) :
    ∃! W : Finset (Triple (variableCount n) (lengths n)),
      W ⊆ Board (pins n) (formula n) ∧ Covers X W := by
  classical
  let sat := selector_satisfies X
  have sel := selected_solves (formula n) sat
  refine ⟨selected (formula n) sat, ⟨sel.1, sel.2.1⟩, ?_⟩
  intro W h
  let Y (i : Fin (variableCount n)) : Bool :=
    @decide (cycleTrip (formula n) (.inl i) true ∈ W) (Classical.propDecidable _)
  have sol : Solves (pins n) (formula n) X Y W :=
    ⟨h.1, h.2, fun i => @decide_eq_true_iff _ (Classical.propDecidable _)⟩
  have same : Y = selector X := selector_unique X Y (solves_requires_sat sol)
  rw [same] at sol
  exact (solves_iff_selected sat W).mp sol

theorem sparse_list_card {n : Nat} {X : Fin (variableCount n) → Bool}
    {W : Finset (Triple (variableCount n) (lengths n))} (cover : Covers X W) :
    W.card = 18 * (n + 1) - 6 :=
  (cover_card cover).trans (list_lengths n).2

theorem chain_list_circuit (n : Nat) :
    ListCircuit (pins n) (formula n) (@selector n) (55 * (n + 1) - 19) := by
  rw [← list_circuit_budget n]
  exact bits_to_lists selector_satisfies (selector_circuit n)

end PrefixExample
end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs
open PEqualNP.Outside.L_meta_61135.Scan

variable {v m k : Nat} {len : Fin m → Nat}

/-- A partial selector need only match its specified values on the promise. -/
def SelectorOn (P : Set (Fin v → Bool)) (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : Fin v → Fin (v+2+C.size),
    ∀ X ∈ P, ∀ i, (C.wires (input X)).getD (tap i).val false = f X i

def SparseListOn (U : Finset (Fin v)) (F : Formula v m len) (P : Set (Fin v → Bool))
    (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : Triple v len → Fin (v+2+C.size),
    ∀ X ∈ P, Solves U F X (f X) (WireList C tap X)

private theorem seedExtra {C : Circuit} {f : (Fin v → Bool) → Fin v → Bool} {a : Sig v}
    (ok : Admissible v k C) (tap : Fin v → Fin (v+2+C.size)) (keep : Fin (v+2+C.size))
    (bits : ∀ X i, (C.wires (input X)).getD (tap i).val false = f X i)
    (guard : ∀ X, (C.wires (input X)).getD keep.val false = a X) :
    Scheduled v C.size (basis f ∪ {a}) := by
  refine ⟨C.gates,rfl,ok.2.1,ok.1,?_⟩
  intro signal m
  rcases m with existing | extra
  · exact seed_basis_wires tap bits signal existing
  · obtain rfl := Set.mem_singleton_iff.mp extra
    exact ⟨keep.val,keep.isLt,guard⟩

private theorem candidate_schedule (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) :
    Build (basis f) (stock F f ∪ (Set.range (pinSignal f) ∪ Set.range (clauseSignal F f)))
      (6*slots v len) := by
  have first := seq (signs_plan f) (scans_plan F f)
  have last := relax (candidate_plan F f)
    (show stock F f ⊆ basis f ∪ (signs f ∪ scans F f) by
      rw [stock,signedBasis,Set.union_assoc]) le_rfl le_rfl
  exact relax (seq first last) le_rfl Set.subset_union_right (by unfold slots; omega)

private theorem prefix_sign_true (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (X : Fin v → Bool) (h : Fin m)
    (j : Fin (len h)) (b : Bool) :
    sign (prefixSignal (litSignal F f h) j.val) b X = true ↔
      if b then (∃ q : Fin (len h), q.val < j.val ∧ literal F h q (f X (F h q).1) = true)
      else ¬ (∃ q : Fin (len h), q.val < j.val ∧ literal F h q (f X (F h q).1) = true) := by
  have pref : prefixSignal (litSignal F f h) j.val X = true ↔
      ∃ q : Fin (len h), q.val < j.val ∧ literal F h q (f X (F h q).1) = true := by
    simp only [prefix_true,lit_true]
  cases b
  · change (!(prefixSignal (litSignal F f h) j.val X)) = true ↔ _
    rw [Bool.not_eq_true']
    cases value : prefixSignal (litSignal F f h) j.val X <;> simp_all
  · exact pref

private theorem row_signal (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (t : Triple v len) :
    ∃ s ∈ stock F f ∪ (Set.range (pinSignal f) ∪ Set.range (clauseSignal F f)),
      ∀ X (sat : Satisfies U F X (f X)), s X = true ↔ t ∈ selected F sat := by
  classical
  by_cases ht : t ∈ Board U F
  · rcases mem_board.mp ht with ⟨q,y,rfl⟩ | ⟨i,z,y,_,rfl⟩ | ⟨h,j,a,y,valid,rfl⟩
    · refine ⟨_,Or.inl (Or.inl (assigned_sign f (owner F q) y)),fun X sat => ?_⟩
      rw [sign_true,selected_cycle_mem F sat]
      rfl
    · refine ⟨pinSignal f (i,z,y),Or.inr (Or.inl ⟨(i,z,y),rfl⟩),fun X sat => ?_⟩
      rw [selected_pin_mem F sat]
      simp only [pinSignal,ban,Bool.and_eq_true,sign_true,raw,assigned]
    · let b : Bool := decide (0 < j.val ∧ a.val = j.val)
      refine ⟨clauseSignal F f (⟨h,j⟩,y,b),Or.inr (Or.inr ⟨_,rfl⟩),fun X sat => ?_⟩
      rw [selected_clause_mem F sat h j a y valid]
      change (sign (assigned f (F h j).1) y X &&
        sign (prefixSignal (litSignal F f h) j.val) b X) = true ↔ _
      rw [Bool.and_eq_true,sign_true (assigned f (F h j).1) y X,prefix_sign_true F f X h j b]
      by_cases stay : 0 < j.val ∧ a.val = j.val
      · have enabled : b = true := by simpa only [b,decide_eq_true_eq] using stay
        simp [enabled,stay,assigned]
      · have disabled : b = false := by simpa only [b,decide_eq_false_iff_not] using stay
        simp [disabled,stay,assigned]
  · refine ⟨constSignal false,Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨false,rfl⟩)))),?_⟩
    intro X sat
    have absent : t ∉ selected F sat := fun hm => ht ((selected_solves F sat).1 hm)
    simp [constSignal,absent]

/-- Compile the actual tap values. The covering statement is pointwise in their satisfiability. -/
theorem compile_sparse_on {C : Circuit} (ok : Admissible v k C)
    (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (a : Sig v)
    (bits : Fin v → Fin (v+2+C.size)) (guard : Fin (v+2+C.size))
    (evalBits : ∀ X i, (C.wires (input X)).getD (bits i).val false = f X i)
    (evalGuard : ∀ X, (C.wires (input X)).getD guard.val false = a X) :
    ∃ C' : Circuit, Admissible v (k+6*slots v len) C' ∧
      ∃ tap : Triple v len → Fin (v+2+C'.size), ∃ guard' : Fin (v+2+C'.size),
        (∀ X, (C'.wires (input X)).getD guard'.val false = a X) ∧
        ∀ X, Satisfies U F X (f X) → Solves U F X (f X) (WireList C' tap X) := by
  classical
  obtain ⟨cost,hcost,gs,hgs,back,fan,wires⟩ :=
    (candidate_schedule F f).run (seedExtra ok bits guard evalBits evalGuard) Set.subset_union_left
  let C' : Circuit := ⟨gs,0⟩
  have size : C'.size = C.size+cost := hgs
  have admission : Admissible v (k+6*slots v len) C' := by
    have bound := ok.2.2.2
    exact ⟨fan,back,by change 0 < v+2+C'.size; omega,by omega⟩
  obtain ⟨ia,hai,checkA⟩ := wires a (Or.inl (Or.inr rfl))
  have candidate (t : Triple v len) :
      ∃ w : Fin (v+2+C'.size), ∀ X (sat : Satisfies U F X (f X)),
        (C'.wires (input X)).getD w.val false = true ↔ t ∈ selected F sat := by
    obtain ⟨s,hs,eval⟩ := row_signal U F f t
    obtain ⟨i,hi,this⟩ := wires s (Or.inr hs)
    refine ⟨⟨i,by omega⟩,fun X sat => ?_⟩
    rw [show (C'.wires (input X)).getD i false = s X from this X]
    exact eval X sat
  choose tap ht using candidate
  refine ⟨C',admission,tap,⟨ia,by omega⟩,checkA,fun X sat => ?_⟩
  have equal : WireList C' tap X = selected F sat := by
    ext t
    exact mem_wireList.trans (ht t X sat)
  rw [equal]
  exact selected_solves F sat

theorem bits_to_sparse_on {U : Finset (Fin v)} {F : Formula v m len}
    {P : Set (Fin v → Bool)} {f : (Fin v → Bool) → Fin v → Bool}
    (sat : ∀ X ∈ P, Satisfies U F X (f X)) (fit : SelectorOn P f k) :
    SparseListOn U F P f (k+6*slots v len) := by
  obtain ⟨C,ok,bits,onP⟩ := fit
  let read (i : Fin (v+2+C.size)) : Sig v := fun X => (C.wires (input X)).getD i.val false
  let g (X : Fin v → Bool) (i : Fin v) := read (bits i) X
  let keep : Fin (v+2+C.size) := ⟨0,by omega⟩
  obtain ⟨C',ok',tap,_,_,sound⟩ :=
    compile_sparse_on ok U F g (read keep) bits keep (fun _ _ => rfl) (fun _ => rfl)
  refine ⟨C',ok',tap,fun X hx => ?_⟩
  have eq : g X = f X := funext (onP X hx)
  exact eq ▸ sound X (eq.symm ▸ sat X hx)

theorem sparse_to_bits_on {U : Finset (Fin v)} {F : Formula v m len}
    {P : Set (Fin v → Bool)} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : SparseListOn U F P f k) : SelectorOn P f k := by
  obtain ⟨C,ok,tap,sound⟩ := fit
  refine ⟨C,ok,fun i => tap (cycleTrip F (.inl i) true),fun X hx i => ?_⟩
  exact Bool.eq_iff_iff.mpr (mem_wireList.symm.trans ((sound X hx).2.2 i).symm)

end PEqualNP.SparseTriples
