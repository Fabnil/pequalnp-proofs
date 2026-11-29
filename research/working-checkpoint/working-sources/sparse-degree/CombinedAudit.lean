import PEqualNP.Defs

/-!
Degree-three pinned matching and circuits for selecting its covering triples.

The sparse source reuses L-meta-61134 and L-meta-61135. The degree-three
construction and its combinatorial lemmas are adapted from L-meta-61142
(PR 66258) under the project Apache-2.0 license. The adaptation exposes
existing coverage lemmas, adds a linear circuit for both signs of suffix
flags, and composes the lift with occurrence indexing and circuit traces.
-/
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

theorem seed {v g : Nat} {f : (Fin v → Bool) → Fin v → Bool} {C : Circuit}
    (ok : Admissible v g C) (tap : Fin v → Fin (v+2+C.size))
    (he : ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i) :
    Compiler.Scheduled v C.size (basis f) := by
  refine ⟨C.gates, rfl, ok.2.1, ok.1, ?_⟩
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

private theorem flags_plan {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X)) :
    Build (stock F f) (flags F hs) (4 * slots v len) := by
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
    le_rfl ?_ (by unfold slots; omega)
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

-- Adapted from the accepted L-meta-61142 (PR 66258), Apache-2.0.
-- This variant exposes the existing incidence and lifting lemmas as reusable declarations.

namespace PEqualNP.Outside.L_meta_61142_aux

open Classical

section Main

variable (n m : Nat) (E : Fin m → Fin 3 → Fin n)

def extF (r : Fin m) (_ : Fin 3) : Nat := n + r.val

noncomputable def prevF (h : Fin 3) (r : Fin m) : Nat :=
  let J := Finset.univ.filter (fun s : Fin m => s < r ∧ E s h = E r h)
  if hp : J.Nonempty then n + (J.max' hp).val else (E r h).val

noncomputable def linkF (h : Fin 3) (r : Fin m) (right : Bool) (i : Fin 3) : Nat :=
  if i = h then (if right then n + r.val else prevF n m E h r)
  else n + ((h.val + 3 - i.val) % 3) * m + r.val

noncomputable def BF : Finset (Fin 3 → Nat) :=
  Finset.univ.image (extF n m) ∪ Finset.univ.biUnion
    (fun h => Finset.univ.biUnion (fun r => {linkF n m E h r false, linkF n m E h r true}))

noncomputable def oldF (x : Fin 3 → Finset (Fin n)) (S : Finset (Fin m)) : Prop :=
  ∀ i j, (S.filter (fun s => E s i = j)).card = if j ∈ x i then 1 else 0

def activeF (x : Fin 3 → Finset (Fin n)) (i : Fin 3) (j : Nat) : Prop :=
  (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n + 3 * m)

noncomputable def exactOnF (x : Fin 3 → Finset (Fin n)) (W : Finset (Fin 3 → Nat)) : Prop :=
  ∀ i j, (W.filter (fun t => t i = j)).card = if activeF n m x i j then 1 else 0

noncomputable def liftF (S : Finset (Fin m)) : Finset (Fin 3 → Nat) :=
  S.image (extF n m) ∪ Finset.univ.biUnion
    (fun h => Finset.univ.image (fun r => linkF n m E h r
      (decide (¬∃ s ∈ S, r ≤ s ∧ E s h = E r h))))

private lemma prev_lt (h : Fin 3) (r : Fin m) : prevF n m E h r < n + r.val := by
  unfold prevF
  dsimp only
  split_ifs with hp
  · have hm := Finset.max'_mem _ hp
    rw [Finset.mem_filter] at hm
    have hlt : (Finset.max' _ hp).val < r.val := hm.2.1
    omega
  · have hlt := (E r h).isLt
    omega

private lemma link_at_h_lt (h : Fin 3) (r : Fin m) (b : Bool) :
    linkF n m E h r b h < n + m := by
  unfold linkF
  rw [if_pos rfl]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    have h1 := prev_lt n m E h r
    have h2 := r.isLt
    omega
  · simp only [ite_true]
    have h2 := r.isLt
    omega

private lemma mod3_pos_le {h i : Fin 3} (hne : i ≠ h) :
    1 ≤ (h.val + 3 - i.val) % 3 ∧ (h.val + 3 - i.val) % 3 ≤ 2 := by
  fin_cases h <;> fin_cases i <;> simp_all

private lemma link_ne_h_bounds (h i : Fin 3) (r : Fin m) (b : Bool) (hne : i ≠ h) :
    n + m ≤ linkF n m E h r b i ∧ linkF n m E h r b i < n + 3 * m := by
  unfold linkF
  rw [if_neg hne]
  have ⟨h1, h2⟩ := mod3_pos_le hne
  have hr := r.isLt
  have h1m : 1 * m ≤ ((h.val + 3 - i.val) % 3) * m := Nat.mul_le_mul_right m h1
  have h2m : ((h.val + 3 - i.val) % 3) * m ≤ 2 * m := Nat.mul_le_mul_right m h2
  omega

private lemma other_fin3 (h : Fin 3) : ∃ i : Fin 3, i ≠ h := by
  fin_cases h
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

lemma ext_ne_link (r1 r2 : Fin m) (h : Fin 3) (b : Bool) :
    extF n m r1 ≠ linkF n m E h r2 b := by
  intro heq
  obtain ⟨i, hi⟩ := other_fin3 h
  have hval := congrFun heq i
  have h1 : extF n m r1 i < n + m := by
    unfold extF
    have := r1.isLt
    omega
  have h2 := (link_ne_h_bounds n m E h i r2 b hi).1
  omega

private lemma ext_inj : Function.Injective (extF n m) := by
  intro r1 r2 heq
  have hval := congrFun heq 0
  unfold extF at hval
  exact Fin.ext (by omega)

lemma link_inj {h1 h2 : Fin 3} {r1 r2 : Fin m} {b1 b2 : Bool}
    (heq : linkF n m E h1 r1 b1 = linkF n m E h2 r2 b2) :
    h1 = h2 ∧ r1 = r2 ∧ b1 = b2 := by
  have hh : h1 = h2 := by
    by_contra hne
    have hval := congrFun heq h1
    have hlt := link_at_h_lt n m E h1 r1 b1
    have hge := (link_ne_h_bounds n m E h2 h1 r2 b2 hne).1
    omega
  subst hh
  have hr : r1 = r2 := by
    obtain ⟨i, hi⟩ := other_fin3 h1
    have hval := congrFun heq i
    unfold linkF at hval
    rw [if_neg hi, if_neg hi] at hval
    exact Fin.ext (by omega)
  subst hr
  have hb : b1 = b2 := by
    have hval := congrFun heq h1
    unfold linkF at hval
    rw [if_pos rfl, if_pos rfl] at hval
    cases b1 <;> cases b2
    · rfl
    · have hlt := prev_lt n m E h1 r1
      simp only [Bool.false_eq_true, ite_false, ite_true] at hval
      omega
    · have hlt := prev_lt n m E h1 r1
      simp only [Bool.false_eq_true, ite_false, ite_true] at hval
      omega
    · rfl
  exact ⟨rfl, rfl, hb⟩

private lemma prev_lt_n_iff (h : Fin 3) (r : Fin m) :
    prevF n m E h r < n ↔ ∀ s : Fin m, s < r → E s h ≠ E r h := by
  unfold prevF
  dsimp only
  split_ifs with hp
  · constructor
    · intro hlt; omega
    · intro hall
      obtain ⟨s, hs⟩ := hp
      rw [Finset.mem_filter] at hs
      exact False.elim (hall s hs.2.1 hs.2.2)
  · constructor
    · intro _ s hlt heq
      apply hp
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt, heq⟩⟩
    · intro _
      exact (E r h).isLt

private lemma prev_eq_lt_n_iff (h : Fin 3) (r : Fin m) {j : Nat} (hj : j < n) :
    prevF n m E h r = j ↔ (E r h).val = j ∧ ∀ s : Fin m, s < r → E s h ≠ E r h := by
  constructor
  · intro heq
    have hlt : prevF n m E h r < n := by omega
    have hall := (prev_lt_n_iff n m E h r).mp hlt
    unfold prevF at heq
    dsimp only at heq
    split_ifs at heq with hp
    · omega
    · exact ⟨heq, hall⟩
  · rintro ⟨he, hall⟩
    have hne : ¬ (Finset.univ.filter (fun s : Fin m => s < r ∧ E s h = E r h)).Nonempty := by
      rintro ⟨s, hs⟩
      rw [Finset.mem_filter] at hs
      exact hall s hs.2.1 hs.2.2
    unfold prevF
    dsimp only
    rw [dif_neg hne]
    exact he

private lemma prev_eq_n_plus_iff (h : Fin 3) (r s : Fin m) :
    prevF n m E h r = n + s.val ↔
      s < r ∧ E s h = E r h ∧ ∀ u : Fin m, s < u → u < r → E u h ≠ E s h := by
  unfold prevF
  dsimp only
  split_ifs with hp
  · constructor
    · intro heq
      have hs : Finset.max' _ hp = s := Fin.ext (by omega)
      have hmem := Finset.max'_mem _ hp
      rw [hs, Finset.mem_filter] at hmem
      refine ⟨hmem.2.1, hmem.2.2, ?_⟩
      intro u hsu hur hueq
      have hu_mem : u ∈ Finset.univ.filter (fun x : Fin m => x < r ∧ E x h = E r h) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hur, hueq.trans hmem.2.2⟩
      have hle := Finset.le_max' _ u hu_mem
      rw [hs] at hle
      exact not_lt_of_ge hle hsu
    · rintro ⟨hsr, hse, hbet⟩
      have hs_mem : s ∈ Finset.univ.filter (fun x : Fin m => x < r ∧ E x h = E r h) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsr, hse⟩
      have hle : s ≤ Finset.max' _ hp := Finset.le_max' _ s hs_mem
      have hge : Finset.max' _ hp ≤ s := by
        by_contra hlt
        push_neg at hlt
        have hm := Finset.max'_mem _ hp
        rw [Finset.mem_filter] at hm
        exact hbet _ hlt hm.2.1 (hm.2.2.trans hse.symm)
      have heq : Finset.max' _ hp = s := le_antisymm hge hle
      rw [heq]
  · constructor
    · intro heq
      have hlt := (E r h).isLt
      omega
    · rintro ⟨hsr, hse, _⟩
      exact False.elim (hp ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsr, hse⟩⟩)

private lemma prev_unique_lt_n (h : Fin 3) {r1 r2 : Fin m} {j : Nat} (hj : j < n)
    (h1 : prevF n m E h r1 = j) (h2 : prevF n m E h r2 = j) : r1 = r2 := by
  have ⟨e1, m1⟩ := (prev_eq_lt_n_iff n m E h r1 hj).mp h1
  have ⟨e2, m2⟩ := (prev_eq_lt_n_iff n m E h r2 hj).mp h2
  have heq : E r1 h = E r2 h := Fin.ext (e1.trans e2.symm)
  rcases lt_trichotomy r1 r2 with hlt | rfl | hgt
  · exact False.elim (m2 r1 hlt heq)
  · rfl
  · exact False.elim (m1 r2 hgt heq.symm)

private lemma prev_unique_succ (h : Fin 3) {r1 r2 s : Fin m}
    (h1 : prevF n m E h r1 = n + s.val) (h2 : prevF n m E h r2 = n + s.val) : r1 = r2 := by
  have ⟨s1, e1, b1⟩ := (prev_eq_n_plus_iff n m E h r1 s).mp h1
  have ⟨s2, e2, b2⟩ := (prev_eq_n_plus_iff n m E h r2 s).mp h2
  rcases lt_trichotomy r1 r2 with hlt | rfl | hgt
  · exact False.elim (b2 r1 s1 hlt e1.symm)
  · rfl
  · exact False.elim (b1 r2 s2 hgt e2.symm)

lemma mem_BF_iff (t : Fin 3 → Nat) :
    t ∈ BF n m E ↔ (∃ r : Fin m, t = extF n m r) ∨
      (∃ (h : Fin 3) (r : Fin m) (b : Bool), t = linkF n m E h r b) := by
  unfold BF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨r, rfl⟩ | ⟨h, r, rfl | rfl⟩)
    · exact Or.inl ⟨r, rfl⟩
    · exact Or.inr ⟨h, r, false, rfl⟩
    · exact Or.inr ⟨h, r, true, rfl⟩
  · rintro (⟨r, rfl⟩ | ⟨h, r, b, rfl⟩)
    · exact Or.inl ⟨r, rfl⟩
    · cases b
      · exact Or.inr ⟨h, r, Or.inl rfl⟩
      · exact Or.inr ⟨h, r, Or.inr rfl⟩

lemma BF_card : (BF n m E).card = 7 * m := by
  let A : Finset (Fin 3 → Nat) := Finset.univ.image (extF n m)
  let L : Finset (Fin 3 → Nat) :=
    Finset.univ.image (fun p : Fin 3 × Fin m × Bool => linkF n m E p.1 p.2.1 p.2.2)
  have hB : BF n m E = A ∪ L := by
    ext t
    rw [mem_BF_iff, Finset.mem_union]
    simp only [A, L, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨h, r, b, rfl⟩)
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr ⟨h, r, b, rfl⟩
    · rintro (⟨r, rfl⟩ | ⟨h, r, b, rfl⟩)
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr ⟨h, r, b, rfl⟩
  have hdisj : Disjoint A L := by
    rw [Finset.disjoint_left]
    intro t htA htL
    simp only [A, L, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at htA htL
    obtain ⟨r1, rfl⟩ := htA
    obtain ⟨h, r2, b, heq⟩ := htL
    exact ext_ne_link n m E r1 r2 h b heq.symm
  have hA : A.card = m := by
    rw [Finset.card_image_of_injective _ (ext_inj n m), Finset.card_univ, Fintype.card_fin]
  have hLinj : Function.Injective (fun p : Fin 3 × Fin m × Bool => linkF n m E p.1 p.2.1 p.2.2) := by
    rintro ⟨h1, r1, b1⟩ ⟨h2, r2, b2⟩ heq
    obtain ⟨rfl, rfl, rfl⟩ := link_inj n m E heq
    rfl
  have hL : L.card = 6 * m := by
    rw [Finset.card_image_of_injective _ hLinj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    omega
  rw [hB, Finset.card_union_of_disjoint hdisj, hA, hL]
  omega

lemma BF_bound (t : Fin 3 → Nat) (ht : t ∈ BF n m E) (i : Fin 3) : t i < n + 3 * m := by
  rcases (mem_BF_iff n m E t).mp ht with ⟨r, rfl⟩ | ⟨h, r, b, rfl⟩
  · unfold extF; have := r.isLt; omega
  · by_cases hi : i = h
    · subst hi; have := link_at_h_lt n m E i r b; omega
    · exact (link_ne_h_bounds n m E h i r b hi).2

private lemma mod3_unique_h (i : Fin 3) {c : Nat} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    ∃ h : Fin 3, h ≠ i ∧ (h.val + 3 - i.val) % 3 = c ∧
      ∀ h' : Fin 3, h' ≠ i → (h'.val + 3 - i.val) % 3 = c → h' = h := by
  have hc : c = 1 ∨ c = 2 := by omega
  rcases hc with rfl | rfl
  · fin_cases i
    · exact ⟨1, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩
    · exact ⟨2, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩
    · exact ⟨0, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩
  · fin_cases i
    · exact ⟨2, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩
    · exact ⟨0, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩
    · exact ⟨1, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩

private lemma BF_filter_lt_n {i : Fin 3} {j : Nat} (hj : j < n) (t : Fin 3 → Nat) :
    t ∈ (BF n m E).filter (fun t => t i = j) ↔
      ∃ r : Fin m, prevF n m E i r = j ∧ t = linkF n m E i r false := by
  rw [Finset.mem_filter, mem_BF_iff]
  constructor
  · rintro ⟨⟨r, rfl⟩ | ⟨h, r, b, rfl⟩, hti⟩
    · unfold extF at hti; omega
    · by_cases hh : i = h
      · subst hh
        cases b
        · unfold linkF at hti; rw [if_pos rfl] at hti
          exact ⟨r, hti, rfl⟩
        · unfold linkF at hti; rw [if_pos rfl] at hti; simp at hti; omega
      · have := (link_ne_h_bounds n m E h i r b hh).1; omega
  · rintro ⟨r, hp, rfl⟩
    refine ⟨Or.inr ⟨i, r, false, rfl⟩, ?_⟩
    unfold linkF; rw [if_pos rfl]; exact hp

private lemma BF_filter_mid {i : Fin 3} (r : Fin m) (t : Fin 3 → Nat) :
    t ∈ (BF n m E).filter (fun t => t i = n + r.val) ↔
      t = extF n m r ∨ t = linkF n m E i r true ∨
        ∃ r' : Fin m, prevF n m E i r' = n + r.val ∧ t = linkF n m E i r' false := by
  rw [Finset.mem_filter, mem_BF_iff]
  constructor
  · rintro ⟨⟨r1, rfl⟩ | ⟨h, r1, b, rfl⟩, hti⟩
    · unfold extF at hti
      exact Or.inl (congrArg (extF n m) (Fin.ext (by omega)))
    · by_cases hh : i = h
      · subst hh
        unfold linkF at hti; rw [if_pos rfl] at hti
        cases b
        · simp only [Bool.false_eq_true, ite_false] at hti
          exact Or.inr (Or.inr ⟨r1, hti, rfl⟩)
        · simp only [ite_true] at hti
          exact Or.inr (Or.inl (congrArg (fun x => linkF n m E i x true) (Fin.ext (by omega))))
      · have hge := (link_ne_h_bounds n m E h i r1 b hh).1
        have hr := r.isLt
        omega
  · rintro (rfl | rfl | ⟨r', hp, rfl⟩)
    · exact ⟨Or.inl ⟨r, rfl⟩, rfl⟩
    · exact ⟨Or.inr ⟨i, r, true, rfl⟩, by unfold linkF; rw [if_pos rfl]; rfl⟩
    · exact ⟨Or.inr ⟨i, r', false, rfl⟩, by unfold linkF; rw [if_pos rfl]; exact hp⟩

private lemma BF_filter_high {i : Fin 3} {j : Nat} (hj1 : n + m ≤ j) (hj2 : j < n + 3 * m) :
    ∃ (h : Fin 3) (r : Fin m), h ≠ i ∧
      ∀ t : Fin 3 → Nat, t ∈ (BF n m E).filter (fun t => t i = j) ↔
        t = linkF n m E h r false ∨ t = linkF n m E h r true := by
  have hm_pos : 0 < m := by omega
  let q := (j - n) / m
  let rem := (j - n) % m
  have hq1 : 1 ≤ q := by
    dsimp [q]; exact (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
  have hq2 : q ≤ 2 := by
    dsimp [q]
    have : (j - n) / m < 3 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
    omega
  have hrem : rem < m := Nat.mod_lt (j - n) hm_pos
  have hdiv : q * m + rem = j - n := by
    dsimp [q, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod (j - n) m
  obtain ⟨h, hne, hmod, huniq⟩ := mod3_unique_h i hq1 hq2
  let r : Fin m := ⟨rem, hrem⟩
  refine ⟨h, r, hne, ?_⟩
  intro t
  rw [Finset.mem_filter, mem_BF_iff]
  constructor
  · rintro ⟨⟨r1, rfl⟩ | ⟨h1, r1, b, rfl⟩, hti⟩
    · unfold extF at hti; have := r1.isLt; omega
    · by_cases hi : i = h1
      · subst hi; have := link_at_h_lt n m E i r1 b; omega
      · unfold linkF at hti; rw [if_neg hi] at hti
        have ⟨hc1, hc2⟩ := mod3_pos_le hi
        have hr1 := r1.isLt
        have hqeq : (h1.val + 3 - i.val) % 3 = q := by
          have : ((h1.val + 3 - i.val) % 3) * m + r1.val = q * m + rem := by omega
          by_contra hneq
          rcases lt_or_gt_of_ne hneq with hlt | hgt
          · have : ((h1.val + 3 - i.val) % 3 + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have : (q + 1) * m ≤ ((h1.val + 3 - i.val) % 3) * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hh1 : h1 = h := huniq h1 (Ne.symm hi) hqeq
        subst hh1
        have hreq : r1 = r := Fin.ext (by dsimp [r]; rw [hqeq] at hti; omega)
        subst hreq
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inr ⟨h, r, false, rfl⟩, ?_⟩
      unfold linkF; rw [if_neg (Ne.symm hne), hmod]; dsimp [r]; omega
    · refine ⟨Or.inr ⟨h, r, true, rfl⟩, ?_⟩
      unfold linkF; rw [if_neg (Ne.symm hne), hmod]; dsimp [r]; omega

lemma BF_deg (i : Fin 3) (j : Nat) :
    ((BF n m E).filter (fun t => t i = j)).card ≤ if j < n then 1 else 3 := by
  by_cases hj : j < n
  · rw [if_pos hj]
    rw [Finset.card_le_one]
    intro t1 ht1 t2 ht2
    obtain ⟨r1, hp1, rfl⟩ := (BF_filter_lt_n n m E hj t1).mp ht1
    obtain ⟨r2, hp2, rfl⟩ := (BF_filter_lt_n n m E hj t2).mp ht2
    rw [prev_unique_lt_n n m E i hj hp1 hp2]
  · rw [if_neg hj]
    by_cases hj1 : j < n + m
    · let r : Fin m := ⟨j - n, by omega⟩
      have hjr : j = n + r.val := by dsimp [r]; omega
      rw [hjr]
      by_cases hex : ∃ r' : Fin m, prevF n m E i r' = n + r.val
      · obtain ⟨r', hp'⟩ := hex
        have hsub : (BF n m E).filter (fun t => t i = n + r.val) ⊆
            {extF n m r, linkF n m E i r true, linkF n m E i r' false} := by
          intro t ht
          rcases (BF_filter_mid n m E r t).mp ht with rfl | rfl | ⟨r2, hp2, rfl⟩
          · simp
          · simp
          · rw [prev_unique_succ n m E i hp2 hp']; simp
        calc ((BF n m E).filter (fun t => t i = n + r.val)).card
            ≤ ({extF n m r, linkF n m E i r true, linkF n m E i r' false} : Finset _).card :=
              Finset.card_le_card hsub
          _ ≤ 3 := by
              calc ({extF n m r, linkF n m E i r true, linkF n m E i r' false} : Finset _).card
                  ≤ ({linkF n m E i r true, linkF n m E i r' false} : Finset _).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({linkF n m E i r' false} : Finset _).card + 1 + 1 := by
                    have := Finset.card_insert_le (linkF n m E i r true) {linkF n m E i r' false}; omega
                _ = 3 := by simp
      · have hsub : (BF n m E).filter (fun t => t i = n + r.val) ⊆
            {extF n m r, linkF n m E i r true} := by
          intro t ht
          rcases (BF_filter_mid n m E r t).mp ht with rfl | rfl | ⟨r2, hp2, rfl⟩
          · simp
          · simp
          · exact False.elim (hex ⟨r2, hp2⟩)
        calc ((BF n m E).filter (fun t => t i = n + r.val)).card
            ≤ ({extF n m r, linkF n m E i r true} : Finset _).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
          _ ≤ 3 := by omega
    · by_cases hj2 : j < n + 3 * m
      · obtain ⟨h, r, _, hiff⟩ := BF_filter_high n m E (by omega) hj2
        have hsub : (BF n m E).filter (fun t => t i = j) ⊆
            {linkF n m E h r false, linkF n m E h r true} := by
          intro t ht
          rcases (hiff t).mp ht with rfl | rfl <;> simp
        calc ((BF n m E).filter (fun t => t i = j)).card
            ≤ ({linkF n m E h r false, linkF n m E h r true} : Finset _).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
          _ ≤ 3 := by omega
      · have hempty : (BF n m E).filter (fun t => t i = j) = ∅ := by
          ext t
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro ht hti
          have := BF_bound n m E t ht i
          omega
        rw [hempty, Finset.card_empty]; omega

lemma lift_subset_and_ext (S : Finset (Fin m)) :
    liftF n m E S ⊆ BF n m E ∧ ∀ r : Fin m, extF n m r ∈ liftF n m E S ↔ r ∈ S := by
  constructor
  · intro t ht
    rw [mem_BF_iff]
    unfold liftF at ht
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨r, _, rfl⟩ | ⟨h, r, rfl⟩
    · exact Or.inl ⟨r, rfl⟩
    · exact Or.inr ⟨h, r, _, rfl⟩
  · intro r
    unfold liftF
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨r1, hr1, heq⟩ | ⟨h, r1, heq⟩)
      · rw [← ext_inj n m heq]; exact hr1
      · exact False.elim (ext_ne_link n m E r r1 h _ heq.symm)
    · intro hr
      exact Or.inl ⟨r, hr, rfl⟩

lemma mem_lift_link_iff (S : Finset (Fin m)) (h : Fin 3) (r : Fin m) (b : Bool) :
    linkF n m E h r b ∈ liftF n m E S ↔ b = decide (¬∃ s ∈ S, r ≤ s ∧ E s h = E r h) := by
  unfold liftF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨r1, _, heq⟩ | ⟨h1, r1, heq⟩)
    · exact False.elim (ext_ne_link n m E r1 r h b heq)
    · obtain ⟨rfl, rfl, hb⟩ := link_inj n m E heq
      exact hb.symm
  · intro hb
    subst hb
    exact Or.inr ⟨h, r, rfl⟩

lemma lift_card (S : Finset (Fin m)) : (liftF n m E S).card = 3 * m + S.card := by
  let A : Finset (Fin 3 → Nat) := S.image (extF n m)
  let L : Finset (Fin 3 → Nat) :=
    Finset.univ.image (fun p : Fin 3 × Fin m =>
      linkF n m E p.1 p.2 (decide (¬∃ s ∈ S, p.2 ≤ s ∧ E s p.1 = E p.2 p.1)))
  have hEq : liftF n m E S = A ∪ L := by
    ext t
    unfold liftF
    simp only [A, L, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Prod.exists]
  have hdisj : Disjoint A L := by
    rw [Finset.disjoint_left]
    intro t htA htL
    simp only [A, L, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at htA htL
    obtain ⟨r1, _, rfl⟩ := htA
    obtain ⟨h, r2, heq⟩ := htL
    exact ext_ne_link n m E r1 r2 h _ heq.symm
  have hA : A.card = S.card := Finset.card_image_of_injective _ (ext_inj n m)
  have hLinj : Function.Injective (fun p : Fin 3 × Fin m =>
      linkF n m E p.1 p.2 (decide (¬∃ s ∈ S, p.2 ≤ s ∧ E s p.1 = E p.2 p.1))) := by
    rintro ⟨h1, r1⟩ ⟨h2, r2⟩ heq
    obtain ⟨rfl, rfl, _⟩ := link_inj n m E heq
    rfl
  have hL : L.card = 3 * m := by
    rw [Finset.card_image_of_injective _ hLinj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hEq, Finset.card_union_of_disjoint hdisj, hA, hL]
  omega

private lemma exists_min_index (h : Fin 3) (a : Fin n) (hex : ∃ s : Fin m, E s h = a) :
    ∃ r0 : Fin m, prevF n m E h r0 = a.val ∧ ∀ s : Fin m, E s h = a → r0 ≤ s := by
  let K := Finset.univ.filter (fun s : Fin m => E s h = a)
  have hK : K.Nonempty := by
    obtain ⟨s, hs⟩ := hex
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  let r0 := K.min' hK
  have hr0_mem : E r0 h = a := (Finset.mem_filter.mp (Finset.min'_mem K hK)).2
  have hr0_min : ∀ s : Fin m, E s h = a → r0 ≤ s := by
    intro s hs
    exact Finset.min'_le K s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
  refine ⟨r0, ?_, hr0_min⟩
  rw [prev_eq_lt_n_iff n m E h r0 a.isLt]
  refine ⟨by rw [hr0_mem], ?_⟩
  intro s hlt heq
  have := hr0_min s (heq.trans hr0_mem)
  exact not_lt_of_ge this hlt

private lemma exists_succ_index (h : Fin 3) (r : Fin m)
    (hex : ∃ s : Fin m, r < s ∧ E s h = E r h) :
    ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧
      ∀ s : Fin m, r < s ∧ E s h = E r h ↔ r' ≤ s ∧ E s h = E r' h := by
  let K := Finset.univ.filter (fun s : Fin m => r < s ∧ E s h = E r h)
  have hK : K.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := hex
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1, hs2⟩⟩
  let r' := K.min' hK
  have hm := Finset.mem_filter.mp (Finset.min'_mem K hK)
  have hr'1 : r < r' := hm.2.1
  have hr'2 : E r' h = E r h := hm.2.2
  refine ⟨r', ?_, ?_⟩
  · rw [prev_eq_n_plus_iff]
    refine ⟨hr'1, hr'2.symm, ?_⟩
    intro u hru hur' hueq
    have hu : u ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hru, hueq⟩
    exact not_lt_of_ge (Finset.min'_le K u hu) hur'
  · intro s
    constructor
    · rintro ⟨hrs, hse⟩
      refine ⟨Finset.min'_le K s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs, hse⟩),
        hse.trans hr'2.symm⟩
    · rintro ⟨hr's, hse⟩
      exact ⟨lt_of_lt_of_le hr'1 hr's, hse.trans hr'2⟩

lemma old_implies_exactOn (x : Fin 3 → Finset (Fin n)) (S : Finset (Fin m))
    (hold : oldF n m E x S) : exactOnF n m x (liftF n m E S) := by
  have hsub := (lift_subset_and_ext n m E S).1
  intro i j
  by_cases hj : j < n
  · have hact : activeF n m x i j ↔ ∃ a ∈ x i, a.val = j := by
      unfold activeF
      constructor
      · rintro (h | ⟨hge, _⟩)
        · exact h
        · omega
      · exact Or.inl
    by_cases ha : ∃ a ∈ x i, a.val = j
    · rw [if_pos (hact.mpr ha)]
      obtain ⟨a, hax, rfl⟩ := ha
      have hcard := hold i a
      rw [if_pos hax] at hcard
      obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun s => E s i = a)).card)
      rw [Finset.mem_filter] at hs0
      obtain ⟨r0, hprev0, hmin0⟩ := exists_min_index n m E i a ⟨s0, hs0.2⟩
      have hEr0 : E r0 i = a := Fin.ext ((prev_eq_lt_n_iff n m E i r0 a.isLt).mp hprev0).1
      have hfilt : (liftF n m E S).filter (fun t => t i = a.val) = {linkF n m E i r0 false} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨htL, hti⟩
          have htB : t ∈ (BF n m E).filter (fun t => t i = a.val) :=
            Finset.mem_filter.mpr ⟨hsub htL, hti⟩
          obtain ⟨r1, hprev1, rfl⟩ := (BF_filter_lt_n n m E a.isLt t).mp htB
          rw [prev_unique_lt_n n m E i a.isLt hprev1 hprev0]
        · rintro rfl
          refine ⟨?_, ?_⟩
          · rw [mem_lift_link_iff]
            have : ∃ s ∈ S, r0 ≤ s ∧ E s i = E r0 i :=
              ⟨s0, hs0.1, hmin0 s0 hs0.2, hs0.2.trans hEr0.symm⟩
            simp [this]
          · unfold linkF; rw [if_pos rfl]; exact hprev0
      rw [hfilt, Finset.card_singleton]
    · rw [if_neg (by rwa [hact])]
      have hempty : (liftF n m E S).filter (fun t => t i = j) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro htL hti
        have htB : t ∈ (BF n m E).filter (fun t => t i = j) :=
          Finset.mem_filter.mpr ⟨hsub htL, hti⟩
        obtain ⟨r1, hprev1, rfl⟩ := (BF_filter_lt_n n m E hj t).mp htB
        have hEr1 := ((prev_eq_lt_n_iff n m E i r1 hj).mp hprev1).1
        have hmemL := (mem_lift_link_iff n m E S i r1 false).mp htL
        rw [eq_comm, decide_eq_false_iff_not, not_not] at hmemL
        obtain ⟨s, hsS, _, hsE⟩ := hmemL
        have hcard := hold i (E r1 i)
        have hnotx : E r1 i ∉ x i := fun hmem => ha ⟨E r1 i, hmem, hEr1⟩
        rw [if_neg hnotx] at hcard
        have hs_in : s ∈ S.filter (fun s => E s i = E r1 i) := Finset.mem_filter.mpr ⟨hsS, hsE⟩
        have hpos := Finset.card_pos.mpr ⟨s, hs_in⟩
        omega
      rw [hempty, Finset.card_empty]
  · by_cases hj1 : j < n + m
    · have hact : activeF n m x i j := Or.inr ⟨by omega, by omega⟩
      rw [if_pos hact]
      let r : Fin m := ⟨j - n, by omega⟩
      have hjr : j = n + r.val := by dsimp [r]; omega
      rw [hjr]
      have hAtMostOne : ∀ s1 ∈ S, ∀ s2 ∈ S, E s1 i = E r i → E s2 i = E r i → s1 = s2 := by
        intro s1 hs1 s2 hs2 e1 e2
        have hcard := hold i (E r i)
        have hle1 : (S.filter (fun s => E s i = E r i)).card ≤ 1 := by
          split_ifs at hcard <;> omega
        exact Finset.card_le_one.mp hle1 s1 (Finset.mem_filter.mpr ⟨hs1, e1⟩)
          s2 (Finset.mem_filter.mpr ⟨hs2, e2⟩)
      by_cases hrS : r ∈ S
      · have hfilt : (liftF n m E S).filter (fun t => t i = n + r.val) = {extF n m r} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨htL, hti⟩
            have htB : t ∈ (BF n m E).filter (fun t => t i = n + r.val) :=
              Finset.mem_filter.mpr ⟨hsub htL, hti⟩
            rcases (BF_filter_mid n m E r t).mp htB with rfl | rfl | ⟨r', hp', rfl⟩
            · rfl
            · rw [mem_lift_link_iff, eq_comm, decide_eq_true_eq] at htL
              exact False.elim (htL ⟨r, hrS, le_rfl, rfl⟩)
            · rw [mem_lift_link_iff, eq_comm, decide_eq_false_iff_not, not_not] at htL
              obtain ⟨s, hsS, hr's, hsE⟩ := htL
              have ⟨hrr', hEr'⟩ := (prev_eq_n_plus_iff n m E i r' r).mp hp'
              have heq := hAtMostOne s hsS r hrS (hsE.trans hEr'.1.symm) rfl
              subst heq
              exact False.elim (not_lt_of_ge hr's hrr')
          · rintro rfl
            exact ⟨(lift_subset_and_ext n m E S).2 r |>.mpr hrS, rfl⟩
        rw [hfilt, Finset.card_singleton]
      · by_cases hgt : ∃ s ∈ S, r < s ∧ E s i = E r i
        · obtain ⟨s0, hs0S, hrs0, hs0E⟩ := hgt
          obtain ⟨r', hp', hsucc⟩ := exists_succ_index n m E i r ⟨s0, hrs0, hs0E⟩
          have hfilt : (liftF n m E S).filter (fun t => t i = n + r.val) = {linkF n m E i r' false} := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨htL, hti⟩
              have htB : t ∈ (BF n m E).filter (fun t => t i = n + r.val) :=
                Finset.mem_filter.mpr ⟨hsub htL, hti⟩
              rcases (BF_filter_mid n m E r t).mp htB with rfl | rfl | ⟨r2, hp2, rfl⟩
              · exact False.elim (hrS ((lift_subset_and_ext n m E S).2 r |>.mp htL))
              · rw [mem_lift_link_iff, eq_comm, decide_eq_true_eq] at htL
                exact False.elim (htL ⟨s0, hs0S, le_of_lt hrs0, hs0E⟩)
              · rw [prev_unique_succ n m E i hp2 hp']
            · rintro rfl
              refine ⟨?_, ?_⟩
              · rw [mem_lift_link_iff]
                have hex' : ∃ s ∈ S, r' ≤ s ∧ E s i = E r' i :=
                  ⟨s0, hs0S, (hsucc s0).mp ⟨hrs0, hs0E⟩⟩
                simp [hex']
              · unfold linkF; rw [if_pos rfl]; exact hp'
          rw [hfilt, Finset.card_singleton]
        · have hno : ¬∃ s ∈ S, r ≤ s ∧ E s i = E r i := by
            rintro ⟨s, hsS, hrs, hsE⟩
            rcases eq_or_lt_of_le hrs with rfl | hlt
            · exact hrS hsS
            · exact hgt ⟨s, hsS, hlt, hsE⟩
          have hfilt : (liftF n m E S).filter (fun t => t i = n + r.val) = {linkF n m E i r true} := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨htL, hti⟩
              have htB : t ∈ (BF n m E).filter (fun t => t i = n + r.val) :=
                Finset.mem_filter.mpr ⟨hsub htL, hti⟩
              rcases (BF_filter_mid n m E r t).mp htB with rfl | rfl | ⟨r2, hp2, rfl⟩
              · exact False.elim (hrS ((lift_subset_and_ext n m E S).2 r |>.mp htL))
              · rfl
              · rw [mem_lift_link_iff, eq_comm, decide_eq_false_iff_not, not_not] at htL
                obtain ⟨s, hsS, hr2s, hsE⟩ := htL
                have ⟨hrr2, hEr2, _⟩ := (prev_eq_n_plus_iff n m E i r2 r).mp hp2
                exact False.elim (hgt ⟨s, hsS, lt_of_lt_of_le hrr2 hr2s, hsE.trans hEr2.symm⟩)
            · rintro rfl
              refine ⟨?_, ?_⟩
              · rw [mem_lift_link_iff]; simp [hno]
              · unfold linkF; rw [if_pos rfl]; rfl
          rw [hfilt, Finset.card_singleton]
    · by_cases hj2 : j < n + 3 * m
      · have hact : activeF n m x i j := Or.inr ⟨by omega, hj2⟩
        rw [if_pos hact]
        obtain ⟨h, r, hne, hiff⟩ := BF_filter_high n m E (by omega) hj2
        let b := decide (¬∃ s ∈ S, r ≤ s ∧ E s h = E r h)
        have hfilt : (liftF n m E S).filter (fun t => t i = j) = {linkF n m E h r b} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨htL, hti⟩
            have htB : t ∈ (BF n m E).filter (fun t => t i = j) :=
              Finset.mem_filter.mpr ⟨hsub htL, hti⟩
            rcases (hiff t).mp htB with rfl | rfl
            · have hb := (mem_lift_link_iff n m E S h r false).mp htL
              exact congrArg (linkF n m E h r) hb
            · have hb := (mem_lift_link_iff n m E S h r true).mp htL
              exact congrArg (linkF n m E h r) hb
          · rintro rfl
            refine ⟨(mem_lift_link_iff n m E S h r b).mpr rfl, ?_⟩
            have hmemB : linkF n m E h r b ∈ (BF n m E).filter (fun t => t i = j) := by
              rw [hiff]; cases b <;> simp
            exact (Finset.mem_filter.mp hmemB).2
        rw [hfilt, Finset.card_singleton]
      · have hnact : ¬ activeF n m x i j := by
          rintro (⟨a, _, ha⟩ | ⟨_, hlt⟩)
          · have := a.isLt; omega
          · omega
        rw [if_neg hnact]
        have hempty : (liftF n m E S).filter (fun t => t i = j) = ∅ := by
          ext t
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro htL hti
          have := BF_bound n m E t (hsub htL) i
          omega
        rw [hempty, Finset.card_empty]

lemma exactOn_exists_unique (x : Fin 3 → Finset (Fin n)) (W : Finset (Fin 3 → Nat))
    (hW : W ⊆ BF n m E) (hex : exactOnF n m x W) :
    ∃! S : Finset (Fin m), oldF n m E x S ∧ liftF n m E S = W := by
  -- Step 1: For every (h, r), exactly one of link h r false / link h r true is in W
  let c : Fin 3 → Fin m → Bool := fun h r => decide (linkF n m E h r true ∈ W)
  have hlink_iff : ∀ (h : Fin 3) (r : Fin m) (b : Bool), linkF n m E h r b ∈ W ↔ b = c h r := by
    intro h r b
    let i : Fin 3 := ⟨(h.val + 2) % 3, by omega⟩
    have hne : h ≠ i := by fin_cases h <;> decide
    have hmod : (h.val + 3 - i.val) % 3 = 1 := by fin_cases h <;> decide
    let j := n + m + r.val
    have hj1 : n + m ≤ j := by dsimp [j]; omega
    have hj2 : j < n + 3 * m := by dsimp [j]; have := r.isLt; omega
    have hcard := hex i j
    have hact : activeF n m x i j := Or.inr ⟨by omega, hj2⟩
    rw [if_pos hact] at hcard
    have hBi : ∀ t, t ∈ (BF n m E).filter (fun t => t i = j) ↔
        t = linkF n m E h r false ∨ t = linkF n m E h r true := by
      obtain ⟨h', r', _, hiff'⟩ := BF_filter_high n m E hj1 hj2
      have hfalse_in : linkF n m E h r false ∈ (BF n m E).filter (fun t => t i = j) := by
        rw [Finset.mem_filter]
        refine ⟨(mem_BF_iff n m E _).mpr (Or.inr ⟨h, r, false, rfl⟩), ?_⟩
        unfold linkF; rw [if_neg (Ne.symm hne), hmod]; dsimp [j]; omega
      rcases (hiff' _).mp hfalse_in with heq | heq
      · obtain ⟨rfl, rfl, _⟩ := link_inj n m E heq; exact hiff'
      · obtain ⟨_, _, hbot⟩ := link_inj n m E heq; exact False.elim (Bool.noConfusion hbot)
    have hWsub : W.filter (fun t => t i = j) ⊆ {linkF n m E h r false, linkF n m E h r true} := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have htB : t ∈ (BF n m E).filter (fun t => t i = j) := Finset.mem_filter.mpr ⟨hW ht.1, ht.2⟩
      rcases (hBi t).mp htB with rfl | rfl <;> simp
    have hne_ft : linkF n m E h r false ≠ linkF n m E h r true := by
      intro heq; exact Bool.noConfusion (link_inj n m E heq).2.2
    have hti_f : linkF n m E h r false i = j := by
      unfold linkF; rw [if_neg (Ne.symm hne), hmod]; dsimp [j]; omega
    have hti_t : linkF n m E h r true i = j := by
      unfold linkF; rw [if_neg (Ne.symm hne), hmod]; dsimp [j]; omega
    have hxor : (linkF n m E h r false ∈ W) ↔ (linkF n m E h r true ∉ W) := by
      constructor
      · intro hf ht
        have h2 : {linkF n m E h r false, linkF n m E h r true} ⊆ W.filter (fun t => t i = j) := by
          intro t ht0
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht0
          rcases ht0 with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hf, hti_f⟩
          · exact Finset.mem_filter.mpr ⟨ht, hti_t⟩
        have hle := Finset.card_le_card h2
        rw [Finset.card_pair hne_ft, hcard] at hle
        omega
      · intro hnt
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (fun t => t i = j)).card)
        have ht0 := hWsub ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht0
        rw [Finset.mem_filter] at ht
        rcases ht0 with rfl | rfl
        · exact ht.1
        · exact False.elim (hnt ht.1)
    cases b
    · dsimp [c]
      rw [hxor]
      simp
    · dsimp [c]
      simp
  -- Step 2: Define S and prove backward induction along every chain!
  let S : Finset (Fin m) := Finset.univ.filter (fun r => extF n m r ∈ W)
  have hS_iff : ∀ r : Fin m, r ∈ S ↔ extF n m r ∈ W := by
    intro r; simp [S]
  have hback : ∀ (d : Nat) (h : Fin 3) (r : Fin m), m - r.val ≤ d →
      (S.filter (fun s => r ≤ s ∧ E s h = E r h)).card = if c h r = false then 1 else 0 := by
    intro d
    induction d with
    | zero =>
      intro h r hr
      have := r.isLt; omega
    | succ d ih =>
      intro h r hr
      have hcard := hex h (n + r.val)
      have hact : activeF n m x h (n + r.val) := Or.inr ⟨by omega, by have := r.isLt; omega⟩
      rw [if_pos hact] at hcard
      -- Partition {s ∈ S | r ≤ s ∧ E s h = E r h} into {r} (if r ∈ S) and {s ∈ S | r < s ∧ E s h = E r h}
      let Sge := S.filter (fun s => r ≤ s ∧ E s h = E r h)
      let Sgt := S.filter (fun s => r < s ∧ E s h = E r h)
      have hSgt_card : Sgt.card =
          if ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false then 1 else 0 := by
        by_cases hex_gt : ∃ u : Fin m, r < u ∧ E u h = E r h
        · obtain ⟨r', hp', hsucc⟩ := exists_succ_index n m E h r hex_gt
          have hrr' : r < r' := ((prev_eq_n_plus_iff n m E h r' r).mp hp').1
          have hSgt_eq : Sgt = S.filter (fun s => r' ≤ s ∧ E s h = E r' h) := by
            ext s
            simp only [Sgt, Finset.mem_filter]
            exact and_congr_right (fun _ => hsucc s)
          rw [hSgt_eq, ih h r' (by have : r.val < r'.val := hrr'; omega)]
          have hcond : (∃ r2 : Fin m, prevF n m E h r2 = n + r.val ∧ c h r2 = false) ↔
              c h r' = false := by
            constructor
            · rintro ⟨r2, hp2, hc2⟩
              rwa [prev_unique_succ n m E h hp2 hp'] at hc2
            · intro hc'; exact ⟨r', hp', hc'⟩
          split_ifs with h1 h2 h2
          · rfl
          · exact False.elim (h2 (hcond.mpr h1))
          · exact False.elim (h1 (hcond.mp h2))
          · rfl
        · have hempty : Sgt = ∅ := by
            ext s; simp only [Sgt, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hgt1 hgt2; exact hex_gt ⟨s, hgt1, hgt2⟩
          have hno : ¬∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false := by
            rintro ⟨r', hp', _⟩
            have ⟨h1, h2, _⟩ := (prev_eq_n_plus_iff n m E h r' r).mp hp'
            exact hex_gt ⟨r', h1, h2.symm⟩
          rw [hempty, Finset.card_empty, if_neg hno]
      have hSge_card : Sge.card = (if r ∈ S then 1 else 0) + Sgt.card := by
        by_cases hrS : r ∈ S
        · rw [if_pos hrS]
          have hEq : Sge = insert r Sgt := by
            ext s
            simp only [Sge, Sgt, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hsS, hrs, hsE⟩
              rcases eq_or_lt_of_le hrs with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨hsS, hlt, hsE⟩
            · rintro (rfl | ⟨hsS, hlt, hsE⟩)
              · exact ⟨hrS, le_rfl, rfl⟩
              · exact ⟨hsS, le_of_lt hlt, hsE⟩
          have hnot : r ∉ Sgt := by simp [Sgt]
          rw [hEq, Finset.card_insert_of_notMem hnot]; omega
        · rw [if_neg hrS, Nat.zero_add]
          congr 1; ext s
          simp only [Sge, Sgt, Finset.mem_filter]
          constructor
          · rintro ⟨hsS, hrs, hsE⟩
            rcases eq_or_lt_of_le hrs with rfl | hlt
            · exact False.elim (hrS hsS)
            · exact ⟨hsS, hlt, hsE⟩
          · rintro ⟨hsS, hlt, hsE⟩
            exact ⟨hsS, le_of_lt hlt, hsE⟩
      -- Count W.filter (fun t => t h = n + r.val) directly in terms of the 3 disjoint candidates!
      let A1 : Finset (Fin 3 → Nat) := if r ∈ S then {extF n m r} else ∅
      let A2 : Finset (Fin 3 → Nat) := if c h r = true then {linkF n m E h r true} else ∅
      let A3 : Finset (Fin 3 → Nat) :=
        if hex' : ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false then
          {linkF n m E h (Classical.choose hex') false}
        else ∅
      have hW_eq : W.filter (fun t => t h = n + r.val) = A1 ∪ (A2 ∪ A3) := by
        ext t
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union]
        constructor
        · rintro ⟨htW, hth⟩
          have htB : t ∈ (BF n m E).filter (fun t => t h = n + r.val) :=
            Finset.mem_filter.mpr ⟨hW htW, hth⟩
          rcases (BF_filter_mid n m E r t).mp htB with rfl | rfl | ⟨r2, hp2, rfl⟩
          · left; dsimp [A1]; rw [if_pos ((hS_iff r).mpr htW)]; simp
          · right; left; dsimp [A2]
            have hct : c h r = true := ((hlink_iff h r true).mp htW).symm
            rw [if_pos hct]; simp
          · right; right; dsimp [A3]
            have hcf : c h r2 = false := ((hlink_iff h r2 false).mp htW).symm
            have hex' : ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false := ⟨r2, hp2, hcf⟩
            rw [dif_pos hex', Finset.mem_singleton]
            have hspec := Classical.choose_spec hex'
            rw [prev_unique_succ n m E h hp2 hspec.1]
        · rintro (h1 | h2 | h3)
          · dsimp [A1] at h1; split_ifs at h1 with hrS
            · rw [Finset.mem_singleton] at h1; subst h1
              exact ⟨(hS_iff r).mp hrS, rfl⟩
            · simp at h1
          · dsimp [A2] at h2; split_ifs at h2 with hct
            · rw [Finset.mem_singleton] at h2; subst h2
              exact ⟨(hlink_iff h r true).mpr hct.symm, by unfold linkF; rw [if_pos rfl]; rfl⟩
            · simp at h2
          · dsimp [A3] at h3; split_ifs at h3 with hex'
            · rw [Finset.mem_singleton] at h3; subst h3
              have hspec := Classical.choose_spec hex'
              exact ⟨(hlink_iff h _ false).mpr hspec.2.symm, by unfold linkF; rw [if_pos rfl]; exact hspec.1⟩
            · simp at h3
      have hd23 : Disjoint A2 A3 := by
        rw [Finset.disjoint_left]
        intro t ht2 ht3
        dsimp [A2] at ht2; dsimp [A3] at ht3
        split_ifs at ht2 <;> split_ifs at ht3 <;> try simp at ht2 ht3
        exact Bool.noConfusion (link_inj n m E (ht2.symm.trans ht3)).2.2
      have hd1 : Disjoint A1 (A2 ∪ A3) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht23
        dsimp [A1] at ht1; split_ifs at ht1; swap; simp at ht1
        rw [Finset.mem_singleton] at ht1; subst ht1
        rcases Finset.mem_union.mp ht23 with ht2 | ht3
        · dsimp [A2] at ht2; split_ifs at ht2; swap; simp at ht2
          rw [Finset.mem_singleton] at ht2
          exact ext_ne_link n m E r r h true ht2
        · dsimp [A3] at ht3; split_ifs at ht3; swap; simp at ht3
          rw [Finset.mem_singleton] at ht3
          exact ext_ne_link n m E r _ h false ht3
      have hA1 : A1.card = if r ∈ S then 1 else 0 := by dsimp [A1]; split_ifs <;> simp
      have hA2 : A2.card = if c h r = true then 1 else 0 := by dsimp [A2]; split_ifs <;> simp
      have hA3 : A3.card =
          if ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false then 1 else 0 := by
        dsimp [A3]; split_ifs <;> simp
      rw [hW_eq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23,
        hA1, hA2, hA3] at hcard
      change Sge.card = if c h r = false then 1 else 0
      rw [hSge_card, hSgt_card]
      by_cases hrS : r ∈ S <;>
        by_cases hex' : ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false <;>
        cases hcr : c h r <;> simp [hrS, hex', hcr] at hcard ⊢ <;> omega
  -- Step 3: Deduce lift S = W and old x S and uniqueness!
  have hlift : liftF n m E S = W := by
    ext t
    constructor
    · intro htL
      have htB := (lift_subset_and_ext n m E S).1 htL
      rcases (mem_BF_iff n m E t).mp htB with ⟨r, rfl⟩ | ⟨h, r, b, rfl⟩
      · exact (hS_iff r).mp ((lift_subset_and_ext n m E S).2 r |>.mp htL)
      · rw [mem_lift_link_iff] at htL
        rw [hlink_iff]
        have hbc := hback m h r (by omega)
        rw [htL]
        cases hcr : c h r
        · rw [if_pos hcr] at hbc
          obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun s => r ≤ s ∧ E s h = E r h)).card)
          rw [Finset.mem_filter] at hs
          have : ∃ s ∈ S, r ≤ s ∧ E s h = E r h := ⟨s, hs.1, hs.2⟩
          simp [this]
        · rw [if_neg (by simp [hcr])] at hbc
          have : ¬∃ s ∈ S, r ≤ s ∧ E s h = E r h := by
            rintro ⟨s, hsS, hrs, hsE⟩
            have hpos : 0 < (S.filter (fun s => r ≤ s ∧ E s h = E r h)).card :=
              Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hrs, hsE⟩⟩
            omega
          simp [this]
    · intro htW
      rcases (mem_BF_iff n m E t).mp (hW htW) with ⟨r, rfl⟩ | ⟨h, r, b, rfl⟩
      · exact (lift_subset_and_ext n m E S).2 r |>.mpr ((hS_iff r).mpr htW)
      · rw [hlink_iff] at htW
        rw [mem_lift_link_iff, htW]
        have hbc := hback m h r (by omega)
        cases hcr : c h r
        · rw [if_pos hcr] at hbc
          obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun s => r ≤ s ∧ E s h = E r h)).card)
          rw [Finset.mem_filter] at hs
          have : ∃ s ∈ S, r ≤ s ∧ E s h = E r h := ⟨s, hs.1, hs.2⟩
          simp [this]
        · rw [if_neg (by simp [hcr])] at hbc
          have : ¬∃ s ∈ S, r ≤ s ∧ E s h = E r h := by
            rintro ⟨s, hsS, hrs, hsE⟩
            have hpos : 0 < (S.filter (fun s => r ≤ s ∧ E s h = E r h)).card :=
              Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hrs, hsE⟩⟩
            omega
          simp [this]
  have hold : oldF n m E x S := by
    intro h a
    have hcard := hex h a.val
    have hact : activeF n m x h a.val ↔ a ∈ x h := by
      unfold activeF
      constructor
      · rintro (⟨a', ha', heq⟩ | ⟨hge, _⟩)
        · have : a' = a := Fin.ext heq; rwa [← this]
        · have := a.isLt; omega
      · intro ha; exact Or.inl ⟨a, ha, rfl⟩
    by_cases hex_a : ∃ s : Fin m, E s h = a
    · obtain ⟨r0, hp0, hmin0⟩ := exists_min_index n m E h a hex_a
      have hEr0 : E r0 h = a := Fin.ext ((prev_eq_lt_n_iff n m E h r0 a.isLt).mp hp0).1
      have hS_eq : S.filter (fun s => E s h = a) = S.filter (fun s => r0 ≤ s ∧ E s h = E r0 h) := by
        ext s; simp only [Finset.mem_filter, hEr0]
        exact and_congr_right (fun _ => ⟨fun hs => ⟨hmin0 s hs, hs⟩, And.right⟩)
      rw [hS_eq, hback m h r0 (by omega)]
      have hW_eq : W.filter (fun t => t h = a.val) =
          if c h r0 = false then {linkF n m E h r0 false} else ∅ := by
        ext t
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨htW, hth⟩
          have htB : t ∈ (BF n m E).filter (fun t => t h = a.val) :=
            Finset.mem_filter.mpr ⟨hW htW, hth⟩
          obtain ⟨r1, hp1, rfl⟩ := (BF_filter_lt_n n m E a.isLt t).mp htB
          rw [prev_unique_lt_n n m E h a.isLt hp1 hp0] at htW ⊢
          have hcf : c h r0 = false := ((hlink_iff h r0 false).mp htW).symm
          rw [if_pos hcf, Finset.mem_singleton]
        · intro ht0
          split_ifs at ht0 with hcf
          · rw [Finset.mem_singleton] at ht0; subst ht0
            exact ⟨(hlink_iff h r0 false).mpr hcf.symm, by unfold linkF; rw [if_pos rfl]; exact hp0⟩
          · simp at ht0
      rw [hW_eq] at hcard
      split_ifs at hcard with h1 h2 h2
      · rw [if_pos h1, if_pos (hact.mp h2)]
      · simp at hcard
      · simp at hcard
      · rw [if_neg h1, if_neg (fun ha => h2 (hact.mpr ha))]
    · have hemptyS : S.filter (fun s => E s h = a) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hs; exact hex_a ⟨s, hs⟩
      have hemptyW : W.filter (fun t => t h = a.val) = ∅ := by
        ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro htW hth
        have htB : t ∈ (BF n m E).filter (fun t => t h = a.val) :=
          Finset.mem_filter.mpr ⟨hW htW, hth⟩
        obtain ⟨r1, hp1, _⟩ := (BF_filter_lt_n n m E a.isLt t).mp htB
        have hEr1 := ((prev_eq_lt_n_iff n m E h r1 a.isLt).mp hp1).1
        exact hex_a ⟨r1, Fin.ext hEr1⟩
      rw [hemptyW, Finset.card_empty] at hcard
      have hna : a ∉ x h := by
        intro ha
        rw [if_pos (hact.mpr ha)] at hcard
        omega
      rw [hemptyS, Finset.card_empty, if_neg hna]
  refine ⟨S, ⟨hold, hlift⟩, ?_⟩
  rintro S' ⟨_, hlift'⟩
  ext r
  rw [hS_iff, ← hlift', (lift_subset_and_ext n m E S').2 r]

end Main

end PEqualNP.Outside.L_meta_61142_aux

namespace PEqualNP.SparseDegree

open PEqualNP.Outside.L_meta_61135.Compiler

variable {v m : Nat} {β : Type*} [DecidableEq β]

def suffixSignal (key : Fin m → β) (p : Fin m → Sig v) (r : Fin m) : Sig v :=
  fun X => decide (∃ s : Fin m, r ≤ s ∧ key s = key r ∧ p s X = true)

theorem suffix_true (key : Fin m → β) (p : Fin m → Sig v) (r : Fin m) (X : Fin v → Bool) :
    suffixSignal key p r X = true ↔ ∃ s : Fin m, r ≤ s ∧ key s = key r ∧ p s X = true := by
  simp only [suffixSignal, decide_eq_true_eq]

private theorem firstLater (key : Fin m → β) (r : Fin m)
    (existsLater : ∃ s : Fin m, r < s ∧ key s = key r) :
    ∃ q : Fin m, r < q ∧ key q = key r ∧
      ∀ s : Fin m, r < s → key s = key r → q ≤ s := by
  let later := Finset.univ.filter fun s : Fin m => r < s ∧ key s = key r
  have mem (s : Fin m) : s ∈ later ↔ r < s ∧ key s = key r := by simp [later]
  obtain ⟨s, hs⟩ := existsLater
  have nonempty : later.Nonempty := ⟨s, (mem s).mpr hs⟩
  let q := later.min' nonempty
  have hq := (mem q).mp (Finset.min'_mem later nonempty)
  exact ⟨q, hq.1, hq.2, fun t ht same => Finset.min'_le later t ((mem t).mpr ⟨ht, same⟩)⟩

theorem suffix_next (key : Fin m → β) (p : Fin m → Sig v) {r q : Fin m}
    (later : r < q) (same : key q = key r)
    (first : ∀ s : Fin m, r < s → key s = key r → q ≤ s) :
    suffixSignal key p r = bor (p r) (suffixSignal key p q) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [bor, Bool.or_eq_true, suffix_true]
  constructor
  · rintro ⟨s, hrs, sameClass, hs⟩
    rcases lt_or_eq_of_le hrs with before | rfl
    · exact Or.inr ⟨s, first s before sameClass, sameClass.trans same.symm, hs⟩
    · exact Or.inl hs
  · rintro (here | ⟨s, hrs, sameClass, hs⟩)
    · exact ⟨r, le_rfl, rfl, here⟩
    · exact ⟨s, later.le.trans hrs, sameClass.trans same, hs⟩

theorem suffix_last (key : Fin m → β) (p : Fin m → Sig v) (r : Fin m)
    (last : ¬ ∃ s : Fin m, r < s ∧ key s = key r) : suffixSignal key p r = p r := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [suffix_true]
  constructor
  · rintro ⟨s, hrs, same, hs⟩
    rcases lt_or_eq_of_le hrs with before | rfl
    · exact (last ⟨s, before, same⟩).elim
    · exact hs
  · intro here
    exact ⟨r, le_rfl, rfl, here⟩

private theorem one_suffix (key : Fin m → β) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) (r : Fin m)
    (rest : ∀ q, r < q → suffixSignal key p q ∈ A) :
    Build A {suffixSignal key p r} 1 := by
  by_cases existsLater : ∃ s : Fin m, r < s ∧ key s = key r
  · obtain ⟨q, later, same, first⟩ := firstLater key r existsLater
    rw [suffix_next key p later same first]
    exact orG (hp r) (rest q later)
  · rw [suffix_last key p r existsLater]
    have same : bor (p r) (fun _ => false) = p r := by
      funext X
      exact Bool.or_false _
    rw [← same]
    exact orG (hp r) hfalse

private def suffixRange (key : Fin m → β) (p : Fin m → Sig v) (n : Nat) : Set (Sig v) :=
  {u | ∃ r : Fin m, n ≤ r.val ∧ u = suffixSignal key p r}

theorem suffixes (key : Fin m → β) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A (Set.range (suffixSignal key p)) m := by
  have descend : ∀ k ≤ m, Build A (suffixRange key p (m-k)) k := by
    intro k
    induction k with
    | zero =>
      intro _
      apply idle
      rintro _ ⟨r, hr, _⟩
      have bound := r.isLt
      omega
    | succ k ih =>
      intro bound
      let r : Fin m := ⟨m-(k+1), by omega⟩
      have done := ih (by omega)
      have current : Build (A ∪ suffixRange key p (m-k)) {suffixSignal key p r} 1 := by
        apply one_suffix key p (fun q => Or.inl (hp q)) (Or.inl hfalse) r
        intro q later
        have hv : r.val < q.val := later
        exact Or.inr ⟨q, by dsimp [r] at hv; omega, rfl⟩
      refine relax (seq done current) le_rfl ?_ le_rfl
      rintro _ ⟨q,hq,rfl⟩
      by_cases done : m-k ≤ q.val
      · exact Or.inl ⟨q,done,rfl⟩
      · have same : q = r := Fin.ext (by dsimp [r]; omega)
        exact Or.inr (congrArg (suffixSignal key p) same)
  refine relax (descend m le_rfl) le_rfl ?_ le_rfl
  rintro _ ⟨r,rfl⟩
  exact ⟨r, by omega, rfl⟩

theorem suffixes_with_negations (key : Fin m → β) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A (Set.range (suffixSignal key p) ∪ Set.range (fun r => bnt (suffixSignal key p r))) (2*m) := by
  have positive := suffixes key p hp hfalse
  have negative := finG (A := A ∪ Set.range (suffixSignal key p))
    (fun r => bnt (suffixSignal key p r)) 1
    (fun r => notG (Or.inr ⟨r,rfl⟩))
  exact relax (seq positive negative) le_rfl le_rfl (by omega)

end PEqualNP.SparseDegree

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples PEqualNP.Outside.L_meta_61142_aux

variable {v m : Nat} {len : Fin m → Nat}

def width (v : Nat) {m : Nat} (len : Fin m → Nat) := 3*v + 2*occurrences len + m

private theorem card_left (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Fintype.card (Left v len) = width v len := by
  simp only [Left, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, card_occurrences, width]
  omega

private theorem budget_le_width (v : Nat) {m : Nat} (len : Fin m → Nat) :
    budget v len ≤ width v len := by unfold budget slots width; omega

noncomputable def leftEmbed (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Left v len ↪ Fin (width v len) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (card_left v len).le)

noncomputable def middleEmbed (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Middle v len ↪ Fin (width v len) :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (card_middle (v := v) (len := len) ▸ budget_le_width v len))

noncomputable def rightEmbed (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Right v len ↪ Fin (width v len) :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (card_right (v := v) (len := len) ▸ budget_le_width v len))

noncomputable def encodeTrip (t : Triple v len) : Fin 3 → Fin (width v len) :=
  ![leftEmbed v len t.1, middleEmbed v len t.2.1, rightEmbed v len t.2.2]

theorem encodeTrip_injective : Function.Injective (encodeTrip (v := v) (len := len)) := by
  intro t u eq
  have a : t.1 = u.1 := (leftEmbed v len).injective (congrFun eq 0)
  have b : t.2.1 = u.2.1 := (middleEmbed v len).injective (congrFun eq 1)
  have c : t.2.2 = u.2.2 := (rightEmbed v len).injective (congrFun eq 2)
  exact Prod.ext a (Prod.ext b c)

variable (U : Finset (Fin v)) (F : Formula v m len)

noncomputable def count := (Board U F).card

noncomputable def enum : Fin (count U F) ≃ {t // t ∈ Board U F} :=
  (finCongr (by simp [count])).trans (Fintype.equivFin _).symm

noncomputable def E (r : Fin (count U F)) : Fin 3 → Fin (width v len) :=
  encodeTrip (enum U F r).val

private theorem enum_val_injective :
    Function.Injective (fun r => (enum U F r).val) :=
  fun _ _ e => (enum U F).injective (Subtype.ext e)

theorem E_injective : Function.Injective (E U F) := by
  intro r s e
  exact enum_val_injective U F (encodeTrip_injective e)

private noncomputable def leftAsked (X : Fin v → Bool) : Finset (Left v len) := by
  classical
  exact Finset.univ.filter (Required X)

noncomputable def menu (X : Fin v → Bool) : Fin 3 → Finset (Fin (width v len)) :=
  ![(leftAsked X).image (leftEmbed v len),
    Finset.univ.image (middleEmbed v len), Finset.univ.image (rightEmbed v len)]

noncomputable def fromIndex (S : Finset (Fin (count U F))) : Finset (Triple v len) := by
  classical
  exact S.image fun r => (enum U F r).val

noncomputable def toIndex (W : Finset (Triple v len)) : Finset (Fin (count U F)) := by
  classical
  exact (W ∩ Board U F).attach.image fun t =>
    (enum U F).symm ⟨t.val, (Finset.mem_inter.mp t.property).2⟩

theorem mem_fromIndex {S : Finset (Fin (count U F))} {t : Triple v len} :
    t ∈ fromIndex U F S ↔ ∃ r ∈ S, (enum U F r).val = t := by
  classical
  exact Finset.mem_image

theorem mem_toIndex {W : Finset (Triple v len)} {r : Fin (count U F)} :
    r ∈ toIndex U F W ↔ (enum U F r).val ∈ W := by
  classical
  constructor
  · intro hr
    obtain ⟨t, _, he⟩ := Finset.mem_image.mp hr
    have e := congrArg (fun s => (enum U F s).val) he
    rw [Equiv.apply_symm_apply] at e
    exact e ▸ (Finset.mem_inter.mp t.property).1
  · intro hr
    let t : ↥(W ∩ Board U F) :=
      ⟨(enum U F r).val, Finset.mem_inter.mpr ⟨hr,(enum U F r).property⟩⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_attach _ t,?_⟩
    apply (enum U F).injective
    rw [Equiv.apply_symm_apply]

theorem from_to (W : Finset (Triple v len)) (sub : W ⊆ Board U F) :
    fromIndex U F (toIndex U F W) = W := by
  ext t
  rw [mem_fromIndex]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (mem_toIndex U F).mp hr
  · intro ht
    let r := (enum U F).symm ⟨t, sub ht⟩
    have value : (enum U F r).val = t := by
      simp [r]
    exact ⟨r,(mem_toIndex U F).mpr (value.symm ▸ ht),value⟩

theorem to_from (S : Finset (Fin (count U F))) :
    toIndex U F (fromIndex U F S) = S := by
  ext r
  rw [mem_toIndex, mem_fromIndex]
  constructor
  · rintro ⟨s,hs,same⟩
    exact enum_val_injective U F same ▸ hs
  · exact fun hr => ⟨r,hr,rfl⟩

private theorem filter_count {α : Type} [DecidableEq α] (S : Finset (Fin (count U F)))
    (coord : Triple v len → α) (a : α) :
    ((fromIndex U F S).filter (fun t => coord t = a)).card =
      (S.filter (fun r => coord (enum U F r).val = a)).card := by
  classical
  have imageEq : (fromIndex U F S).filter (fun t => coord t = a) =
      fromIndex U F (S.filter (fun r => coord (enum U F r).val = a)) := by
    ext t
    simp only [Finset.mem_filter, mem_fromIndex]
    constructor
    · rintro ⟨⟨r,hr,he⟩,ha⟩
      exact ⟨r,⟨hr,he.symm ▸ ha⟩,he⟩
    · rintro ⟨r,⟨hr,ha⟩,he⟩
      exact ⟨⟨r,hr,he⟩,he ▸ ha⟩
  rw [imageEq, fromIndex, Finset.card_image_of_injective _ (enum_val_injective U F)]

private theorem raw_bank_exact {T α : Type} [DecidableEq α]
    (W : Finset T) (coord : T → α) (asked : Finset α) :
    (∀ a, (W.filter (fun t => coord t = a)).card = if a ∈ asked then 1 else 0) ↔
      (∀ a, a ∈ asked ↔ ∃ t ∈ W, coord t = a) ∧ Set.InjOn coord W := by
  classical
  constructor
  · intro h
    have atMost (a : α) : (W.filter (fun t => coord t = a)).card ≤ 1 := by
      rw [h]
      split <;> omega
    refine ⟨fun a => ?_, ?_⟩
    · have cert : (W.filter (fun t => coord t = a)).Nonempty ↔ a ∈ asked := by
        rw [← Finset.card_pos, h]
        by_cases ha : a ∈ asked <;> simp [ha]
      simpa only [Finset.Nonempty, Finset.mem_filter] using cert.symm
    · intro t ht u hu same
      exact (Finset.card_le_one.mp (atMost (coord u))) t
        (Finset.mem_filter.mpr ⟨ht,same⟩) u (Finset.mem_filter.mpr ⟨hu,rfl⟩)
  · rintro ⟨covers, separate⟩ a
    have atMost : (W.filter (fun t => coord t = a)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro t ht u hu
      obtain ⟨ht,et⟩ := Finset.mem_filter.mp ht
      obtain ⟨hu,eu⟩ := Finset.mem_filter.mp hu
      exact separate ht hu (et.trans eu.symm)
    by_cases ha : a ∈ asked
    · obtain ⟨t,ht,et⟩ := (covers a).mp ha
      have positive := Finset.card_pos.mpr
        (show (W.filter (fun t => coord t = a)).Nonempty from
          ⟨t,Finset.mem_filter.mpr ⟨ht,et⟩⟩)
      rw [ite_eq_left ha]
      omega
    · rw [ite_eq_right ha, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      exact ha ((covers a).mpr ⟨t,ht'.1,ht'.2⟩)

private theorem bank_exact {α : Type} [DecidableEq α] (S : Finset (Fin (count U F)))
    (coord : Triple v len → α) (ren : α ↪ Fin (width v len)) (asked : Finset α) :
    (∀ j, (S.filter (fun r => ren (coord (enum U F r).val) = j)).card =
      if j ∈ asked.image ren then 1 else 0) ↔
    (∀ a, a ∈ asked ↔ ∃ t ∈ fromIndex U F S, coord t = a) ∧
      Set.InjOn coord (fromIndex U F S) := by
  classical
  have mem (a : α) : ren a ∈ asked.image ren ↔ a ∈ asked := by
    simp [Finset.mem_image, ren.injective.eq_iff]
  have matchCount (a : α) :
      (S.filter (fun r => ren (coord (enum U F r).val) = ren a)).card =
      ((fromIndex U F S).filter (fun t => coord t = a)).card := by
    rw [filter_count U F S coord a]
    simp only [ren.injective.eq_iff]
  rw [← raw_bank_exact]
  constructor
  · intro h a
    rw [← matchCount a, h]
    simp only [mem]
  · intro h j
    by_cases available : ∃ a, ren a = j
    · obtain ⟨a,rfl⟩ := available
      rw [matchCount, h]
      simp only [mem]
    · have unasked : j ∉ asked.image ren := by
        intro hj
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hj
        exact available ⟨a,ha⟩
      rw [ite_eq_right unasked, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact available ⟨coord (enum U F r).val, (Finset.mem_filter.mp hr).2⟩

private theorem separate_right {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : Set.InjOn (fun t : Triple v len => t.2.2) W := by
  apply Finset.injOn_of_card_image_eq
  have surj : W.image (fun t => t.2.2) = Finset.univ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact cover.2.2.2 c
  rw [surj, Finset.card_univ, card_right, cover_card cover]

theorem old_iff (X : Fin v → Bool) (S : Finset (Fin (count U F))) :
    oldF (width v len) (count U F) (E U F) (menu X) S ↔
      Covers X (fromIndex U F S) := by
  classical
  let W := fromIndex U F S
  have first := bank_exact U F S (fun t => t.1) (leftEmbed v len) (leftAsked X)
  have second := bank_exact U F S (fun t => t.2.1) (middleEmbed v len) Finset.univ
  have third := bank_exact U F S (fun t => t.2.2) (rightEmbed v len) Finset.univ
  constructor
  · intro old
    have a := first.mp (old 0)
    have b := second.mp (old 1)
    have c := third.mp (old 2)
    have cap : W.card ≤ budget v len := by
      rw [← Finset.card_image_of_injOn b.2, ← card_middle (v := v) (len := len)]
      exact Finset.card_le_univ _
    refine ⟨cap, ?_, fun j => (b.1 j).mp (Finset.mem_univ _),
      fun j => (c.1 j).mp (Finset.mem_univ _)⟩
    intro j
    simpa [leftAsked] using a.1 j
  · intro cover i j
    fin_cases i
    · exact first.mpr ⟨fun a => by simpa [leftAsked] using cover.2.1 a,
        separate_left cover⟩ j
    · exact second.mpr ⟨fun b => iff_of_true (Finset.mem_univ _) (cover.2.2.1 b),
        separate_middle cover⟩ j
    · exact third.mpr ⟨fun c => iff_of_true (Finset.mem_univ _) (cover.2.2.2 c),
        separate_right cover⟩ j

end PEqualNP.SparseDegree

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples PEqualNP.Outside.L_meta_61142_aux

variable {v m : Nat} {len : Fin m → Nat}
variable (U : Finset (Fin v)) (F : Formula v m len)

noncomputable def degreeBoard : Finset (Fin 3 → Nat) :=
  BF (width v len) (count U F) (E U F)

noncomputable def readIndex (i : Fin v) : Fin (count U F) :=
  (enum U F).symm ⟨cycleTrip F (.inl i) true, mem_board.mpr (Or.inl ⟨.inl i,true,rfl⟩)⟩

noncomputable def readTrip (i : Fin v) : Fin 3 → Nat :=
  extF (width v len) (count U F) (readIndex U F i)

def DegreeSolves (X Y : Fin v → Bool) (W : Finset (Fin 3 → Nat)) : Prop :=
  W ⊆ degreeBoard U F ∧ exactOnF (width v len) (count U F) (menu X) W ∧
    ∀ i, Y i = true ↔ readTrip U F i ∈ W

theorem enum_readIndex (i : Fin v) :
    (enum U F (readIndex U F i)).val = cycleTrip F (.inl i) true := by
  simp [readIndex]

theorem readTrip_mem (i : Fin v) : readTrip U F i ∈ degreeBoard U F := by
  classical
  unfold degreeBoard BF readTrip
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨readIndex U F i,Finset.mem_univ _,rfl⟩

theorem readTrip_mem_lift (W : Finset (Triple v len)) (i : Fin v) :
    readTrip U F i ∈ liftF (width v len) (count U F) (E U F) (toIndex U F W) ↔
      cycleTrip F (.inl i) true ∈ W := by
  rw [readTrip, (lift_subset_and_ext (width v len) (count U F) (E U F) (toIndex U F W)).2,
    mem_toIndex, enum_readIndex]

theorem lift_solves {X Y : Fin v → Bool} {W : Finset (Triple v len)}
    (ok : Solves U F X Y W) :
    DegreeSolves U F X Y (liftF (width v len) (count U F) (E U F) (toIndex U F W)) := by
  have old := (old_iff U F X (toIndex U F W)).2
    (by rw [from_to U F W ok.1]; exact ok.2.1)
  exact ⟨(lift_subset_and_ext (width v len) (count U F) (E U F) (toIndex U F W)).1,
    old_implies_exactOn (width v len) (count U F) (E U F) _ _ old,
    fun i => (ok.2.2 i).trans (readTrip_mem_lift U F W i).symm⟩

theorem recover_degree_solves {X Y : Fin v → Bool} {W : Finset (Fin 3 → Nat)}
    (ok : DegreeSolves U F X Y W) :
    ∃ W₀, Solves U F X Y W₀ ∧
      W = liftF (width v len) (count U F) (E U F) (toIndex U F W₀) := by
  obtain ⟨S, ⟨old, lift_eq⟩, _⟩ :=
    exactOn_exists_unique (width v len) (count U F) (E U F) (menu X) W ok.1 ok.2.1
  let W₀ := fromIndex U F S
  have lift_shape : W = liftF (width v len) (count U F) (E U F) (toIndex U F W₀) := by
    rw [show W₀ = fromIndex U F S from rfl, to_from]
    exact lift_eq.symm
  refine ⟨W₀, ⟨?_, (old_iff U F X S).1 old, ?_⟩, lift_shape⟩
  · intro t ht
    obtain ⟨r,_,rfl⟩ := (mem_fromIndex U F).1 ht
    exact (enum U F r).property
  · intro i
    exact (ok.2.2 i).trans (by rw [lift_shape, readTrip_mem_lift])

theorem degree_solves_card {X Y : Fin v → Bool} {W : Finset (Fin 3 → Nat)}
    (ok : DegreeSolves U F X Y W) : W.card = 3 * count U F + budget v len := by
  classical
  obtain ⟨W₀, ok₀, lift_eq⟩ := recover_degree_solves U F ok
  have size : (toIndex U F W₀).card = budget v len := calc
    (toIndex U F W₀).card = (fromIndex U F (toIndex U F W₀)).card := by
      unfold fromIndex
      rw [Finset.card_image_of_injective _ (show Function.Injective (fun r => (enum U F r).val)
        from fun _ _ eq => (enum U F).injective (Subtype.ext eq))]
    _ = W₀.card := congrArg Finset.card (from_to U F W₀ ok₀.1)
    _ = budget v len := cover_card ok₀.2.1
  rw [lift_eq, lift_card, size]

theorem degreeBoard_card : (degreeBoard U F).card = 7 * count U F :=
  BF_card (width v len) (count U F) (E U F)

theorem degreeBoard_bound {t : Fin 3 → Nat} (ht : t ∈ degreeBoard U F) (i : Fin 3) :
    t i < width v len + 3 * count U F :=
  BF_bound (width v len) (count U F) (E U F) t ht i

noncomputable def degreeSelected {X Y : Fin v → Bool} (sat : Satisfies U F X Y) :
    Finset (Fin 3 → Nat) :=
  liftF (width v len) (count U F) (E U F) (toIndex U F (selected F sat))

theorem degree_selected_solves {X Y : Fin v → Bool} (sat : Satisfies U F X Y) :
    DegreeSolves U F X Y (degreeSelected U F sat) :=
  lift_solves U F (selected_solves F sat)

theorem degree_solves_iff_selected {X Y : Fin v → Bool} (sat : Satisfies U F X Y)
    (W : Finset (Fin 3 → Nat)) :
    DegreeSolves U F X Y W ↔ W = degreeSelected U F sat := by
  constructor
  · intro ok
    obtain ⟨W₀, ok₀, lift_eq⟩ := recover_degree_solves U F ok
    rw [(solves_iff_selected sat W₀).1 ok₀] at lift_eq
    exact lift_eq
  · rintro rfl
    exact degree_selected_solves U F sat

theorem degree_solutions_count (X Y : Fin v → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((degreeBoard U F).powerset.filter (DegreeSolves U F X Y)).card =
      if Satisfies U F X Y then 1 else 0 := by
  classical
  by_cases sat : Satisfies U F X Y
  · have unique : (degreeBoard U F).powerset.filter (DegreeSolves U F X Y) =
        {degreeSelected U F sat} := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · intro h
        exact (degree_solves_iff_selected U F sat W).1 h.2
      · rintro rfl
        exact ⟨(degree_selected_solves U F sat).1,degree_selected_solves U F sat⟩
    rw [unique, Finset.card_singleton, ite_eq_left sat]
  · have empty : (degreeBoard U F).powerset.filter (DegreeSolves U F X Y) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro W hW
      obtain ⟨W₀,ok₀,_⟩ := recover_degree_solves U F (Finset.mem_filter.mp hW).2
      exact sat (recover_fills ok₀).1
    rw [empty, Finset.card_empty, ite_eq_right sat]

end PEqualNP.SparseDegree

namespace PEqualNP.SparseDegree

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs
open PEqualNP.Outside.L_meta_61142_aux

noncomputable def pick {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T)
    (t : T) : Sig v :=
  fun X => @decide (t ∈ S X) (Classical.propDecidable _)

theorem pick_true {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T)
    (t : T) (X : Fin v → Bool) : pick S t X = true ↔ t ∈ S X :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Membership flags have fixed taps, with repeated taps and the two constant inputs allowed. -/
def FlagCircuit {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T) (g : Nat) : Prop :=
  ∃ C : Circuit, Admissible v g C ∧ ∃ tap : T → Fin (v+2+C.size),
    ∀ X t, (C.wires (input X)).getD (tap t).val false = pick S t X

theorem reuse_taps {v g : Nat} {A B : Type} {S : (Fin v → Bool) → Finset A}
    {T : (Fin v → Bool) → Finset B} (index : B → A)
    (eq : ∀ X b, b ∈ T X ↔ index b ∈ S X) (fit : FlagCircuit S g) : FlagCircuit T g := by
  obtain ⟨C,ok,tap,sound⟩ := fit
  refine ⟨C,ok,tap ∘ index,fun X t => (sound X (index t)).trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [pick_true, pick_true, eq X t]

theorem flags_mono {v g g' : Nat} {T : Type} {S : (Fin v → Bool) → Finset T}
    (le : g ≤ g') (fit : FlagCircuit S g) : FlagCircuit S g' := by
  obtain ⟨C,⟨fan,back,out,size⟩,tap,eval⟩ := fit
  exact ⟨C,⟨fan,back,out,size.trans le⟩,tap,eval⟩

private theorem seed_flags {v g : Nat} {T : Type} {S : (Fin v → Bool) → Finset T}
    {C : Circuit} {tap : T → Fin (v+2+C.size)}
    (ok : Admissible v g C)
    (eval : ∀ X t, (C.wires (input X)).getD (tap t).val false = pick S t X) :
    Scheduled v C.size (Set.range (pick S) ∪ {constSignal false}) := by
  refine ⟨C.gates,rfl,ok.2.1,ok.1,?_⟩
  intro s hs
  rcases hs with ⟨t,rfl⟩ | hfalse
  · exact ⟨(tap t).val,(tap t).isLt,fun X => eval X t⟩
  · obtain rfl := Set.mem_singleton_iff.mp hfalse
    refine ⟨v,by omega,fun X => ?_⟩
    have before : v < (input X).length := by simp [input]
    change (C.wires (input X)).getD v false = false
    rw [wire_prefix _ _ before]
    simp [input]

noncomputable def lifted {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (X : Fin v → Bool) :
    Finset (Fin 3 → Nat) := liftF n m E (S X)

theorem unlift_flags {v n m g : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (fit : FlagCircuit (lifted E S) g) :
    FlagCircuit S g :=
  reuse_taps (extF n m) (fun X r => ((lift_subset_and_ext n m E (S X)).2 r).symm) fit

private noncomputable def hit {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (h : Fin 3) (r : Fin m) : Sig v :=
  suffixSignal (fun s => E s h) (pick S) r

private theorem hit_true {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (h : Fin 3) (r : Fin m) (X : Fin v → Bool) :
    hit E S h r X = true ↔ ∃ s ∈ S X, r ≤ s ∧ E s h = E r h := by
  rw [hit, suffix_true]
  simp only [pick_true]
  constructor
  · rintro ⟨s,hr,eq,mem⟩
    exact ⟨s,mem,hr,eq⟩
  · rintro ⟨s,mem,hr,eq⟩
    exact ⟨s,hr,eq,mem⟩

private theorem ext_pick {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (r : Fin m) :
    pick (lifted E S) (extF n m r) = pick S r := by
  funext X
  exact Bool.eq_iff_iff.mpr ((pick_true _ _ _).trans
    (((lift_subset_and_ext n m E (S X)).2 r).trans (pick_true _ _ _).symm))

private theorem link_pick {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (h : Fin 3) (r : Fin m) (b : Bool) :
    pick (lifted E S) (linkF n m E h r b) = (if b then bnt (hit E S h r) else hit E S h r) := by
  classical
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [pick_true, lifted, mem_lift_link_iff]
  have complement : (decide (¬ ∃ s ∈ S X, r ≤ s ∧ E s h = E r h)) = !(hit E S h r X) := by
    cases value : hit E S h r X
    · have miss : ¬ ∃ s ∈ S X, r ≤ s ∧ E s h = E r h := by
        intro yes
        have impossible := (hit_true E S h r X).mpr yes
        rw [value] at impossible
        cases impossible
      simp [miss]
    · have yes := (hit_true E S h r X).mp value
      simp [yes]
  rw [complement]
  cases b <;> cases value : hit E S h r X <;> simp [value,bnt]

private noncomputable def scheduleStock {v m : Nat} (S : (Fin v → Bool) → Finset (Fin m)) : Set (Sig v) :=
  Set.range (pick S) ∪ {constSignal false}

private noncomputable def both {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (h : Fin 3) : Set (Sig v) :=
  Set.range (hit E S h) ∪ Set.range (fun r => bnt (hit E S h r))

private theorem lift_plan {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) :
    Build (scheduleStock S) (⋃ h, both E S h) (6*m) := by
  have one (h : Fin 3) : Build (scheduleStock S) (both E S h) (2*m) :=
    suffixes_with_negations (fun r => E r h) (pick S)
      (fun r => Or.inl ⟨r,rfl⟩) (Or.inr rfl)
  simpa only [← Nat.mul_assoc] using finSets (both E S) (2*m) one

/-- The degree-three lift needs only two suffix signals per occurrence and bank. -/
theorem lift_flags {v n m g : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (fit : FlagCircuit S g) :
    FlagCircuit (lifted E S) (g+6*m) := by
  classical
  obtain ⟨C,ok,tap,eval⟩ := fit
  obtain ⟨cost,hle,gs,hgs,back,fan,signals⟩ :=
    (lift_plan E S).run (seed_flags ok eval) le_rfl
  let C' : Circuit := ⟨gs,0⟩
  have hsize : C'.size = C.size+cost := hgs
  have admitted : Admissible v (g+6*m) C' := by
    have hg := ok.2.2.2
    refine ⟨fan,back,?_ ,?_⟩
    · change 0 < v+2+C'.size
      omega
    · omega
  have allFlags (t : Fin 3 → Nat) :
      pick (lifted E S) t ∈ scheduleStock S ∪ (⋃ h, both E S h) := by
    by_cases inside : t ∈ BF n m E
    · rcases (mem_BF_iff n m E t).mp inside with ⟨r,rfl⟩ | ⟨h,r,b,rfl⟩
      · rw [ext_pick]
        exact Or.inl (Or.inl ⟨r,rfl⟩)
      · rw [link_pick]
        apply Or.inr
        apply Set.mem_iUnion.mpr
        refine ⟨h,?_⟩
        cases b
        · exact Or.inl ⟨r,rfl⟩
        · exact Or.inr ⟨r,rfl⟩
    · have zero : pick (lifted E S) t = constSignal false := by
        funext X
        cases value : pick (lifted E S) t X
        · rfl
        · exact (inside ((lift_subset_and_ext n m E (S X)).1 ((pick_true _ _ _).mp value))).elim
      exact Or.inl (Or.inr zero)
  choose wire hwire hw using fun t => signals (pick (lifted E S) t) (allFlags t)
  exact ⟨C',admitted,fun t => ⟨wire t,by have := hwire t; omega⟩,fun X t => hw t X⟩

end PEqualNP.SparseDegree

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_meta_61135.Inputs (wire_prefix)
open PEqualNP.Outside.L_meta_61142_aux

variable {v m : Nat} {len : Fin m → Nat}

abbrev DegreeRow (U : Finset (Fin v)) (F : Formula v m len) :=
  {t : Fin 3 → Nat // t ∈ degreeBoard U F}

def DegreeListCircuit (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C : Circuit, Admissible v g C ∧ ∃ tap : DegreeRow U F → Fin (v+2+C.size),
    ∀ X, ∃ W : Finset (Fin 3 → Nat), DegreeSolves U F X (f X) W ∧ ∀ t : DegreeRow U F,
      (C.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

theorem degree_circuit_mono {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g g' : Nat} (le : g ≤ g')
    (fit : DegreeListCircuit U F f g) : DegreeListCircuit U F f g' := by
  obtain ⟨C,⟨fan,back,out,size⟩,tap,eval⟩ := fit
  exact ⟨C,⟨fan,back,out,size.trans le⟩,tap,eval⟩

theorem degree_to_bits {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat} (fit : DegreeListCircuit U F f g) :
    BitCircuit f g := by
  obtain ⟨C,ok,tap,eval⟩ := fit
  refine ⟨C,ok,fun i => tap ⟨readTrip U F i,readTrip_mem U F i⟩,fun X i => ?_⟩
  obtain ⟨W,sol,hw⟩ := eval X
  apply Bool.eq_iff_iff.mpr
  exact (hw ⟨readTrip U F i,readTrip_mem U F i⟩).trans (sol.2.2 i).symm

theorem lists_to_degree {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat} (fit : ListCircuit U F f g) :
    DegreeListCircuit U F f (g + 6*count U F) := by
  classical
  obtain ⟨C,ok,tap,eval⟩ := fit
  let S (X : Fin v → Bool) := toIndex U F (WireList C tap X)
  have fS : FlagCircuit S g := by
    refine ⟨C,ok,fun r => tap (enum U F r).val,fun X r => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [pick_true]
    change _ ↔ r ∈ toIndex U F (WireList C tap X)
    rw [mem_toIndex,mem_wireList]
  obtain ⟨C',ok',tap',eval'⟩ := lift_flags (E U F) S fS
  refine ⟨C',ok',fun t => tap' t.val,fun X => ?_⟩
  refine ⟨lifted (E U F) S X, ?_, fun t => ?_⟩
  · exact lift_solves U F (eval X)
  · rw [eval' X]
    exact pick_true _ _ _

private theorem diagonal_mem {U : Finset (Fin v)} {F : Formula v m len}
    (r : Fin (count U F)) : extF (width v len) (count U F) r ∈ degreeBoard U F :=
  (mem_BF_iff (width v len) (count U F) (E U F) _).mpr (Or.inl ⟨r,rfl⟩)

theorem degree_to_lists {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat} (fit : DegreeListCircuit U F f g) :
    ListCircuit U F f g := by
  classical
  obtain ⟨C,ok,tap,eval⟩ := fit
  let backtap (t : Triple v len) : Fin (v+2+C.size) :=
    if ht : t ∈ Board U F then
      let r := (enum U F).symm ⟨t,ht⟩
      tap ⟨extF (width v len) (count U F) r, diagonal_mem r⟩
    else ⟨v,by omega⟩
  refine ⟨C,ok,backtap,fun X => ?_⟩
  obtain ⟨W,sol,hw⟩ := eval X
  obtain ⟨W',oldSol,eqW⟩ := recover_degree_solves U F sol
  have equal : WireList C backtap X = W' := by
    ext t
    rw [mem_wireList]
    by_cases ht : t ∈ Board U F
    · let r := (enum U F).symm ⟨t,ht⟩
      have read := hw ⟨extF (width v len) (count U F) r,diagonal_mem r⟩
      rw [eqW, (lift_subset_and_ext (width v len) (count U F) (E U F) _).2 r,
        mem_toIndex] at read
      have hr : (enum U F r).val = t := congrArg Subtype.val ((enum U F).apply_symm_apply ⟨t,ht⟩)
      rw [hr] at read
      simpa [backtap, ht, r] using read
    · have no : t ∉ W' := fun mem => ht (oldSol.1 mem)
      have before : v < (input X).length := by simp [input]
      have zero : (C.wires (input X)).getD v false = false := by
        rw [wire_prefix _ _ before]
        simp [input]
      simp only [backtap, dite_eq_right ht, zero, Bool.false_eq_true, no]
  rw [equal]
  exact oldSol

theorem bits_to_degree {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat}
    (total : ∀ X, Satisfies U F X (f X)) (fit : BitCircuit f g) :
    DegreeListCircuit U F f (g + 42*slots v len) := by
  have count_le : count U F ≤ 6 * slots v len := board_card U F
  apply degree_circuit_mono (g := g + 6*slots v len + 6*count U F) (by omega)
  exact lists_to_degree (bits_to_lists total fit)

theorem degree_board_bound (U : Finset (Fin v)) (F : Formula v m len) :
    (degreeBoard U F).card = 7 * count U F ∧
    (degreeBoard U F).card ≤ 42 * slots v len ∧
    (∀ t ∈ degreeBoard U F, ∀ i, t i < 21*v + 20*occurrences len + m) ∧
    ∀ i j, ((degreeBoard U F).filter (fun t => t i = j)).card ≤ (if j < width v len then 1 else 3) := by
  have hsize : (degreeBoard U F).card = 7*count U F := BF_card (width v len) (count U F) (E U F)
  have hcount : count U F ≤ 6 * slots v len := board_card U F
  refine ⟨hsize,by omega,?_,BF_deg (width v len) (count U F) (E U F)⟩
  intro t ht i
  have hl := BF_bound (width v len) (count U F) (E U F) t ht i
  unfold width at hl
  unfold slots at hcount
  omega

end PEqualNP.SparseDegree

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61135 (BitCircuit)
open PEqualNP.Outside.L_meta_61142_aux

variable {v m : Nat} {len : Fin m → Nat}

def DegreeCover (U : Finset (Fin v)) (F : Formula v m len) (X : Fin v → Bool)
    (W : Finset (Fin 3 → Nat)) : Prop :=
  W ⊆ degreeBoard U F ∧ exactOnF (width v len) (count U F) (menu X) W

private noncomputable def decoded (U : Finset (Fin v)) (F : Formula v m len)
    (W : Finset (Fin 3 → Nat)) (i : Fin v) : Bool :=
  @decide (readTrip U F i ∈ W) (Classical.propDecidable _)

private theorem decoded_solves {U : Finset (Fin v)} {F : Formula v m len}
    {X : Fin v → Bool} {W : Finset (Fin 3 → Nat)} (cover : DegreeCover U F X W) :
    DegreeSolves U F X (decoded U F W) W :=
  ⟨cover.1,cover.2,fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩

theorem degree_assignment {U : Finset (Fin v)} {F : Formula v m len}
    {X Y : Fin v → Bool} {W : Finset (Fin 3 → Nat)} (h : DegreeSolves U F X Y W) :
    Satisfies U F X Y := by
  obtain ⟨W₀, old, _⟩ := recover_degree_solves U F h
  exact solves_requires_sat old

theorem unique_degree_cover {U : Finset (Fin v)} {F : Formula v m len}
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y)
    (unique : ∀ Z, Satisfies U F X Z → Z = Y) :
    ∃! W, DegreeCover U F X W := by
  have sol := degree_selected_solves U F sat
  refine ⟨degreeSelected U F sat,⟨sol.1,sol.2.1⟩,fun W good => ?_⟩
  have h := decoded_solves good
  have same := unique (decoded U F W) (degree_assignment h)
  rw [same] at h
  exact (degree_solves_iff_selected U F sat W).mp h

theorem degree_cover_bound {U : Finset (Fin v)} {F : Formula v m len}
    {X : Fin v → Bool} {W : Finset (Fin 3 → Nat)} (h : DegreeCover U F X W) :
    W.card ≤ 20 * slots v len := by
  rw [degree_solves_card U F (decoded_solves h)]
  have count_le : count U F ≤ 6 * slots v len := board_card U F
  unfold budget
  omega

/-- A shared degree-three board retains the exact pinned fibres and both gate-budget transfers. -/
theorem degree_three_reduction (U : Finset (Fin v)) (F : Formula v m len) :
    (degreeBoard U F).card ≤ 42 * slots v len ∧
    (∀ i j, ((degreeBoard U F).filter (fun t => t i = j)).card ≤ 3) ∧
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ X Y, ((degreeBoard U F).powerset.filter (DegreeSolves U F X Y)).card =
      if Satisfies U F X Y then 1 else 0) ∧
    (∀ X W, DegreeCover U F X W → W.card ≤ 20 * slots v len) ∧
    ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, Satisfies U F X (f X)) → ∀ g,
      (DegreeListCircuit U F f g → BitCircuit f g) ∧
      (BitCircuit f g → DegreeListCircuit U F f (g+42*slots v len)) := by
  classical
  refine ⟨(degree_board_bound U F).2.1,?_,degree_solutions_count U F,?_,?_⟩
  · intro i j
    have h := (degree_board_bound U F).2.2.2 i j
    exact h.trans (show (if j < width v len then 1 else 3) ≤ 3 by split <;> decide)
  · intro X W h
    exact degree_cover_bound h
  · intro f total g
    exact ⟨degree_to_bits,bits_to_degree total⟩

end PEqualNP.SparseDegree

namespace PEqualNP.SparseDegree

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

def traceSelector (n : Nat) (C : Circuit) (X : Fin (n+C.size) → Bool) :
    Fin (n+C.size) → Bool :=
  fun j => (C.wires (List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i)))).getD j.val false

private def moveWire (n extra i : Nat) : Nat := if i < n then i else i + extra

private def moveGate (n extra : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (moveWire n extra)⟩

private def moveCircuit (n extra : Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (moveGate n extra), 0⟩

private theorem move_size (n extra : Nat) (C : Circuit) :
    (moveCircuit n extra C).size = C.size := by
  simp [Circuit.size, moveCircuit]

private theorem shifted_getD (xs extra tail : List Bool) (i : Nat) :
    (xs ++ (extra ++ tail)).getD (moveWire xs.length extra.length i) false =
      (xs ++ tail).getD i false := by
  by_cases raw : i < xs.length
  · rw [moveWire, ite_eq_left raw, List.getD_append _ _ _ _ raw, List.getD_append _ _ _ _ raw]
  · rw [moveWire, ite_eq_right raw]
    have h₀ : xs.length ≤ i := by omega
    have h₁ : xs.length ≤ i + extra.length := by omega
    have h₂ : extra.length ≤ i + extra.length - xs.length := by omega
    rw [List.getD_append_right _ _ _ _ h₁, List.getD_append_right _ _ _ _ h₂,
      List.getD_append_right _ _ _ _ h₀]
    congr 1
    omega

private def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem align_folds (gs : List Gate) (xs extra tail : List Bool) :
    ∃ result : List Bool, gs.foldl appendGate (xs ++ tail) = xs ++ result ∧
      (gs.map (moveGate xs.length extra.length)).foldl appendGate (xs ++ (extra ++ tail)) =
        xs ++ (extra ++ result) := by
  induction gs generalizing tail with
  | nil => exact ⟨tail,rfl,rfl⟩
  | cons g gs ih =>
    let val := g.op.eval (g.inputs.map fun i => (xs ++ tail).getD i false)
    have agree : (moveGate xs.length extra.length g).op.eval
        ((moveGate xs.length extra.length g).inputs.map
          fun i => (xs ++ (extra ++ tail)).getD i false) = val := by
      simp only [moveGate, List.map_map, val]
      congr 2
      exact funext (shifted_getD xs extra tail)
    obtain ⟨result, old, moved⟩ := ih (tail ++ [val])
    refine ⟨result, ?_, ?_⟩
    · simpa only [List.foldl_cons, appendGate, List.append_assoc, val] using old
    · simpa only [List.map_cons, List.foldl_cons, appendGate, agree, List.append_assoc] using moved

private theorem moved_wires (C : Circuit) (xs extra : List Bool) (i : Nat) :
    ((moveCircuit xs.length extra.length C).wires (xs ++ extra)).getD
      (moveWire xs.length extra.length i) false = (C.wires xs).getD i false := by
  obtain ⟨result, old, moved⟩ := align_folds C.gates xs extra []
  have old' : C.wires xs = xs ++ result := by
    change C.gates.foldl appendGate xs = _
    simpa only [List.append_nil] using old
  have moved' : (moveCircuit xs.length extra.length C).wires (xs ++ extra) =
      xs ++ (extra ++ result) := by
    change (C.gates.map (moveGate xs.length extra.length)).foldl appendGate (xs ++ extra) = _
    simpa only [List.append_nil] using moved
  rw [old', moved']
  exact shifted_getD xs extra result i

private theorem moved_fan (n extra : Nat) {C : Circuit} (fan : FanInTwo C) :
    FanInTwo (moveCircuit n extra C) := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact ⟨(fan a ha).1, by simpa [moveGate] using (fan a ha).2⟩

private theorem moved_back {n : Nat} (extra : Nat) {C : Circuit} (back : ReadsBack n C) :
    ReadsBack (n+extra) (moveCircuit n extra C) := by
  intro j hj i hi
  have old : j < C.gates.length := by simpa [moveCircuit] using hj
  have gate : gateAt (moveCircuit n extra C) j = moveGate n extra (gateAt C j) := by
    have hnew : j < (C.gates.map (moveGate n extra)).length := by simpa using old
    simp only [gateAt, moveCircuit, List.getD_eq_getElem _ _ hnew,
      List.getD_eq_getElem _ _ old, List.getElem_map]
  rw [gate] at hi
  obtain ⟨other, used, rfl⟩ := List.mem_map.mp hi
  have bound := back j old other used
  unfold moveWire
  split_ifs <;> omega

theorem trace_selector_circuit {n : Nat} {C : Circuit}
    (fan : FanInTwo C) (back : ReadsBack n C) : BitCircuit (traceSelector n C) C.size := by
  let C' := moveCircuit n (C.size+2) C
  have size : C'.size = C.size := move_size _ _ _
  have admissible : Admissible (n+C.size) C.size C' := by
    refine ⟨moved_fan _ _ fan, ?_, ?_, size.le⟩
    · simpa only [Nat.add_assoc] using moved_back (C.size+2) back
    · change 0 < n+C.size+2+C'.size
      omega
  let tap (j : Fin (n+C.size)) : Fin (n+C.size+2+C'.size) :=
    ⟨moveWire n (C.size+2) j.val, by
      have bound := j.isLt
      unfold moveWire
      split_ifs <;> omega⟩
  refine ⟨C',admissible,tap,fun X j => ?_⟩
  let xs := List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i))
  let extra := List.ofFn (fun i : Fin C.size => X (Fin.natAdd n i)) ++ [false,true]
  have hxs : xs.length = n := by simp [xs]
  have hextra : extra.length = C.size+2 := by simp [extra]
  have hinput : input X = xs ++ extra := by
    rw [input, List.ofFn_add, List.append_assoc]
    rfl
  have align := moved_wires C xs extra j.val
  rw [hxs, hextra] at align
  change (C'.wires (input X)).getD (moveWire n (C.size+2) j.val) false =
    (C.wires xs).getD j.val false
  rw [hinput]
  exact align

end PEqualNP.SparseDegree

namespace PEqualNP.SparseDegree.TraceFormula

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.SparseTriples (Formula Satisfies occurrences)

private def constantClauses {α : Type} (out : α) (value : Bool) :
    Fin 3 → List (α × Bool) :=
  fun _ => [(out, value)]

private def unaryClauses {α : Type} (out a : α) (negate : Bool) :
    Fin 3 → List (α × Bool) :=
  ![[(a, false), (out, !negate)], [(a, true), (out, negate)],
    [(a, false), (out, !negate)]]

private def binaryClauses {α : Type} (out a b : α) (isAnd : Bool) :
    Fin 3 → List (α × Bool) :=
  ![[(a, !isAnd), (b, !isAnd), (out, isAnd)],
    [(a, isAnd), (out, !isAnd)], [(b, isAnd), (out, !isAnd)]]

private def gateClauses {α : Type} (out : α) (op : GateOp) (inputs : List α) :
    Fin 3 → List (α × Bool) :=
  match op, inputs with
  | .and, [] => constantClauses out true
  | .and, [a] => unaryClauses out a false
  | .and, a :: b :: _ => binaryClauses out a b true
  | .or, [] => constantClauses out false
  | .or, [a] => unaryClauses out a false
  | .or, a :: b :: _ => binaryClauses out a b false
  | .not, [] => constantClauses out true
  | .not, a :: _ => unaryClauses out a true
  | _, _ => constantClauses out false

private def accepts {α : Type} (Y : α → Bool) (clause : List (α × Bool)) : Prop :=
  clause.any (fun p => Y p.1 == p.2)

private theorem accepts_nil {α : Type} (Y : α → Bool) : ¬ accepts Y [] := by
  simp [accepts]

private theorem accepts_cons {α : Type} (Y : α → Bool) (p : α × Bool)
    (rest : List (α × Bool)) : accepts Y (p :: rest) ↔ Y p.1 = p.2 ∨ accepts Y rest := by
  simp only [accepts, List.any_cons, Bool.or_eq_true, beq_iff_eq]

private theorem constant_correct {α : Type} (Y : α → Bool) (out : α) (value : Bool) :
    (∀ h, accepts Y (constantClauses out value h)) ↔ Y out = value := by
  simp [constantClauses, accepts_cons, accepts_nil]

private theorem unary_correct {α : Type} (Y : α → Bool) (out a : α) (negate : Bool) :
    (∀ h, accepts Y (unaryClauses out a negate h)) ↔
      Y out = (if negate then !Y a else Y a) := by
  cases negate <;> cases ha : Y a <;> cases ho : Y out <;>
    simp [unaryClauses, accepts_cons, accepts_nil, Fin.forall_fin_succ, ha, ho]

private theorem binary_correct {α : Type} (Y : α → Bool) (out a b : α) (isAnd : Bool) :
    (∀ h, accepts Y (binaryClauses out a b isAnd h)) ↔
      Y out = (if isAnd then Y a && Y b else Y a || Y b) := by
  cases isAnd <;> cases ha : Y a <;> cases hb : Y b <;> cases ho : Y out <;>
    simp [binaryClauses, accepts_cons, accepts_nil, Fin.forall_fin_succ, ha, hb, ho]

private theorem gate_correct {α : Type} (Y : α → Bool) (out : α) (op : GateOp)
    (inputs : List α) (hop : op = .and ∨ op = .or ∨ op = .not) (arity : inputs.length ≤ 2) :
    (∀ h, accepts Y (gateClauses out op inputs h)) ↔
      Y out = op.eval (inputs.map Y) := by
  rcases hop with rfl | rfl | rfl
  · cases inputs with
    | nil => simpa [gateClauses, GateOp.eval] using constant_correct Y out true
    | cons a rest =>
      cases rest with
      | nil => simpa [gateClauses, GateOp.eval] using unary_correct Y out a false
      | cons b tail =>
        have empty : tail = [] := by
          cases tail with
          | nil => rfl
          | cons c more => simp at arity
        subst tail
        simpa [gateClauses, GateOp.eval] using binary_correct Y out a b true
  · cases inputs with
    | nil => simpa [gateClauses, GateOp.eval] using constant_correct Y out false
    | cons a rest =>
      cases rest with
      | nil => simpa [gateClauses, GateOp.eval] using unary_correct Y out a false
      | cons b tail =>
        have empty : tail = [] := by
          cases tail with
          | nil => rfl
          | cons c more => simp at arity
        subst tail
        simpa [gateClauses, GateOp.eval] using binary_correct Y out a b false
  · cases inputs with
    | nil => simpa [gateClauses, GateOp.eval] using constant_correct Y out true
    | cons a rest => simpa [gateClauses, GateOp.eval] using unary_correct Y out a true

private theorem gate_occurrences {α : Type} (out : α) (op : GateOp) (inputs : List α) :
    (∑ h : Fin 3, (gateClauses out op inputs h).length) ≤ 7 := by
  cases inputs with
  | nil => cases op <;>
      simp [gateClauses, constantClauses]
  | cons a rest =>
    cases rest with
    | nil => cases op <;>
        simp [gateClauses, constantClauses, unaryClauses, Fin.sum_univ_three]
    | cons b tail => cases op <;>
        simp [gateClauses, constantClauses, unaryClauses, binaryClauses, Fin.sum_univ_three]

private theorem gate_nonempty {α : Type} (out : α) (op : GateOp) (inputs : List α)
    (h : Fin 3) : 0 < (gateClauses out op inputs h).length := by
  cases inputs with
  | nil => cases op <;> simp [gateClauses, constantClauses]
  | cons a rest =>
    cases rest with
    | nil => cases op <;> fin_cases h <;> simp [gateClauses, constantClauses, unaryClauses]
    | cons b tail =>
      cases op <;> fin_cases h <;>
        simp [gateClauses, constantClauses, unaryClauses, binaryClauses]

def clauseCount (C : Circuit) : Nat := C.size * 3

def pins (n : Nat) (C : Circuit) : Finset (Fin (n + C.size)) :=
  Finset.univ.image (Fin.castAdd C.size)

private def readRef (n : Nat) (C : Circuit) (j : Fin C.size) (i : Nat) : Fin (n + C.size) :=
  ⟨i % (n + C.size), Nat.mod_lt _ (by have := j.isLt; omega)⟩

private def gateInputs (n : Nat) (C : Circuit) (j : Fin C.size) : List (Fin (n + C.size)) :=
  (C.gates.get j).inputs.map (readRef n C j)

private def clausesAt (n : Nat) (C : Circuit) (j : Fin C.size) :
    Fin 3 → List (Fin (n + C.size) × Bool) :=
  gateClauses (Fin.natAdd n j) (C.gates.get j).op (gateInputs n C j)

private def clauseIndex (C : Circuit) : Fin C.size × Fin 3 ≃ Fin (clauseCount C) :=
  finProdFinEquiv

private def clauseAt (n : Nat) (C : Circuit) (h : Fin (clauseCount C)) :
    List (Fin (n + C.size) × Bool) :=
  let pair := (clauseIndex C).symm h
  clausesAt n C pair.1 pair.2

def lengths (n : Nat) (C : Circuit) (h : Fin (clauseCount C)) : Nat :=
  (clauseAt n C h).length

def formula (n : Nat) (C : Circuit) : Formula (n + C.size) (clauseCount C) (lengths n C) :=
  fun h j => (clauseAt n C h).get j

theorem lengths_positive (n : Nat) (C : Circuit) (h : Fin (clauseCount C)) :
    0 < lengths n C h :=
  gate_nonempty _ _ _ _

theorem occurrences_le (n : Nat) (C : Circuit) : occurrences (lengths n C) ≤ 7 * C.size := by
  unfold occurrences lengths clauseAt
  calc
    (∑ h : Fin (clauseCount C),
        (clausesAt n C ((clauseIndex C).symm h).1 ((clauseIndex C).symm h).2).length) =
        ∑ p : Fin C.size × Fin 3, (clausesAt n C p.1 p.2).length :=
      (clauseIndex C).symm.sum_comp (fun p => (clausesAt n C p.1 p.2).length)
    _ = ∑ j : Fin C.size, ∑ h : Fin 3, (clausesAt n C j h).length :=
      Fintype.sum_prod_type _
    _ ≤ ∑ _ : Fin C.size, 7 := Finset.sum_le_sum (fun j _ => gate_occurrences _ _ _)
    _ = 7 * C.size := by simp [Nat.mul_comm]

private theorem indexed_clause_iff {α : Type} (Y : α → Bool) (l : List (α × Bool)) :
    (∃ j : Fin l.length, Y (l.get j).1 = (l.get j).2) ↔ accepts Y l := by
  simp only [accepts, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨j, h⟩
    exact ⟨l.get j, List.get_mem l j, h⟩
  · rintro ⟨p, hm, h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j,hj⟩,h⟩

private theorem reads_before {n : Nat} {C : Circuit} (back : ReadsBack n C)
    (j : Fin C.size) (i : Nat) (h : i ∈ (C.gates.get j).inputs) :
    i < n + j.val := by
  have atIndex : gateAt C j.val = C.gates.get j := by
    unfold gateAt
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  apply back j.val j.isLt
  simpa only [atIndex] using h

private theorem gate_operand_value {n : Nat} {C : Circuit} (back : ReadsBack n C)
    (Y : Fin (n + C.size) → Bool) (j : Fin C.size) :
    (gateInputs n C j).map Y =
      (C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false) := by
  simp only [gateInputs, List.map_map]
  apply List.map_congr_left
  intro i hi
  have before := reads_before back j i hi
  have inside : i < n + C.size := by have := j.isLt; omega
  have idRef : readRef n C j i = ⟨i, inside⟩ := Fin.ext (Nat.mod_eq_of_lt inside)
  change Y (readRef n C j i) = _
  rw [idRef, List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_ofFn]

def CorrectTrace (n : Nat) (C : Circuit) (X Y : Fin (n + C.size) → Bool) : Prop :=
  (∀ i : Fin n, Y (Fin.castAdd C.size i) = X (Fin.castAdd C.size i)) ∧
    ∀ j : Fin C.size, Y (Fin.natAdd n j) =
      (C.gates.get j).op.eval ((C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false))

theorem satisfies_iff {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X Y : Fin (n + C.size) → Bool) :
    Satisfies (pins n C) (formula n C) X Y ↔ CorrectTrace n C X Y := by
  have gateCheck (j : Fin C.size) :
      (∀ h, accepts Y (clausesAt n C j h)) ↔
        Y (Fin.natAdd n j) =
          (C.gates.get j).op.eval ((C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false)) := by
    have shape := fan (C.gates.get j) (List.get_mem C.gates j)
    have allowed : (C.gates.get j).op = .and ∨ (C.gates.get j).op = .or ∨
        (C.gates.get j).op = .not := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using shape.1
    have arity : (gateInputs n C j).length ≤ 2 := by simpa [gateInputs] using shape.2
    unfold clausesAt
    rw [gate_correct Y _ _ _ allowed arity, gate_operand_value back Y j]
  constructor
  · intro h
    refine ⟨fun i => h.1 _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), ?_⟩
    intro j
    apply (gateCheck j).mp
    intro k
    let a := clauseIndex C (j,k)
    have row := (indexed_clause_iff Y (clauseAt n C a)).mp (h.2 a)
    simpa [clauseAt, a] using row
  · intro h
    constructor
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact h.1 j
    · intro a
      apply (indexed_clause_iff Y (clauseAt n C a)).mpr
      exact (gateCheck ((clauseIndex C).symm a).1).mpr
        (h.2 ((clauseIndex C).symm a).1) ((clauseIndex C).symm a).2

def computedTrace (n : Nat) (C : Circuit) (X : Fin (n + C.size) → Bool)
    (j : Fin (n + C.size)) : Bool :=
  (C.wires (List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i)))).getD j.val false

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem step_length (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

private theorem keep (gs : List Gate) (w : List Bool) {i : Nat} (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (step w g) (by rw [step_length]; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem fold_gate (gs : List Gate) (w : List Bool) (j : Fin gs.length)
    (before : ∀ i ∈ (gs.get j).inputs, i < w.length + j.val) :
    (gs.foldl step w).getD (w.length + j.val) false =
      (gs.get j).op.eval ((gs.get j).inputs.map fun i => (gs.foldl step w).getD i false) := by
  induction gs generalizing w with
  | nil => exact Fin.elim0 j
  | cons g gs ih =>
    revert before
    refine Fin.cases ?_ (fun k => ?_) j
    · intro before
      change ∀ i ∈ g.inputs, i < _ at before
      simp only [Fin.val_zero, Nat.add_zero] at before
      change (gs.foldl step (step w g)).getD w.length false =
        g.op.eval (g.inputs.map fun i => (gs.foldl step (step w g)).getD i false)
      rw [keep gs (step w g) (by rw [step_length]; omega)]
      have inputs : (g.inputs.map fun i => (gs.foldl step (step w g)).getD i false) =
          g.inputs.map (fun i => w.getD i false) := by
        apply List.map_congr_left
        intro i hi
        have earlier := before i hi
        rw [keep gs (step w g) (by rw [step_length]; omega)]
        exact List.getD_append _ _ _ _ earlier
      rw [inputs]
      simp [step]
    · intro before
      have offset : w.length + k.succ.val = (step w g).length + k.val := by
        simp only [step_length, Fin.val_succ]
        omega
      change ∀ i ∈ (gs.get k).inputs, i < w.length + k.succ.val at before
      change (gs.foldl step (step w g)).getD (w.length + k.succ.val) false =
        (gs.get k).op.eval ((gs.get k).inputs.map fun i =>
          (gs.foldl step (step w g)).getD i false)
      rw [offset] at before ⊢
      exact ih (step w g) k before

theorem computed_correct {n : Nat} {C : Circuit} (back : ReadsBack n C)
    (X : Fin (n + C.size) → Bool) : CorrectTrace n C X (computedTrace n C X) := by
  let w := List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i))
  have len : w.length = n := by simp [w]
  constructor
  · intro i
    change (C.gates.foldl step w).getD i.val false = X (Fin.castAdd C.size i)
    have bound : i.val < w.length := by simpa only [len] using i.isLt
    rw [keep C.gates w bound, List.getD_eq_getElem _ _ bound]
    exact List.getElem_ofFn (i := i.val) _
  · intro j
    have actual := fold_gate C.gates w j (by simpa only [len] using reads_before back j)
    rw [len] at actual
    change (C.gates.foldl step w).getD (n + j.val) false =
      (C.gates.get j).op.eval ((C.gates.get j).inputs.map fun i =>
        (List.ofFn (computedTrace n C X)).getD i false)
    rw [actual]
    congr 1
    apply List.map_congr_left
    intro i hi
    have before := reads_before back j i hi
    have inside : i < n + C.size := by have := j.isLt; omega
    rw [List.getD_eq_getElem (List.ofFn (computedTrace n C X)) _ (by simpa using inside),
      List.getElem_ofFn]
    rfl

theorem correct_unique {n : Nat} {C : Circuit} (back : ReadsBack n C)
    {X Y Z : Fin (n + C.size) → Bool} (hy : CorrectTrace n C X Y)
    (hz : CorrectTrace n C X Z) : Y = Z := by
  have agree (w : Nat) : ∀ hw : w < n + C.size, Y ⟨w, hw⟩ = Z ⟨w, hw⟩ := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases raw : w < n
      · exact (hy.1 ⟨w, raw⟩).trans (hz.1 ⟨w, raw⟩).symm
      · let j : Fin C.size := ⟨w - n, by omega⟩
        have pos : Fin.natAdd n j = (⟨w, hw⟩ : Fin (n + C.size)) := by
          apply Fin.ext
          change n + (w - n) = w
          omega
        have operands : (C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false) =
            (C.gates.get j).inputs.map (fun i => (List.ofFn Z).getD i false) := by
          apply List.map_congr_left
          intro i hi
          have earlier := reads_before back j i hi
          change i < n + (w - n) at earlier
          have lt : i < w := by omega
          have inside := Nat.lt_trans lt hw
          rw [List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_ofFn,
            List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_ofFn]
          exact ih i lt inside
        rw [←pos, hy.2 j, hz.2 j, operands]
  exact funext (fun j => agree j.val j.isLt)

theorem satisfies_trace {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X : Fin (n + C.size) → Bool) : Satisfies (pins n C) (formula n C) X (computedTrace n C X) :=
  (satisfies_iff fan back X _).mpr (computed_correct back X)

theorem satisfying_trace {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X Y : Fin (n + C.size) → Bool) (h : Satisfies (pins n C) (formula n C) X Y) :
    Y = computedTrace n C X :=
  correct_unique back ((satisfies_iff fan back X Y).mp h) (computed_correct back X)

theorem unique_satisfying_trace {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X : Fin (n + C.size) → Bool) : ∃! Y, Satisfies (pins n C) (formula n C) X Y :=
  ⟨computedTrace n C X, satisfies_trace fan back X, fun Y h => satisfying_trace fan back X Y h⟩

end PEqualNP.SparseDegree.TraceFormula

namespace PEqualNP.SparseDegree

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.SparseTriples (Formula)

theorem degree_trace_output {n m g : Nat} {C : Circuit} {len : Fin m → Nat}
    {U : Finset (Fin (n+C.size))} {F : Formula (n+C.size) m len}
    (fit : DegreeListCircuit U F (traceSelector n C) g) (out : C.output < n+C.size) :
    ∃ D : Circuit, Admissible (n+C.size) g D ∧
      ∃ tap : Fin (n+C.size+2+D.size), ∀ X : Fin (n+C.size) → Bool,
        (D.wires (input X)).getD tap.val false =
          C.eval (List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i))) := by
  obtain ⟨D, admissible, taps, evaluates⟩ := degree_to_bits fit
  let j : Fin (n+C.size) := ⟨C.output,out⟩
  exact ⟨D,admissible,taps j,fun X => evaluates X j⟩

end PEqualNP.SparseDegree

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

private theorem trace_slot_bound (n : Nat) (C : Circuit) :
    slots (n+C.size) (TraceFormula.lengths n C) ≤ n+8*C.size := by
  have bound := TraceFormula.occurrences_le n C
  unfold slots
  omega

/-- Earlier-wire circuit traces have unique degree-three matching witnesses under each raw input. -/
theorem trace_degree_three {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C) :
    let U := TraceFormula.pins n C
    let F := TraceFormula.formula n C
    (degreeBoard U F).card ≤ 42*(n+8*C.size) ∧
    (∀ i j, ((degreeBoard U F).filter (fun t => t i = j)).card ≤ 3) ∧
    (∀ X, ∃! W, DegreeCover U F X W) ∧
    (∀ X W, DegreeCover U F X W → W.card ≤ 20 * (n+8*C.size)) ∧
    DegreeListCircuit U F (traceSelector n C) (42*n+337*C.size) := by
  let U := TraceFormula.pins n C
  let F := TraceFormula.formula n C
  have size := trace_slot_bound n C
  have sel (X : Fin (n+C.size) → Bool) : Satisfies U F X (traceSelector n C X) :=
    TraceFormula.satisfies_trace fan back X
  refine ⟨(degree_board_bound U F).2.1.trans (Nat.mul_le_mul_left 42 size),?_,?_,?_,?_⟩
  · intro i j
    apply ((degree_board_bound U F).2.2.2 i j).trans
    show (if j < width (n+C.size) (TraceFormula.lengths n C) then 1 else 3) ≤ 3
    split <;> decide
  · intro X
    apply unique_degree_cover (sel X)
    intro Y sat
    exact TraceFormula.satisfying_trace fan back X Y sat
  · intro X W h
    exact (degree_cover_bound h).trans (Nat.mul_le_mul_left 20 size)
  · have enough : C.size+42*slots (n+C.size) (TraceFormula.lengths n C) ≤ 42*n+337*C.size := by
      omega
    exact degree_circuit_mono enough (bits_to_degree sel (trace_selector_circuit fan back))

theorem trace_degree_output {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (out : C.output < n+C.size) :
    ∃ D : Circuit, Admissible (n+C.size) (42*n+337*C.size) D ∧
      ∃ tap : Fin (n+C.size+2+D.size), ∀ X : Fin (n+C.size) → Bool,
        (D.wires (input X)).getD tap.val false =
          C.eval (List.ofFn fun i : Fin n => X (Fin.castAdd C.size i)) :=
  degree_trace_output (trace_degree_three fan back).2.2.2.2 out

end PEqualNP.SparseDegree

#print axioms PEqualNP.SparseDegree.lift_flags
#print axioms PEqualNP.SparseDegree.unlift_flags
#print axioms PEqualNP.SparseDegree.degree_to_lists
#print axioms PEqualNP.SparseDegree.degree_three_reduction
#print axioms PEqualNP.SparseDegree.TraceFormula.occurrences_le
#print axioms PEqualNP.SparseDegree.TraceFormula.unique_satisfying_trace
#print axioms PEqualNP.SparseDegree.trace_degree_three
#print axioms PEqualNP.SparseDegree.trace_degree_output
