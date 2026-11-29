import Mathlib
import PEqualNP.Defs

/-!
Resolution width for the CNF of degree-three triple exact cover.

The occurrence-sized matching model uses L-meta-61134 and L-meta-61135.
The degree reduction uses the accepted L-meta-61142. The Tseitin and
Duplicator helpers come from the project's L-alg-002 refutation. These
adaptations retain the project Apache-2.0 license.

The extension evaluates every row flag on arbitrary source assignments.
Each row depends on at most three source variables. An individual cover
axiom follows from the corresponding source clause or from a tautology.
The last theorem applies this substitution to split-grid Tseitin formulas.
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

lemma prev_eq_lt_n_iff (h : Fin 3) (r : Fin m) {j : Nat} (hj : j < n) :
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

lemma prev_eq_n_plus_iff (h : Fin 3) (r s : Fin m) :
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

lemma prev_unique_succ (h : Fin 3) {r1 r2 s : Fin m}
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

lemma BF_filter_lt_n {i : Fin 3} {j : Nat} (hj : j < n) (t : Fin 3 → Nat) :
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

lemma BF_filter_mid {i : Fin 3} (r : Fin m) (t : Fin 3 → Nat) :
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

lemma BF_filter_high {i : Fin 3} {j : Nat} (hj1 : n + m ≤ j) (hj2 : j < n + 3 * m) :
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

lemma exists_min_index (h : Fin 3) (a : Fin n) (hex : ∃ s : Fin m, E s h = a) :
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

lemma exists_succ_index (h : Fin 3) (r : Fin m)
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

theorem main :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n m : Nat) (E : Fin m → Fin 3 → Fin n), Function.Injective E →
      let M := Fin 3 → Finset (Fin n)
      let T := Fin 3 → Nat
      let ext := fun (r : Fin m) (_ : Fin 3) => n+r.val
      let prev := fun (h : Fin 3) (r : Fin m) =>
        let J := Finset.univ.filter (fun s : Fin m => s < r ∧ E s h = E r h)
        if hp : J.Nonempty then n+(J.max' hp).val else (E r h).val
      let link := fun (h : Fin 3) (r : Fin m) (right : Bool) (i : Fin 3) =>
        if i = h then (if right then n+r.val else prev h r)
        else n+((h.val+3-i.val)%3)*m+r.val
      let B : Finset T := Finset.univ.image ext ∪ Finset.univ.biUnion
        (fun h => Finset.univ.biUnion (fun r => {link h r false, link h r true}))
      let old := fun (x : M) (S : Finset (Fin m)) => ∀ i j,
        (S.filter (fun s => E s i = j)).card = if j ∈ x i then 1 else 0
      let active := fun (x : M) (i : Fin 3) (j : Nat) =>
        (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n+3*m)
      let exactOn := fun (x : M) (W : Finset T) => ∀ i j,
        (W.filter (fun t => t i = j)).card = if active x i j then 1 else 0
      let lift := fun (S : Finset (Fin m)) => S.image ext ∪ Finset.univ.biUnion
        (fun h => Finset.univ.image (fun r => link h r
          (decide (¬∃ s ∈ S, r ≤ s ∧ E s h = E r h))))
      B.card = 7*m ∧ (∀ t ∈ B, ∀ i, t i < n+3*m) ∧
        (∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 3) ∧
        (∀ S, lift S ⊆ B ∧ ∀ r, ext r ∈ lift S ↔ r ∈ S) ∧
        ∀ x, (∀ S, old x S → exactOn x (lift S) ∧ (lift S).card = 3*m+S.card) ∧
          ∀ W, W ⊆ B → exactOn x W → ∃! S, old x S ∧ lift S = W := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n m E _
  intro M T ext prev link B old active exactOn lift
  have hprev : prev = prevF n m E := by
    funext h r; dsimp only [prev]; unfold prevF; dsimp only; congr!
  have hlink : link = linkF n m E := by
    funext h r b i; dsimp only [link]; rw [hprev]; unfold linkF; congr!
  have hB : B = BF n m E := by
    dsimp only [B]; unfold BF; rw [hlink]; congr!
  have hlift : ∀ S : Finset (Fin m), lift S = liftF n m E S := by
    intro S; dsimp only [lift]; unfold liftF; rw [hlink]; congr!
  have hold_iff : ∀ (x : M) (S : Finset (Fin m)), old x S ↔ oldF n m E x S := by
    intro x S; dsimp only [old]; unfold oldF; constructor <;> intro h i j <;> convert h i j
  have hexact_iff : ∀ (x : M) (W : Finset T), exactOn x W ↔ exactOnF n m x W := by
    intro x W; dsimp only [exactOn, active]; unfold exactOnF activeF; constructor <;> intro h i j <;> convert h i j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hB]; exact BF_card n m E
  · rw [hB]; exact BF_bound n m E
  · rw [hB]; intro i j; convert BF_deg n m E i j
  · intro S; rw [hB, hlift S]; exact lift_subset_and_ext n m E S
  · intro x
    refine ⟨?_, ?_⟩
    · intro S hold
      rw [hlift S]
      exact ⟨(hexact_iff x (liftF n m E S)).mpr (old_implies_exactOn n m E x S ((hold_iff x S).mp hold)),
        lift_card n m E S⟩
    · intro W hW hex
      rw [hB] at hW
      obtain ⟨S, ⟨hS1, hS2⟩, huniq⟩ := exactOn_exists_unique n m E x W hW ((hexact_iff x W).mp hex)
      refine ⟨S, ⟨(hold_iff x S).mpr hS1, by rw [hlift S]; exact hS2⟩, ?_⟩
      rintro S' ⟨h1, h2⟩
      rw [hlift S'] at h2
      exact huniq S' ⟨(hold_iff x S').mp h1, h2⟩

end PEqualNP.Outside.L_meta_61142_aux

theorem PEqualNP.Outside.L_meta_61142 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat) (E : Fin m → Fin 3 → Fin n), Function.Injective E →
  let M := Fin 3 → Finset (Fin n)
  let T := Fin 3 → Nat
  let ext := fun (r : Fin m) (_ : Fin 3) => n+r.val
  let prev := fun (h : Fin 3) (r : Fin m) =>
    let J := Finset.univ.filter (fun s : Fin m => s < r ∧ E s h = E r h)
    if hp : J.Nonempty then n+(J.max' hp).val else (E r h).val
  let link := fun (h : Fin 3) (r : Fin m) (right : Bool) (i : Fin 3) =>
    if i = h then (if right then n+r.val else prev h r)
    else n+((h.val+3-i.val)%3)*m+r.val
  let B : Finset T := Finset.univ.image ext ∪ Finset.univ.biUnion
    (fun h => Finset.univ.biUnion (fun r => {link h r false, link h r true}))
  let old := fun (x : M) (S : Finset (Fin m)) => ∀ i j,
    (S.filter (fun s => E s i = j)).card = if j ∈ x i then 1 else 0
  let active := fun (x : M) (i : Fin 3) (j : Nat) =>
    (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n+3*m)
  let exactOn := fun (x : M) (W : Finset T) => ∀ i j,
    (W.filter (fun t => t i = j)).card = if active x i j then 1 else 0
  let lift := fun (S : Finset (Fin m)) => S.image ext ∪ Finset.univ.biUnion
    (fun h => Finset.univ.image (fun r => link h r
      (decide (¬∃ s ∈ S, r ≤ s ∧ E s h = E r h))))
  B.card = 7*m ∧ (∀ t ∈ B, ∀ i, t i < n+3*m) ∧
    (∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 3) ∧
    (∀ S, lift S ⊆ B ∧ ∀ r, ext r ∈ lift S ↔ r ∈ S) ∧
    ∀ x, (∀ S, old x S → exactOn x (lift S) ∧ (lift S).card = 3*m+S.card) ∧
      ∀ W, W ⊆ B → exactOn x W → ∃! S, old x S ∧ lift S = W := PEqualNP.Outside.L_meta_61142_aux.main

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

/-!
# Helpers: a Duplicator strategy rules out narrow resolution refutations

Used by the refutation of `L-alg-002`. This is the easy direction of Atserias and Dalmau
(J. Comput. System Sci. 74(3), 2008): if Duplicator has a strategy in the existential
(k+1)-pebble game on a formula, the formula has no resolution refutation of width at most k.

A partial assignment is a consistent finite set of literals: `(v, b) ∈ ρ` means `ρ` sets `v`
to `b`. It falsifies a clause `C` when it sets every literal of `C` false.
-/

namespace PEqualNP.Search.Helpers


/-- The partial assignment `ρ` falsifies the clause `C`. -/
def Falsifies {V : Type} (ρ : Finset (PEqualNP.ProofComplexity.Literal V)) (C : PEqualNP.ProofComplexity.Clause V) : Prop :=
  ∀ l ∈ C, (l.1, !l.2) ∈ ρ

/-- A Duplicator strategy for width `k` on the clauses `F`: a family of consistent partial
assignments containing the empty one, closed under subsets, extendable by any one variable
while it has at most `k` literals, and never falsifying a clause of `F`. -/
structure DuplicatorStrategy {V : Type} [DecidableEq V] (F : Set (PEqualNP.ProofComplexity.Clause V)) (k : ℕ) where
  H : Set (Finset (PEqualNP.ProofComplexity.Literal V))
  consistent : ∀ ρ ∈ H, ∀ (v : V) (b : Bool), (v, b) ∈ ρ → (v, !b) ∉ ρ
  empty_mem : ∅ ∈ H
  restrict : ∀ ρ ∈ H, ∀ σ, σ ⊆ ρ → σ ∈ H
  extend : ∀ ρ ∈ H, ρ.card ≤ k → ∀ v : V, ∃ b : Bool, insert (v, b) ρ ∈ H
  no_falsify : ∀ ρ ∈ H, ∀ C ∈ F, ¬ Falsifies ρ C

end PEqualNP.Search.Helpers

namespace PEqualNP.Search.Helpers

/-- Every clause of a width-`k` derivation escapes every partial assignment of a Duplicator
strategy for width `k`. -/
theorem duplicator_not_falsified {V : Type} [DecidableEq V]
    {F : Set (PEqualNP.ProofComplexity.Clause V)} {k : ℕ} (D : DuplicatorStrategy F k) :
    ∀ π : List (PEqualNP.ProofComplexity.Clause V), PEqualNP.ProofComplexity.IsDerivation F π →
    (∀ C ∈ π, C.card ≤ k) → ∀ C ∈ π, ∀ ρ ∈ D.H, ¬ Falsifies ρ C := by
  intro π h
  induction h with
  | nil => intro _ C hC; simp at hC
  | @ax π C _ hCF ih =>
    intro hw C' hC' ρ hρ
    rcases List.mem_cons.mp hC' with rfl | hC'
    · exact D.no_falsify ρ hρ C' hCF
    · exact ih (fun E hE => hw E (List.mem_cons_of_mem _ hE)) C' hC' ρ hρ
  | @res π C E R _ hC hE hR ih =>
    intro hw C' hC' ρ hρ hfal
    have ih' := ih (fun X hX => hw X (List.mem_cons_of_mem _ hX))
    rcases List.mem_cons.mp hC' with rfl | hC'
    · obtain ⟨v, hv1, hv2, rfl⟩ := hR
      set R := C.erase (v, true) ∪ E.erase (v, false)
      -- the part of ρ that falsifies R
      set σ := ρ.filter fun l => (l.1, !l.2) ∈ R
      have hσH : σ ∈ D.H := D.restrict ρ hρ σ (Finset.filter_subset _ _)
      have hσcard : σ.card ≤ k := by
        have hinj : Set.InjOn (fun l : PEqualNP.ProofComplexity.Literal V => (l.1, !l.2)) σ := by
          intro x _ y _ hxy
          simp only [Prod.mk.injEq] at hxy
          exact Prod.ext hxy.1 (by simpa using hxy.2)
        have hmaps : ∀ l ∈ σ, (l.1, !l.2) ∈ R := fun l hl => (Finset.mem_filter.mp hl).2
        calc σ.card ≤ R.card := Finset.card_le_card_of_injOn _ hmaps hinj
          _ ≤ k := hw _ List.mem_cons_self
      have hσfal : Falsifies σ R := by
        intro l hl
        have := hfal l hl
        refine Finset.mem_filter.mpr ⟨this, ?_⟩
        simpa using hl
      obtain ⟨b, hb⟩ := D.extend σ hσH hσcard v
      cases b with
      | false =>
        apply ih' C hC _ hb
        intro l hl
        by_cases hlv : l = (v, true)
        · subst hlv; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (hσfal l (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlv, hl⟩)))
      | true =>
        apply ih' E hE _ hb
        intro l hl
        by_cases hlv : l = (v, false)
        · subst hlv; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (hσfal l (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hlv, hl⟩)))
    · exact ih' C' hC' ρ hρ hfal

/-- A Duplicator strategy for width `k` rules out every refutation of width at most `k`. -/
theorem duplicator_no_narrow_refutation {V : Type} [DecidableEq V]
    {F : Set (PEqualNP.ProofComplexity.Clause V)} {k : ℕ} (D : DuplicatorStrategy F k)
    (π : List (PEqualNP.ProofComplexity.Clause V)) (hπ : PEqualNP.ProofComplexity.IsRefutation F π)
    (hw : ∀ C ∈ π, C.card ≤ k) : False :=
  duplicator_not_falsified D π hπ.1 hw ∅ hπ.2 ∅ D.empty_mem (by simp [Falsifies])

end PEqualNP.Search.Helpers

/-!
# Helpers: graphs with numbered edges, for Tseitin formulas

Used by the refutation of `L-alg-002`. Vertices are `Fin m`, edges are `Fin n` (the edges are
the variables of the Tseitin formula), and each edge has two different ends.
-/

namespace PEqualNP.Search.Helpers

/-- A loopless multigraph with vertices `Fin m` and numbered edges `Fin n`. -/
structure EdgeGraph (m n : ℕ) where
  ends : Fin n → Fin m × Fin m
  loopless : ∀ e, (ends e).1 ≠ (ends e).2

variable {m n : ℕ}

/-- The edges at vertex `v`. -/
def EdgeGraph.incident (G : EdgeGraph m n) (v : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun e => (G.ends e).1 = v ∨ (G.ends e).2 = v

/-- `u` and `w` are joined by an edge outside `S`. -/
def EdgeGraph.Adj (G : EdgeGraph m n) (S : Finset (Fin n)) (u w : Fin m) : Prop :=
  ∃ e, e ∉ S ∧ (G.ends e = (u, w) ∨ G.ends e = (w, u))

/-- `w` is reachable from `u` in the graph with the edges of `S` deleted. -/
def EdgeGraph.Reach (G : EdgeGraph m n) (S : Finset (Fin n)) : Fin m → Fin m → Prop :=
  Relation.ReflTransGen (G.Adj S)

open Classical in
/-- The component of `v`, after deleting the edges of `S`, has more than half the vertices. -/
def EdgeGraph.BigComp (G : EdgeGraph m n) (S : Finset (Fin n)) (v : Fin m) : Prop :=
  m < 2 * (Finset.univ.filter fun u => G.Reach S v u).card

end PEqualNP.Search.Helpers

/-!
# Helpers: the split grid, a graph of degree at most 3 that keeps a big component

For every `s` there is a graph with all degrees at most 3 such that deleting any `s` edges
leaves a component with more than half of the vertices. The graph is the split grid: vertices
`a(i,j)` and `b(i,j)` for `i, j < M`, row edges `a(i,j) - a(i,j+1)` (cyclic in `j`), column edges
`b(i,j) - b(i+1,j)` (cyclic in `i`), and link edges `a(i,j) - b(i,j)`. We take `M = 3 s + 2`.
-/

namespace PEqualNP.Search.Helpers

variable {m n : ℕ}

theorem EdgeGraph.reach_symm (G : EdgeGraph m n) (S : Finset (Fin n)) {u w : Fin m}
    (h : G.Reach S u w) : G.Reach S w u := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨e, he, h'⟩ := hab
    exact .head ⟨e, he, h'.symm⟩ ih

/-- An edge graph built from structured vertex and edge types, relabelled by equivalences. -/
def EdgeGraph.ofEquiv {V E : Type*} (eV : V ≃ Fin m) (eE : E ≃ Fin n) (f : E → V × V)
    (hf : ∀ e, (f e).1 ≠ (f e).2) : EdgeGraph m n where
  ends e := (eV (f (eE.symm e)).1, eV (f (eE.symm e)).2)
  loopless _ h := hf _ (eV.injective h)

theorem EdgeGraph.ofEquiv_reach_of_edge {V E : Type*} (eV : V ≃ Fin m) (eE : E ≃ Fin n)
    (f : E → V × V) (hf : ∀ e, (f e).1 ≠ (f e).2) {S : Finset (Fin n)} {e : E}
    (he : eE e ∉ S) {x y : V} (hxy : f e = (x, y)) :
    (EdgeGraph.ofEquiv eV eE f hf).Reach S (eV x) (eV y) :=
  Relation.ReflTransGen.single ⟨eE e, he, Or.inl (by simp [EdgeGraph.ofEquiv, hxy])⟩

theorem EdgeGraph.ofEquiv_incident_card {V E : Type*} [Fintype E] [DecidableEq V]
    (eV : V ≃ Fin m) (eE : E ≃ Fin n) (f : E → V × V) (hf : ∀ e, (f e).1 ≠ (f e).2)
    (v : Fin m) :
    ((EdgeGraph.ofEquiv eV eE f hf).incident v).card ≤
      (Finset.univ.filter fun e => (f e).1 = eV.symm v ∨ (f e).2 = eV.symm v).card := by
  rw [← Finset.card_map eE.toEmbedding]
  apply Finset.card_le_card
  intro e he
  rw [EdgeGraph.incident, Finset.mem_filter] at he
  rw [Finset.mem_map_equiv]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases he.2 with h | h
  · left; rw [← h]; simp [EdgeGraph.ofEquiv]
  · right; rw [← h]; simp [EdgeGraph.ofEquiv]

namespace SplitGrid

variable (N : ℕ)

/-- Vertices: `inl (i,j)` is `a(i,j)`, `inr (i,j)` is `b(i,j)`. -/
abbrev V := (Fin (N + 2) × Fin (N + 2)) ⊕ (Fin (N + 2) × Fin (N + 2))

/-- Edges: row edges, column edges, link edges. -/
abbrev E := (Fin (N + 2) × Fin (N + 2)) ⊕ (Fin (N + 2) × Fin (N + 2)) ⊕
  (Fin (N + 2) × Fin (N + 2))

/-- The two ends of each edge. -/
def ends : E N → V N × V N
  | .inl (i, j) => (.inl (i, j), .inl (i, j + 1))
  | .inr (.inl (i, j)) => (.inr (i, j), .inr (i + 1, j))
  | .inr (.inr (i, j)) => (.inl (i, j), .inr (i, j))

/-- The row index of an edge. -/
def row : E N → Fin (N + 2)
  | .inl p => p.1
  | .inr (.inl p) => p.1
  | .inr (.inr p) => p.1

/-- The column index of an edge. -/
def col : E N → Fin (N + 2)
  | .inl p => p.2
  | .inr (.inl p) => p.2
  | .inr (.inr p) => p.2

theorem loopless (e : E N) : (ends N e).1 ≠ (ends N e).2 := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;> simp [ends]

/-- The split grid as an edge graph. -/
noncomputable def G : EdgeGraph (Fintype.card (V N)) (Fintype.card (E N)) :=
  EdgeGraph.ofEquiv (Fintype.equivFin _) (Fintype.equivFin _) (ends N) (loopless N)

/-- Every vertex of the split grid meets at most 3 edges. -/
theorem deg_le (x : V N) :
    (Finset.univ.filter fun e => (ends N e).1 = x ∨ (ends N e).2 = x).card ≤ 3 := by
  rcases x with ⟨i, j⟩ | ⟨i, j⟩
  · refine (Finset.card_le_card (t := {.inl (i, j), .inl (i, j - 1), .inr (.inr (i, j))})
      ?_).trans Finset.card_le_three
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases e with ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ <;> simp [ends] at he ⊢
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
    · exact he
  · refine (Finset.card_le_card (t := {.inr (.inl (i, j)), .inr (.inl (i - 1, j)),
      .inr (.inr (i, j))}) ?_).trans Finset.card_le_three
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases e with ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ <;> simp [ends] at he ⊢
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
    · exact he

theorem line {R : V N → V N → Prop} (hR : ∀ {x y z}, R x y → R y z → R x z) (hrefl : ∀ x, R x x)
    (P : Fin (N + 2) → V N) (h : ∀ j, R (P j) (P (j + 1))) (j : Fin (N + 2)) :
    R (P 0) (P j) := by
  induction j using Fin.induction with
  | zero => exact hrefl _
  | succ j ih =>
    rw [← Fin.coeSucc_eq_succ]
    exact hR ih (h _)

theorem bigComp (s : ℕ) (hN : 3 * s ≤ N) (S : Finset (Fin (Fintype.card (E N))))
    (hS : S.card ≤ s) : ∃ v, (G N).BigComp S v := by
  classical
  set eV := Fintype.equivFin (V N)
  set eE := Fintype.equivFin (E N)
  set S' : Finset (E N) := S.map eE.symm.toEmbedding with hS'
  have hS'card : S'.card ≤ s := by rw [hS', Finset.card_map]; exact hS
  set Br := S'.image (row N)
  set Bc := S'.image (col N)
  have hBr : Br.card ≤ s := Finset.card_image_le.trans hS'card
  have hBc : Bc.card ≤ s := Finset.card_image_le.trans hS'card
  have hrow : ∀ e, row N e ∉ Br → eE e ∉ S := by
    intro e h hS
    apply h
    exact Finset.mem_image_of_mem _ (Finset.mem_map_equiv.2 (by simpa using hS))
  have hcol : ∀ e, col N e ∉ Bc → eE e ∉ S := by
    intro e h hS
    apply h
    exact Finset.mem_image_of_mem _ (Finset.mem_map_equiv.2 (by simpa using hS))
  have hex : ∀ B : Finset (Fin (N + 2)), B.card ≤ s → ∃ i, i ∉ B := by
    intro B hB
    by_contra h
    push Not at h
    have : B = Finset.univ := Finset.eq_univ_iff_forall.2 h
    rw [this, Finset.card_univ, Fintype.card_fin] at hB
    omega
  obtain ⟨i0, hi0⟩ := hex Br hBr
  obtain ⟨j0, hj0⟩ := hex Bc hBc
  -- reachability between structured vertices
  let R : V N → V N → Prop := fun x y => (G N).Reach S (eV x) (eV y)
  have hT : ∀ {x y z}, R x y → R y z → R x z := fun h1 h2 => Relation.ReflTransGen.trans h1 h2
  have hrefl : ∀ x, R x x := fun _ => Relation.ReflTransGen.refl
  have hsymm : ∀ x y, R x y → R y x := fun _ _ h => (G N).reach_symm S h
  have hedge : ∀ e x y, eE e ∉ S → ends N e = (x, y) → R x y := fun e x y he hxy =>
    EdgeGraph.ofEquiv_reach_of_edge eV eE (ends N) (loopless N) he hxy
  -- intact rows and columns
  have hrowline : ∀ i, i ∉ Br → ∀ j, R (.inl (i, 0)) (.inl (i, j)) := fun i hi =>
    line N (R := R) hT hrefl (fun j => .inl (i, j)) (fun j => hedge (.inl (i, j)) (.inl (i, j)) (.inl (i, j + 1)) (hrow _ hi) rfl)
  have hcolline : ∀ j, j ∉ Bc → ∀ i, R (.inr (0, j)) (.inr (i, j)) := fun j hj =>
    line N (R := R) hT hrefl (fun i => .inr (i, j))
      (fun i => hedge (.inr (.inl (i, j))) (.inr (i, j)) (.inr (i + 1, j)) (hcol _ hj) rfl)
  have hlink : ∀ i j, i ∉ Br → R (.inl (i, j)) (.inr (i, j)) := fun i j hi =>
    hedge (.inr (.inr (i, j))) (.inl (i, j)) (.inr (i, j)) (hrow _ hi) rfl
  -- every vertex of an intact row or column is reachable from `a(i0, 0)`
  have hreachA : ∀ i j, i ∉ Br → R (.inl (i0, 0)) (.inl (i, j)) := by
    intro i j hi
    have h1 := hrowline i0 hi0 j0
    have h2 := hlink i0 j0 hi0
    have h3 := hsymm _ _ (hcolline j0 hj0 i0)
    have h4 := hcolline j0 hj0 i
    have h5 := hsymm _ _ (hlink i j0 hi)
    have h6 := hsymm _ _ (hrowline i hi j0)
    have h7 := hrowline i hi j
    exact hT h1 (hT h2 (hT h3 (hT h4 (hT h5 (hT h6 h7)))))
  have hreachB : ∀ i j, j ∉ Bc → R (.inl (i0, 0)) (.inr (i, j)) := by
    intro i j hj
    have h1 := hrowline i0 hi0 j
    have h2 := hlink i0 j hi0
    have h3 := hsymm _ _ (hcolline j hj i0)
    have h4 := hcolline j hj i
    exact hT h1 (hT h2 (hT h3 h4))
  refine ⟨eV (.inl (i0, 0)), ?_⟩
  unfold EdgeGraph.BigComp
  set Q : Finset (V N) := (Brᶜ ×ˢ Finset.univ).disjSum (Finset.univ ×ˢ Bcᶜ)
  have hsub : Q.map eV.toEmbedding ⊆
      Finset.univ.filter fun u => (G N).Reach S (eV (.inl (i0, 0))) u := by
    intro u hu
    rw [Finset.mem_map_equiv] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have key : R (.inl (i0, 0)) (eV.symm u) := by
      rcases hx : eV.symm u with ⟨i, j⟩ | ⟨i, j⟩ <;> rw [hx] at hu <;>
        simp [Q, Finset.mem_disjSum] at hu
      · exact hreachA i j hu
      · exact hreachB i j hu
    simpa [R] using key
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_disjSum, Finset.card_product, Finset.card_product,
    Finset.card_compl, Finset.card_compl, Finset.card_univ, Fintype.card_fin] at hcard
  have hm : Fintype.card (V N) = (N + 2) * (N + 2) + (N + 2) * (N + 2) := by simp
  have ha : N + 2 - s ≤ N + 2 - Br.card := by omega
  have hb : N + 2 - s ≤ N + 2 - Bc.card := by omega
  have hc1 := Nat.mul_le_mul_right (N + 2) ha
  have hc2 := Nat.mul_le_mul_left (N + 2) hb
  have hlt : (N + 2) * (N + 2) < 2 * (N + 2 - s) * (N + 2) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  nlinarith

end SplitGrid

/-- For every `s` there is a graph with all degrees at most 3 in which deleting any `s` edges
leaves a component with more than half of the vertices. -/
theorem splitGrid_exists (s : ℕ) : ∃ (m n : ℕ) (G : EdgeGraph m n), 2 ≤ m ∧
    (∀ v, (G.incident v).card ≤ 3) ∧
    ∀ S : Finset (Fin n), S.card ≤ s → ∃ v, G.BigComp S v := by
  classical
  refine ⟨_, _, SplitGrid.G (3 * s), ?_, ?_, fun S hS => SplitGrid.bigComp (3 * s) s le_rfl S hS⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · intro v
    exact (EdgeGraph.ofEquiv_incident_card _ _ _ _ v).trans (SplitGrid.deg_le _ _)

end PEqualNP.Search.Helpers

/-!
# Helpers: Tseitin formulas on graphs with numbered edges

Used by the refutation of `L-alg-002`. The Tseitin formula of a graph with charge 1 at one
vertex `v0` and 0 elsewhere says that at each vertex the number of true edges is odd exactly at
`v0`. It is unsatisfiable (each true edge is counted at both of its ends), its clauses have at
most 3 literals when every vertex has degree at most 3, and Duplicator has a strategy in the
pebble game on it whenever deleting few edges always leaves a component with more than half of
the vertices.
-/

namespace PEqualNP.Search.Helpers



variable {m n : ℕ}

/-- The clause of vertex `v` forbidding exactly the assignment that sets the edges of `T` true
and the other edges at `v` false. -/
def tseitinClause (G : EdgeGraph m n) (v : Fin m) (T : Finset (Fin n)) :
    PEqualNP.ProofComplexity.Clause (Fin n) :=
  (G.incident v).image fun e => (e, decide (e ∉ T))

open Classical in
/-- The Tseitin formula of `G` with charge 1 at `v0` and 0 elsewhere: at each vertex `v`, the
number of true edges at `v` is odd exactly when `v = v0`. -/
def tseitin (G : EdgeGraph m n) (v0 : Fin m) : Finset (PEqualNP.ProofComplexity.Clause (Fin n)) :=
  Finset.univ.biUnion fun v =>
    ((G.incident v).powerset.filter fun T => (T.card % 2 = 1) ≠ (v = v0)).image (tseitinClause G v)

theorem mem_tseitin {G : EdgeGraph m n} {v0 : Fin m} {C : PEqualNP.ProofComplexity.Clause (Fin n)} :
    C ∈ tseitin G v0 ↔
      ∃ v T, T ⊆ G.incident v ∧ ((T.card % 2 = 1) ≠ (v = v0)) ∧ tseitinClause G v T = C := by
  simp [tseitin, and_assoc]

theorem tseitin_width (G : EdgeGraph m n) (v0 : Fin m) (h : ∀ v, (G.incident v).card ≤ 3) :
    ∀ C ∈ tseitin G v0, C.card ≤ 3 := by
  intro C hC
  obtain ⟨v, T, -, -, rfl⟩ := mem_tseitin.1 hC
  exact Finset.card_image_le.trans (h v)

/-- The number of edges at `v` set true by `a`. -/
def tcount (G : EdgeGraph m n) (a : Fin n → Bool) (v : Fin m) : ℕ :=
  ((G.incident v).filter fun e => a e = true).card

/-- An assignment satisfies the clause of `v` and `T` unless its true edges at `v` are exactly
`T`. -/
theorem clauseSat_tseitinClause {G : EdgeGraph m n} {v : Fin m} {T : Finset (Fin n)}
    (hT : T ⊆ G.incident v) (a : Fin n → Bool) :
    PEqualNP.ProofComplexity.ClauseSat a (tseitinClause G v T) ↔ (G.incident v).filter (fun e => a e = true) ≠ T := by
  constructor
  · rintro ⟨l, hl, hal⟩ heq
    simp only [tseitinClause, Finset.mem_image] at hl
    obtain ⟨e, he, rfl⟩ := hl
    have : e ∈ (G.incident v).filter (fun e => a e = true) ↔ e ∈ T := by rw [heq]
    simp only [Finset.mem_filter, he, true_and] at this
    cases h : a e <;> simp_all
  · intro hne
    by_contra hns
    apply hne
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hae⟩
      by_contra heT
      exact hns ⟨(e, decide (e ∉ T)), Finset.mem_image_of_mem _ he, by simp [hae, heT]⟩
    · intro heT
      refine ⟨hT heT, ?_⟩
      by_contra hae
      exact hns ⟨(e, decide (e ∉ T)), Finset.mem_image_of_mem _ (hT heT), by simpa [heT] using hae⟩

/-- A satisfying assignment has an odd number of true edges exactly at `v0`. -/
theorem tcount_of_satisfies {G : EdgeGraph m n} {v0 : Fin m} {a : Fin n → Bool}
    (ha : PEqualNP.ProofComplexity.Satisfies a (↑(tseitin G v0) : Set (PEqualNP.ProofComplexity.Clause (Fin n)))) (v : Fin m) :
    (tcount G a v % 2 = 1 ↔ v = v0) := by
  by_contra hne
  have hsub : (G.incident v).filter (fun e => a e = true) ⊆ G.incident v := Finset.filter_subset _ _
  have hmem : tseitinClause G v ((G.incident v).filter (fun e => a e = true)) ∈ tseitin G v0 :=
    mem_tseitin.2 ⟨v, _, hsub, fun h => hne (by unfold tcount; rw [h]), rfl⟩
  exact (clauseSat_tseitinClause hsub a).1 (ha _ hmem) rfl

theorem card_ends (G : EdgeGraph m n) (e : Fin n) :
    (Finset.univ.filter fun v => (G.ends e).1 = v ∨ (G.ends e).2 = v).card = 2 := by
  have : (Finset.univ.filter fun v => (G.ends e).1 = v ∨ (G.ends e).2 = v) =
      {(G.ends e).1, (G.ends e).2} := by
    ext v; simp [eq_comm]
  rw [this, Finset.card_pair (G.loopless e)]

theorem sum_tcount (G : EdgeGraph m n) (a : Fin n → Bool) :
    ∑ v, tcount G a v = 2 * (Finset.univ.filter fun e => a e = true).card := by
  unfold tcount EdgeGraph.incident
  simp only [Finset.filter_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hae : a e = true
  · simp only [hae, and_true]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, card_ends]
    simp
  · simp [hae]

theorem tseitin_unsat (G : EdgeGraph m n) (v0 : Fin m) :
    ¬ PEqualNP.ProofComplexity.Satisfiable
      (↑(tseitin G v0) : Set (PEqualNP.ProofComplexity.Clause (Fin n))) := by
  rintro ⟨a, ha⟩
  have h1 : (∑ v, tcount G a v) % 2 = 1 := by
    rw [Finset.sum_nat_mod]
    have : ∀ v, tcount G a v % 2 = if v = v0 then 1 else 0 := by
      intro v
      have := tcount_of_satisfies ha v
      split_ifs with hv <;> omega
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum_tcount] at h1
  omega

/-! ### The Duplicator strategy -/

/-- The assignment `a` breaks the charge condition of the Tseitin formula at `u`. -/
def Bad (G : EdgeGraph m n) (v0 : Fin m) (a : Fin n → Bool) (u : Fin m) : Prop :=
  ¬ (tcount G a u % 2 = 1 ↔ u = v0)

/-- Flipping an edge not at `u` keeps the count at `u`. -/
theorem tcount_flip_of_not_mem {G : EdgeGraph m n} {a : Fin n → Bool} {e : Fin n} {u : Fin m}
    (h : e ∉ G.incident u) : tcount G (Function.update a e (!a e)) u = tcount G a u := by
  unfold tcount
  congr 1
  apply Finset.filter_congr
  intro x hx
  have : x ≠ e := by rintro rfl; exact h hx
  rw [Function.update_of_ne this]

/-- Flipping an edge at `u` changes the parity of the count at `u`. -/
theorem tcount_flip_of_mem {G : EdgeGraph m n} {a : Fin n → Bool} {e : Fin n} {u : Fin m}
    (h : e ∈ G.incident u) :
    (tcount G (Function.update a e (!a e)) u % 2 = 1 ↔ ¬ tcount G a u % 2 = 1) := by
  unfold tcount
  set A := (G.incident u).filter fun x => a x = true
  set B := (G.incident u).filter fun x => Function.update a e (!a e) x = true
  have hAB : A.erase e = B.erase e := by
    ext x
    by_cases hx : x = e
    · subst hx; simp
    · simp [A, B, hx]
  cases hae : a e
  · have heA : e ∉ A := by simp [A, hae]
    have heB : e ∈ B := by simp [B, h, hae]
    have h1 := Finset.card_erase_add_one heB
    rw [← hAB, Finset.erase_eq_of_notMem heA] at h1
    omega
  · have heA : e ∈ A := by simp [A, h, hae]
    have heB : e ∉ B := by simp [B, hae]
    have h1 := Finset.card_erase_add_one heA
    rw [hAB, Finset.erase_eq_of_notMem heB] at h1
    omega

/-- Moving the violation along a path avoiding `S`, without changing the edges of `S`. -/
theorem move_violation {G : EdgeGraph m n} {v0 : Fin m} {S : Finset (Fin n)} {w v' : Fin m}
    (hr : G.Reach S w v') (a : Fin n → Bool) (ha : ∀ u, Bad G v0 a u ↔ u = w) :
    ∃ a' : Fin n → Bool, (∀ e ∈ S, a' e = a e) ∧ ∀ u, Bad G v0 a' u ↔ u = v' := by
  induction hr with
  | refl => exact ⟨a, fun _ _ => rfl, ha⟩
  | @tail x y _ hxy ih =>
    obtain ⟨a', ha'S, ha'⟩ := ih
    obtain ⟨e, heS, hends⟩ := hxy
    refine ⟨Function.update a' e (!a' e), fun f hf => ?_, fun u => ?_⟩
    · rw [Function.update_of_ne (by rintro rfl; exact heS hf)]
      exact ha'S f hf
    · have hxy : x ≠ y := by
        have := G.loopless e
        rcases hends with h | h <;> rw [h] at this <;> simp at this <;> grind
      have hinc : e ∈ G.incident u ↔ u = x ∨ u = y := by
        rcases hends with h | h <;> simp [EdgeGraph.incident, h, eq_comm, or_comm]
      have hu := ha' u
      by_cases hue : e ∈ G.incident u
      · have := tcount_flip_of_mem (a := a') hue
        unfold Bad at hu ⊢
        rcases hinc.1 hue with rfl | rfl
        · simp only [hxy, iff_false] at hu ⊢
          tauto
        · simp only [Ne.symm hxy, iff_false, iff_true] at hu ⊢
          tauto
      · have := tcount_flip_of_not_mem (a := a') hue
        unfold Bad at hu ⊢
        rw [this, hu]
        rw [hinc] at hue
        tauto

theorem adj_mono {G : EdgeGraph m n} {S S' : Finset (Fin n)} (h : S' ⊆ S) {u w : Fin m}
    (hadj : G.Adj S u w) : G.Adj S' u w := by
  obtain ⟨e, he, h2⟩ := hadj
  exact ⟨e, fun h' => he (h h'), h2⟩

theorem reach_mono {G : EdgeGraph m n} {S S' : Finset (Fin n)} (h : S' ⊆ S) {u w : Fin m}
    (hr : G.Reach S u w) : G.Reach S' u w := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.tail (adj_mono h hxy)

theorem reach_symm {G : EdgeGraph m n} {S : Finset (Fin n)} {u w : Fin m}
    (hr : G.Reach S u w) : G.Reach S w u := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    obtain ⟨e, he, h⟩ := hxy
    exact Relation.ReflTransGen.head ⟨e, he, h.symm⟩ ih

theorem bigComp_mono {G : EdgeGraph m n} {S S' : Finset (Fin n)} (h : S' ⊆ S) {w : Fin m}
    (hb : G.BigComp S w) : G.BigComp S' w := by
  unfold EdgeGraph.BigComp at *
  refine lt_of_lt_of_le hb (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact reach_mono h

/-- Two big components of the same graph meet. -/
theorem reach_of_bigComp {G : EdgeGraph m n} {S : Finset (Fin n)} {w v : Fin m}
    (hw : G.BigComp S w) (hv : G.BigComp S v) : G.Reach S w v := by
  classical
  unfold EdgeGraph.BigComp at hw hv
  obtain ⟨x, hx⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.filter_subset (fun u => G.Reach S w u) Finset.univ)
    (Finset.filter_subset (fun u => G.Reach S v u) Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx.1.trans (reach_symm hx.2)

/-- If every edge at `w` is deleted, only `w` is reachable from `w`. -/
theorem reach_isolated {G : EdgeGraph m n} {S : Finset (Fin n)} {w x : Fin m}
    (hS : G.incident w ⊆ S) (hr : G.Reach S w x) : x = w := by
  induction hr with
  | refl => rfl
  | @tail y z _ hyz ih =>
    subst ih
    obtain ⟨e, he, h⟩ := hyz
    exfalso
    apply he
    apply hS
    rcases h with h | h <;> simp [EdgeGraph.incident, h]

/-- The positions of a partial assignment where Duplicator keeps the game going: few literals,
an extension to a full assignment violating the charge condition at exactly one vertex `w`, and
`w` in a big component after deleting the assigned edges. -/
def tseitinH (G : EdgeGraph m n) (v0 : Fin m) (k : ℕ) :
    Set (Finset (PEqualNP.ProofComplexity.Literal (Fin n))) :=
  {ρ | ρ.card ≤ k + 1 ∧ ∃ (a : Fin n → Bool) (w : Fin m), (∀ p ∈ ρ, a p.1 = p.2) ∧
    (∀ u, Bad G v0 a u ↔ u = w) ∧ G.BigComp (ρ.image Prod.fst) w}

theorem tseitin_duplicator (G : EdgeGraph m n) (v0 : Fin m) (k : ℕ) (hm : 2 ≤ m)
    (hbig : ∀ S : Finset (Fin n), S.card ≤ k + 1 → ∃ v, G.BigComp S v)
    (h0 : G.BigComp ∅ v0) :
    Nonempty (DuplicatorStrategy
      (↑(tseitin G v0) : Set (PEqualNP.ProofComplexity.Clause (Fin n))) k) := by
  refine ⟨⟨tseitinH G v0 k, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ρ ⟨-, a, w, ha, -⟩ v b h1 h2
    have e1 := ha (v, b) h1
    have e2 := ha (v, !b) h2
    simp only at e1 e2
    rw [e1] at e2
    cases b <;> simp at e2
  · refine ⟨by simp, fun _ => false, v0, by simp, fun u => ?_, by simpa using h0⟩
    simp [Bad, tcount]
  · rintro ρ ⟨hc, a, w, ha, hw, hb⟩ σ hσ
    exact ⟨(Finset.card_le_card hσ).trans hc, a, w, fun p hp => ha p (hσ hp), hw,
      bigComp_mono (Finset.image_subset_image hσ) hb⟩
  · rintro ρ ⟨-, a, w, ha, hw, hb⟩ hk e
    by_cases he : e ∈ ρ.image Prod.fst
    · obtain ⟨⟨e', b⟩, hp, rfl⟩ := Finset.mem_image.1 he
      refine ⟨b, ?_⟩
      rw [Finset.insert_eq_of_mem hp]
      exact ⟨by omega, a, w, ha, hw, hb⟩
    · have hcard : (insert e (ρ.image Prod.fst)).card ≤ k + 1 :=
        (Finset.card_insert_le _ _).trans (by have := Finset.card_image_le (s := ρ) (f := Prod.fst); omega)
      obtain ⟨v', hv'⟩ := hbig _ hcard
      have hr : G.Reach (ρ.image Prod.fst) w v' :=
        reach_of_bigComp hb (bigComp_mono (Finset.subset_insert _ _) hv')
      obtain ⟨a', ha'S, ha'⟩ := move_violation hr a hw
      refine ⟨a' e, ⟨(Finset.card_insert_le _ _).trans (by omega), a', v', ?_, ha', ?_⟩⟩
      · intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · rfl
        · rw [ha'S _ (Finset.mem_image_of_mem _ hp)]
          exact ha p hp
      · rwa [Finset.image_insert]
  · rintro ρ ⟨-, a, w, ha, hw, hb⟩ C hC hf
    obtain ⟨u, T, hT, hpar, rfl⟩ := mem_tseitin.1 hC
    have hval : ∀ e ∈ G.incident u, (e, decide (e ∈ T)) ∈ ρ := by
      intro e he
      have := hf _ (Finset.mem_image_of_mem _ he)
      simpa using this
    have hfil : (G.incident u).filter (fun e => a e = true) = T := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨he, hae⟩
        have := ha _ (hval e he)
        simp only at this
        rw [hae] at this
        simpa using this.symm
      · intro heT
        refine ⟨hT heT, ?_⟩
        have := ha _ (hval e (hT heT))
        simpa [heT] using this
    have hbad : Bad G v0 a u := by
      unfold Bad tcount
      rw [hfil]
      intro h
      exact hpar (propext h)
    have huw : u = w := (hw u).1 hbad
    subst huw
    have hS : G.incident u ⊆ ρ.image Prod.fst := fun e he =>
      Finset.mem_image.2 ⟨_, hval e he, rfl⟩
    classical
    unfold EdgeGraph.BigComp at hb
    have : (Finset.univ.filter fun x => G.Reach (ρ.image Prod.fst) u x) ⊆ {u} := by
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact reach_isolated hS
    have := Finset.card_le_card this
    simp at this
    omega

end PEqualNP.Search.Helpers

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers (DuplicatorStrategy Falsifies duplicator_no_narrow_refutation)

/-- A local Boolean encoding of the variables of `G` by those of `F`, with local axiom proofs. -/
structure LocalEncoding {X Y : Type} [DecidableEq X]
    (F : Set (Clause X)) (G : Set (Clause Y)) (d a : Nat) where
  assign : (X → Bool) → Y → Bool
  support : Y → Finset X
  bounded : ∀ j, (support j).card ≤ d
  depends : ∀ j {α β : X → Bool}, Set.EqOn α β ↑(support j) → assign α j = assign β j
  axiom_local : ∀ C ∈ G, ∃ S : Finset X, S.card ≤ a ∧ ∀ α,
    (∀ D ∈ F, D.image Prod.fst ⊆ S → ClauseSat α D) → ClauseSat (assign α) C

variable {X Y : Type} [DecidableEq X]
variable {F : Set (Clause X)} {G : Set (Clause Y)} {d a k K : Nat}

private def realize (S : Finset X) (α : X → Bool) : Finset (Literal X) :=
  S.image (fun v => (v,α v))

private theorem realize_card (S : Finset X) (α : X → Bool) :
    (realize S α).card = S.card :=
  Finset.card_image_of_injective S (fun _ _ same => congrArg Prod.fst same)

private theorem mem_realize {S : Finset X} {α : X → Bool} {v : X} {b : Bool} :
    (v,b) ∈ realize S α ↔ v ∈ S ∧ α v = b := by
  simp [realize]

private theorem realize_subset {S T : Finset X} (sub : S ⊆ T) (α : X → Bool) :
    realize S α ⊆ realize T α :=
  Finset.image_mono (fun v => (v,α v)) sub

private theorem extend_to (D : DuplicatorStrategy F K) {S T : Finset X}
    {α : X → Bool} (good : realize S α ∈ D.H) (bound : (S ∪ T).card ≤ K+1) :
    ∃ β : X → Bool, Set.EqOn β α ↑S ∧ realize (S ∪ T) β ∈ D.H := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨α,fun _ _ => rfl,by simpa using good⟩
  | @insert v T fresh ih =>
    rw [Finset.union_insert] at bound ⊢
    have previous : (S ∪ T).card ≤ K+1 :=
      (Finset.card_le_card (Finset.subset_insert v _)).trans bound
    obtain ⟨β,agrees,available⟩ := ih previous
    by_cases known : v ∈ S ∪ T
    · rw [Finset.insert_eq_of_mem known]
      exact ⟨β,agrees,available⟩
    · have spare : (realize (S ∪ T) β).card ≤ K := by
        rw [realize_card]
        rw [Finset.card_insert_of_notMem known] at bound
        omega
      obtain ⟨b,grown⟩ := D.extend _ available spare v
      let γ := Function.update β v b
      have preserve (x : X) (hx : x ∈ S ∪ T) : γ x = β x := by
        have ne : x ≠ v := fun same => known (same ▸ hx)
        simp [γ, Function.update_of_ne ne]
      have sameImage : realize (S ∪ T) γ = realize (S ∪ T) β := by
        unfold realize
        apply Finset.image_congr
        intro x hx
        exact congrArg (Prod.mk x) (preserve x hx)
      have newValue : γ v = b := by simp [γ]
      have insertion :
          realize (insert v (S ∪ T)) γ = insert (v,b) (realize (S ∪ T) β) := by
        change (insert v (S ∪ T)).image (fun x => (x,γ x)) = _
        rw [Finset.image_insert, newValue]
        exact congrArg (insert (v,b)) sameImage
      refine ⟨γ, fun x hx => (preserve x (Finset.mem_union_left _ hx)).trans (agrees hx),?_⟩
      rw [insertion]
      exact grown

namespace LocalEncoding

private def footprint (E : LocalEncoding F G d a) (ρ : Finset (Literal Y)) : Finset X :=
  ρ.biUnion (fun l => E.support l.1)

private theorem footprint_card (E : LocalEncoding F G d a) (ρ : Finset (Literal Y)) :
    (E.footprint ρ).card ≤ d * ρ.card := by
  simpa only [footprint, Nat.mul_comm] using
    Finset.card_biUnion_le_card_mul ρ (fun l => E.support l.1) d (fun l _ => E.bounded l.1)

private theorem support_subset (E : LocalEncoding F G d a) {ρ : Finset (Literal Y)}
    {l : Literal Y} (present : l ∈ ρ) : E.support l.1 ⊆ E.footprint ρ :=
  fun _ hit => Finset.mem_biUnion.mpr ⟨l,present,hit⟩

private theorem footprint_subset (E : LocalEncoding F G d a) {ρ τ : Finset (Literal Y)}
    (sub : ρ ⊆ τ) : E.footprint ρ ⊆ E.footprint τ := by
  intro x hx
  obtain ⟨l,hl,hit⟩ := Finset.mem_biUnion.mp hx
  exact E.support_subset (sub hl) hit

private theorem local_axiom_sat (D : DuplicatorStrategy F K) {S T : Finset X}
    {β : X → Bool} (good : realize (T ∪ S) β ∈ D.H)
    (C : Clause X) (ax : C ∈ F) (contained : C.image Prod.fst ⊆ S) : ClauseSat β C := by
  classical
  by_contra fails
  apply D.no_falsify _ good C ax
  intro l hl
  have wrong : β l.1 ≠ l.2 := fun eq => fails ⟨l,hl,eq⟩
  refine mem_realize.mpr ⟨Finset.mem_union_right _ (contained (Finset.mem_image_of_mem _ hl)),?_⟩
  cases bi : β l.1 <;> cases sign : l.2 <;> simp_all

/-- Lift Duplicator's strategy by keeping the source supports of the assigned output variables. -/
def strategy [DecidableEq Y] (E : LocalEncoding F G d a) (D : DuplicatorStrategy F K)
    (budget : d*(k+1)+a ≤ K+1) : DuplicatorStrategy G k := by
  refine {
    H := {ρ | ρ.card ≤ k+1 ∧ ∃ α : X → Bool,
      (∀ l ∈ ρ, E.assign α l.1 = l.2) ∧ realize (E.footprint ρ) α ∈ D.H}
    consistent := ?_
    empty_mem := ?_
    restrict := ?_
    extend := ?_
    no_falsify := ?_
  }
  · intro ρ good j b present opposite
    obtain ⟨_,α,fits,_⟩ := good
    have different := (fits (j,b) present).symm.trans (fits (j,!b) opposite)
    cases b <;> simp at different
  · refine ⟨by simp,fun _ => false,by simp,?_⟩
    simpa [footprint, realize] using D.empty_mem
  · intro ρ good τ sub
    obtain ⟨cap,α,fits,haveSource⟩ := good
    exact ⟨(Finset.card_le_card sub).trans cap,α,fun l hl => fits l (sub hl),
      D.restrict _ haveSource _ (realize_subset (E.footprint_subset sub) α)⟩
  · intro ρ good cap j
    obtain ⟨_,α,fits,haveSource⟩ := good
    have bound : (E.footprint ρ ∪ E.support j).card ≤ K+1 := by
      calc
        _ ≤ d * ρ.card + d :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add (E.footprint_card ρ) (E.bounded j))
        _ = d * (ρ.card+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ d * (k+1) := Nat.mul_le_mul_left d (Nat.succ_le_succ cap)
        _ ≤ _ := (Nat.le_add_right _ _).trans budget
    obtain ⟨β,keep,available⟩ := extend_to D haveSource bound
    let b := E.assign β j
    have newCap : (insert (j,b) ρ).card ≤ k+1 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ cap)
    refine ⟨b,newCap,β,?_,?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | old
      · rfl
      · exact (E.depends l.1 (fun _ hit => keep (E.support_subset old hit))).trans (fits l old)
    · change realize ((insert (j,b) ρ).biUnion (fun l => E.support l.1)) β ∈ D.H
      rw [Finset.biUnion_insert, Finset.union_comm]
      exact available
  · intro ρ good C ax falseClause
    obtain ⟨cap,α,fits,haveSource⟩ := good
    obtain ⟨S,small,localRules⟩ := E.axiom_local C ax
    have bound : (E.footprint ρ ∪ S).card ≤ K+1 := by
      calc
        _ ≤ d * ρ.card + a :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add (E.footprint_card ρ) small)
        _ ≤ d * (k+1) + a := Nat.add_le_add_right (Nat.mul_le_mul_left d cap) a
        _ ≤ K+1 := budget
    obtain ⟨β,keep,available⟩ := extend_to D haveSource bound
    obtain ⟨l,hl,eval⟩ := localRules β (local_axiom_sat D available)
    have present : (l.1,!l.2) ∈ ρ := falseClause l hl
    have same := E.depends l.1 (fun _ hit => keep (E.support_subset present hit))
    have different : l.2 = !l.2 := eval.symm.trans (same.trans (fits (l.1,!l.2) present))
    cases sign : l.2 <;> simp [sign] at different

end LocalEncoding

theorem local_encoding_no_refutation [DecidableEq Y] (E : LocalEncoding F G d a)
    (D : DuplicatorStrategy F K) (budget : d*(k+1)+a ≤ K+1)
    (π : List (Clause Y)) (refutation : IsRefutation G π) (width : ∀ C ∈ π, C.card ≤ k) :
    False :=
  duplicator_no_narrow_refutation (E.strategy D budget) π refutation width

end PEqualNP.ResolutionCover

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity

variable {J X Y : Type} [DecidableEq X] [DecidableEq Y]

/-- The clauses asking for exactly one row in a demanded fiber and zero in another fiber. -/
def fiberClauses (rows : Finset Y) (needed : Prop) : Set (Clause Y) :=
  {C | (needed ∧ C = rows.image (fun t => (t, true))) ∨
    (¬needed ∧ ∃ t ∈ rows, C = {(t, false)}) ∨
    (∃ t ∈ rows, ∃ u ∈ rows, t ≠ u ∧ C = {(t, false), (u, false)})}

def coverCNF (fiber : J → Finset Y) (needed : J → Prop) : Set (Clause Y) :=
  {C | ∃ j, C ∈ fiberClauses (fiber j) (needed j)}

theorem satisfies_fiber_iff (flags : Y → Bool) (rows : Finset Y) (needed : Prop)
    [Decidable needed] :
    Satisfies flags (fiberClauses rows needed) ↔
      (rows.filter (fun t => flags t = true)).card = if needed then 1 else 0 := by
  classical
  let chosen := rows.filter (fun t => flags t = true)
  have member (t : Y) : t ∈ chosen ↔ t ∈ rows ∧ flags t = true := Finset.mem_filter
  constructor
  · intro holds
    have upper : chosen.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro t ht u hu
      by_contra distinct
      have sat := holds {(t, false), (u, false)}
        (Or.inr (Or.inr ⟨t, ((member t).mp ht).1, u, ((member u).mp hu).1, distinct, rfl⟩))
      obtain ⟨l, inPair, value⟩ := sat
      simp only [Finset.mem_insert, Finset.mem_singleton] at inPair
      rcases inPair with rfl | rfl
      · rw [((member t).mp ht).2] at value
        exact Bool.noConfusion value
      · rw [((member u).mp hu).2] at value
        exact Bool.noConfusion value
    by_cases active : needed
    · have sat := holds _ (Or.inl ⟨active, rfl⟩)
      obtain ⟨l, hl, value⟩ := sat
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hl
      have positive := Finset.card_pos.mpr ⟨t, (member t).mpr ⟨ht, value⟩⟩
      rw [ite_eq_left active]
      exact le_antisymm upper positive
    · rw [ite_eq_right active]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨l, hl, value⟩ := holds {(t, false)}
        (Or.inr (Or.inl ⟨active, t, ((member t).mp ht).1, rfl⟩))
      rw [Finset.mem_singleton.mp hl, ((member t).mp ht).2] at value
      exact Bool.noConfusion value
  · intro exactCount C hC
    change chosen.card = if needed then 1 else 0 at exactCount
    rcases hC with ⟨active, rfl⟩ | ⟨inactive, t, ht, rfl⟩ | ⟨t, ht, u, hu, distinct, rfl⟩
    · rw [ite_eq_left active] at exactCount
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < chosen.card by omega)
      exact ⟨(t, true), Finset.mem_image_of_mem _ ((member t).mp ht).1, ((member t).mp ht).2⟩
    · refine ⟨(t, false), Finset.mem_singleton_self _, ?_⟩
      rw [ite_eq_right inactive] at exactCount
      cases h : flags t
      · rfl
      · have hit := (member t).mpr ⟨ht, h⟩
        rw [Finset.card_eq_zero.mp exactCount] at hit
        exact (Finset.notMem_empty _ hit).elim
    · by_cases htFalse : flags t = false
      · exact ⟨(t, false), Finset.mem_insert_self _ _, htFalse⟩
      by_cases huFalse : flags u = false
      · exact ⟨(u, false), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), huFalse⟩
      have upper : chosen.card ≤ 1 := by split at exactCount <;> omega
      have ht' : t ∈ chosen := (member t).mpr ⟨ht, Bool.eq_true_of_not_eq_false htFalse⟩
      have hu' : u ∈ chosen := (member u).mpr ⟨hu, Bool.eq_true_of_not_eq_false huFalse⟩
      exact (distinct (Finset.card_le_one.mp upper t ht' u hu')).elim

theorem satisfies_cover_iff (flags : Y → Bool) (fiber : J → Finset Y) (needed : J → Prop)
    [∀ j, Decidable (needed j)] :
    Satisfies flags (coverCNF fiber needed) ↔
      ∀ j, ((fiber j).filter (fun t => flags t = true)).card = if needed j then 1 else 0 := by
  constructor
  · intro ok j
    exact (satisfies_fiber_iff flags _ _).mp (fun C hC => ok C ⟨j, hC⟩)
  · rintro ok C ⟨j, hC⟩
    exact (satisfies_fiber_iff flags _ _).mpr (ok j) C hC

end PEqualNP.ResolutionCover

namespace PEqualNP.ResolutionCover

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61134.Clause (Allowed)

variable {v m : Nat} {len : Fin m → Nat}

def clauseHolds (F : Formula v m len) (Y : Fin v → Bool) (h : Fin m) : Prop :=
  ∃ j : Fin (len h), Y (F h j).1 = (F h j).2

def clauseScope (F : Formula v m len) (h : Fin m) : Finset (Fin v) :=
  Finset.univ.image (fun j => (F h j).1)

private theorem clauseScope_mem (F : Formula v m len) (h : Fin m) (j : Fin (len h)) :
    (F h j).1 ∈ clauseScope F h := Finset.mem_image_of_mem _ (Finset.mem_univ j)

private noncomputable def repair (F : Formula v m len) (Y : Fin v → Bool) : Formula v m len := by
  classical
  exact fun h j => if clauseHolds F Y h then F h j else ((F h j).1, Y (F h j).1)

private theorem repair_var (F : Formula v m len) (Y : Fin v → Bool)
    (h : Fin m) (j : Fin (len h)) : (repair F Y h j).1 = (F h j).1 := by
  unfold repair
  split <;> rfl

private theorem repair_owner (F : Formula v m len) (Y : Fin v → Bool) :
    owner (repair F Y) = owner F := by
  funext s
  rcases s with i | ⟨h, j⟩
  · rfl
  · exact repair_var F Y h j

private theorem fiberNext_congr {f g : Slot v len → Fin v} (same : f = g)
    (hf : ∀ i, f (.inl i) = i) (hg : ∀ i, g (.inl i) = i) (s : Slot v len) :
    fiberNext f Sum.inl hf s = fiberNext g Sum.inl hg s := by
  subst g
  rfl

private theorem repair_cycle (F : Formula v m len) (Y : Fin v → Bool)
    (s : Slot v len) (b : Bool) : cycleTrip (repair F Y) s b = cycleTrip F s b := by
  have same : nextSlot (repair F Y) s = nextSlot F s :=
    fiberNext_congr (repair_owner F Y) (fun _ => rfl) (fun _ => rfl) s
  simp only [cycleTrip, same]

private theorem repair_sat (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) : Satisfies ∅ (repair F Y) (fun _ => false) Y := by
  refine ⟨by simp, ?_⟩
  intro h
  by_cases holds : clauseHolds F Y h
  · have witness := holds
    obtain ⟨j, hj⟩ := witness
    exact ⟨j, by simpa [repair, holds] using hj⟩
  · exact ⟨⟨0, positive h⟩, by simp [repair, holds]⟩

private def rowClause (t : Triple v len) : Option (Fin m) :=
  match t.2.1 with
  | .inr (.inr o) => some o.1
  | _ => none

private def keepRow (F : Formula v m len) (Y : Fin v → Bool) (t : Triple v len) : Prop :=
  ∀ h, rowClause t = some h → clauseHolds F Y h

private noncomputable def fullSelection (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) : Finset (Triple v len) :=
  selected (repair F Y) (repair_sat F positive Y)

/-- A total row selection. A false clause supplies no clause rows. -/
noncomputable def rawSelection (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) : Finset (Triple v len) := by
  classical
  exact (fullSelection F positive Y).filter (keepRow F Y)

private theorem mem_fullSelection {F : Formula v m len} {positive : ∀ h, 0 < len h}
    {Y : Fin v → Bool} {t : Triple v len} :
    t ∈ fullSelection F positive Y ↔
      (∃ s, t = cycleTrip F s (Y (owner F s))) ∨
      (∃ i, t = pinTrip i false (Y i)) ∨
      (∃ h j, t = clauseTrip h j (canonical (repair F Y) (repair_sat F positive Y) h j)
        (Y (F h j).1)) := by
  unfold fullSelection selected
  rw [mem_witness]
  simp only [repair_var, repair_owner, repair_cycle]

theorem rawSelection_subset (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) : rawSelection F positive Y ⊆ Board ∅ F := by
  classical
  intro t ht
  have original := Finset.mem_filter.mp ht
  refine mem_board.mpr ?_
  rcases mem_fullSelection.mp original.1 with ⟨s, rfl⟩ | ⟨i, rfl⟩ | ⟨h, j, rfl⟩
  · exact Or.inl ⟨s, _, rfl⟩
  · exact Or.inr (Or.inl ⟨i, false, Y i, by simp, rfl⟩)
  · let a := canonical (repair F Y) (repair_sat F positive Y) h j
    have sat : clauseHolds F Y h := original.2 h rfl
    have allowed := (canonical_placement (repair F Y) (repair_sat F positive Y)).2 h j
    have here : Allowed (fun _ => literal F h j (Y (F h j).1)) j a.val := by
      simp only [repair_var] at allowed
      have all (l : Fin (len h)) : literal (repair F Y) h l (Y (F h l).1) =
          literal F h l (Y (F h l).1) := by simp [literal, repair, sat]
      simpa only [Allowed, all] using allowed
    exact Or.inr (Or.inr ⟨h, j, a, _, here, rfl⟩)

theorem raw_cycle_mem (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (s : Slot v len) (b : Bool) :
    cycleTrip F s b ∈ rawSelection F positive Y ↔ b = Y (owner F s) := by
  classical
  rw [rawSelection, Finset.mem_filter]
  have before : cycleTrip F s b ∈ fullSelection F positive Y ↔ b = Y (owner F s) := by
    unfold fullSelection
    rw [← repair_cycle F Y s b, selected_cycle_mem, repair_owner]
  rw [before]
  simp [keepRow, rowClause, cycleTrip]

theorem raw_pin_mem (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (i : Fin v) (p b : Bool) :
    pinTrip i p b ∈ rawSelection F positive Y ↔ p = false ∧ b = Y i := by
  classical
  rw [rawSelection, Finset.mem_filter, fullSelection, selected_pin_mem]
  simp [keepRow, rowClause, pinTrip]

theorem raw_clause_mem (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (h : Fin m) (j p : Fin (len h)) (b : Bool)
    (valid : Allowed (fun _ => literal F h j b) j p.val) :
    clauseTrip h j p b ∈ rawSelection F positive Y ↔
    clauseHolds F Y h ∧ b = Y (F h j).1 ∧
      (if 0 < j.val ∧ p.val = j.val then
        ∃ k : Fin (len h), k.val < j.val ∧ Y (F h k).1 = (F h k).2
      else ¬ ∃ k : Fin (len h), k.val < j.val ∧ Y (F h k).1 = (F h k).2) := by
  classical
  rw [rawSelection, Finset.mem_filter]
  have keep : keepRow F Y (clauseTrip h j p b) ↔ clauseHolds F Y h := by
    simp [keepRow, rowClause, clauseTrip]
  rw [keep, and_comm]
  apply and_congr_right
  intro holds
  have valid' : Allowed (fun _ => literal (repair F Y) h j b) j p.val := by
    simpa [literal, repair, holds] using valid
  unfold fullSelection
  rw [selected_clause_mem (repair F Y) (repair_sat F positive Y) h j p b valid']
  simp [literal, repair, holds]

abbrev RawVertex (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Left v len ⊕ Middle v len ⊕ Right v len

def touches (w : RawVertex v len) (t : Triple v len) : Prop :=
  w = .inl t.1 ∨ w = .inr (.inl t.2.1) ∨ w = .inr (.inr t.2.2)

def needed : RawVertex v len → Prop
  | .inl a => Required (fun _ => false) a
  | .inr _ => True

def guards : RawVertex v len → Option (Fin m)
  | .inl (.inr (.inr (.inl o))) => some o.1
  | .inl (.inr (.inr (.inr h))) => some h
  | .inr (.inl (.inr (.inr o))) => some o.1
  | .inr (.inr (.inr o, _)) => some o.1
  | _ => none

def vertexSupport (F : Formula v m len) : RawVertex v len → Finset (Fin v)
  | .inl (.inl s) => {owner F s}
  | .inl (.inr (.inl (i, _))) => {i}
  | .inl (.inr (.inr (.inl o))) => clauseScope F o.1
  | .inl (.inr (.inr (.inr h))) => clauseScope F h
  | .inr (.inl (.inl s)) => {owner F s}
  | .inr (.inl (.inr (.inl i))) => {i}
  | .inr (.inl (.inr (.inr o))) => clauseScope F o.1
  | .inr (.inr (.inl i, _)) => {i}
  | .inr (.inr (.inr o, _)) => clauseScope F o.1

theorem vertexSupport_le (F : Formula v m len) {d : Nat} (hd : 1 ≤ d)
    (size : ∀ h, len h ≤ d) (w : RawVertex v len) : (vertexSupport F w).card ≤ d := by
  have cap (h : Fin m) : (clauseScope F h).card ≤ d :=
    Finset.card_image_le.trans (by simpa using size h)
  rcases w with (s | (⟨i,b⟩ | (o | h))) | ((s | (i | o)) | ⟨i | o,b⟩) <;>
    simp only [vertexSupport, Finset.card_singleton] <;> first | exact hd | exact cap _

private theorem cycle_var_touched (F : Formula v m len) (s : Slot v len) (b : Bool)
    {w : RawVertex v len} (hit : touches w (cycleTrip F s b)) :
    owner F s ∈ vertexSupport F w := by
  rcases hit with rfl | rfl | rfl
  · simp [cycleTrip, vertexSupport]
  · have same : owner F (nextSlot F s) = owner F s :=
      fiberNext_owner (owner F) Sum.inl (fun _ => rfl) s
    cases b <;> simp [cycleTrip, vertexSupport, same]
  · rcases s with i | ⟨h,j⟩
    · simp [cycleTrip, vertexSupport, owner]
    · exact clauseScope_mem F h j

theorem raw_selection_agrees (F : Formula v m len) (positive : ∀ h, 0 < len h)
    {Y Z : Fin v → Bool} {w : RawVertex v len} (agree : Set.EqOn Y Z ↑(vertexSupport F w))
    {t : Triple v len} (row : t ∈ Board ∅ F) (hit : touches w t) :
    t ∈ rawSelection F positive Y ↔ t ∈ rawSelection F positive Z := by
  rcases mem_board.mp row with ⟨s,b,rfl⟩ | ⟨i,p,b,_,rfl⟩ | ⟨h,j,p,b,valid,rfl⟩
  · rw [raw_cycle_mem,raw_cycle_mem,agree (cycle_var_touched F s b hit)]
  · have seen : i ∈ vertexSupport F w := by
      rcases hit with rfl | rfl | rfl <;> simp [pinTrip,pinPort,vertexSupport]
    rw [raw_pin_mem,raw_pin_mem,agree seen]
  · have scope : vertexSupport F w = clauseScope F h := by
      rcases hit with rfl | rfl | rfl <;> rfl
    have fixed (k : Fin (len h)) : Y (F h k).1 = Z (F h k).1 :=
      agree (scope.symm ▸ clauseScope_mem F h k)
    simp only [raw_clause_mem F positive _ h j p b valid, clauseHolds, fixed]

private theorem right_separate {W : Finset (Triple v len)}
    (covers : Covers (fun _ => false) W) :
    Set.InjOn (fun t : Triple v len => t.2.2) (W : Set (Triple v len)) := by
  classical
  have eq : (W.image (fun t => t.2.2)) = Finset.univ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact covers.2.2.2 c
  apply Finset.injOn_of_card_image_eq
  apply le_antisymm Finset.card_image_le
  rw [eq, Finset.card_univ, card_right]
  exact covers.1

private theorem keep_touched (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (w : RawVertex v len)
    (ready : ∀ h, guards w = some h → clauseHolds F Y h)
    {t : Triple v len} (ht : t ∈ fullSelection F positive Y) (hit : touches w t) :
    keepRow F Y t := by
  rcases mem_fullSelection.mp ht with ⟨s,rfl⟩ | ⟨i,rfl⟩ | ⟨h,j,rfl⟩
  · simp [keepRow, rowClause, cycleTrip]
  · simp [keepRow, rowClause, pinTrip]
  · have related : guards w = rowClause (clauseTrip (v := v) h j
        (canonical (repair F Y) (repair_sat F positive Y) h j) (Y (F h j).1)) := by
      rcases hit with rfl | rfl | rfl <;> rfl
    intro g hg
    exact ready g (related.trans hg)

/-- Each fiber is correct as soon as its own source clause holds. -/
theorem raw_fiber_exact (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (w : RawVertex v len)
    (ready : ∀ h, guards w = some h → clauseHolds F Y h) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((rawSelection F positive Y).filter (touches w)).card = if needed w then 1 else 0 := by
  classical
  let W := fullSelection F positive Y
  have full : Covers (fun _ => false) W :=
    (selected_solves (repair F Y) (repair_sat F positive Y)).2.1
  have eq : ((rawSelection F positive Y).filter (touches w)) = W.filter (touches w) := by
    ext t
    simp only [rawSelection, Finset.mem_filter, W]
    exact ⟨fun ⟨⟨mem,_⟩,hit⟩ => ⟨mem,hit⟩,
      fun ⟨mem,hit⟩ => ⟨⟨mem,keep_touched F positive Y w ready mem hit⟩,hit⟩⟩
  rw [eq]
  have cover : needed w ↔ ∃ t ∈ W, touches w t := by
    rcases w with a | (b | c)
    · simpa [touches, needed, eq_comm] using full.2.1 a
    · simp only [touches, needed, Sum.inr.injEq, Sum.inl.injEq, Sum.inl_ne_inr,
        Sum.inr_ne_inl, false_or, or_false, true_iff]
      simpa only [eq_comm] using full.2.2.1 b
    · simp only [touches, needed, Sum.inr.injEq, Sum.inr_ne_inl, false_or, true_iff]
      simpa only [eq_comm] using full.2.2.2 c
  have unique : (W.filter (touches w)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht u hu
    obtain ⟨mt, atT⟩ := Finset.mem_filter.mp ht
    obtain ⟨mu, atU⟩ := Finset.mem_filter.mp hu
    rcases w with a | (b | c)
    · simp [touches] at atT atU
      exact separate_left full mt mu (atT.symm.trans atU)
    · simp [touches] at atT atU
      exact separate_middle full mt mu (atT.symm.trans atU)
    · simp [touches] at atT atU
      exact right_separate full mt mu (atT.symm.trans atU)
  by_cases active : needed w
  · obtain ⟨t,mt,hit⟩ := cover.mp active
    rw [ite_eq_left active]
    exact le_antisymm unique (Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨mt,hit⟩⟩)
  · rw [ite_eq_right active]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have present := Finset.mem_filter.mp ht
    exact active (cover.mpr ⟨t,present.1,present.2⟩)

end PEqualNP.ResolutionCover

namespace PEqualNP.ResolutionCover

open PEqualNP.SparseTriples (Formula Triple Board Required)
open PEqualNP.SparseDegree

variable {v m : Nat} {len : Fin m → Nat}

noncomputable def indexSelection (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) : Finset (Fin (count ∅ F)) :=
  toIndex ∅ F (rawSelection F positive Y)

private noncomputable def location : RawVertex v len → Fin 3 × Fin (width v len)
  | .inl a => (0,leftEmbed v len a)
  | .inr (.inl b) => (1,middleEmbed v len b)
  | .inr (.inr c) => (2,rightEmbed v len c)

private theorem encoded_touch (w : RawVertex v len) (t : Triple v len) :
    encodeTrip t (location w).1 = (location w).2 ↔ touches w t := by
  rcases w with a | (b | c)
  · change leftEmbed v len t.1 = leftEmbed v len a ↔ touches (.inl a) t
    simp [(leftEmbed v len).injective.eq_iff, touches, eq_comm]
  · change middleEmbed v len t.2.1 = middleEmbed v len b ↔ touches (.inr (.inl b)) t
    simp [(middleEmbed v len).injective.eq_iff, touches, eq_comm]
  · change rightEmbed v len t.2.2 = rightEmbed v len c ↔ touches (.inr (.inr c)) t
    simp [(rightEmbed v len).injective.eq_iff, touches, eq_comm]

private theorem menu_at_location (w : RawVertex v len) :
    (location w).2 ∈ menu (fun _ => false) (location w).1 ↔ needed w := by
  classical
  rcases w with a | (b | c)
  · change leftEmbed v len a ∈
      (Finset.univ.filter (Required (fun _ => false))).image (leftEmbed v len) ↔
        Required (fun _ => false) a
    simp [Finset.mem_image,(leftEmbed v len).injective.eq_iff]
  · change middleEmbed v len b ∈ Finset.univ.image (middleEmbed v len) ↔ True
    exact iff_of_true (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩) trivial
  · change rightEmbed v len c ∈ Finset.univ.image (rightEmbed v len) ↔ True
    exact iff_of_true (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩) trivial

private theorem menu_location {i : Fin 3} {a : Fin (width v len)}
    (hit : a ∈ menu (fun _ => false) i) : ∃ w : RawVertex v len, location w = (i,a) := by
  classical
  fin_cases i
  · change a ∈ (Finset.univ.filter (Required (fun _ => false))).image (leftEmbed v len) at hit
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hit
    exact ⟨.inl u,Prod.ext rfl hu⟩
  · change a ∈ Finset.univ.image (middleEmbed v len) at hit
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hit
    exact ⟨.inr (.inl u),Prod.ext rfl hu⟩
  · change a ∈ Finset.univ.image (rightEmbed v len) at hit
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hit
    exact ⟨.inr (.inr u),Prod.ext rfl hu⟩

private theorem row_location (F : Formula v m len) (i : Fin 3) (r : Fin (count ∅ F)) :
    ∃ w : RawVertex v len, location w = (i,E ∅ F r i) := by
  let t := (enum ∅ F r).val
  fin_cases i
  · exact ⟨.inl t.1,rfl⟩
  · exact ⟨.inr (.inl t.2.1),rfl⟩
  · exact ⟨.inr (.inr t.2.2),rfl⟩

private noncomputable def rawFiber (W : Finset (Triple v len)) (w : RawVertex v len) :
    Finset (Triple v len) :=
  @Finset.filter _ (touches w) (fun _ => Classical.propDecidable _) W

private theorem mem_rawFiber {W : Finset (Triple v len)} {w : RawVertex v len}
    {t : Triple v len} : t ∈ rawFiber W w ↔ t ∈ W ∧ touches w t :=
  @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

private theorem indexed_count (F : Formula v m len) (W : Finset (Triple v len))
    (sub : W ⊆ Board ∅ F) (w : RawVertex v len) :
    ((toIndex ∅ F W).filter (fun r => E ∅ F r (location w).1 = (location w).2)).card =
      (rawFiber W w).card := by
  classical
  let chosen := toIndex ∅ F (rawFiber W w)
  have selected :
      (toIndex ∅ F W).filter (fun r => E ∅ F r (location w).1 = (location w).2) =
        chosen := by
    ext r
    simp only [chosen, Finset.mem_filter, mem_toIndex, mem_rawFiber, E, encoded_touch]
  have supported : rawFiber W w ⊆ Board ∅ F := fun _ ht => sub (mem_rawFiber.mp ht).1
  have injective : Function.Injective (fun r => (enum ∅ F r).val) :=
    fun _ _ same => (enum ∅ F).injective (Subtype.ext same)
  calc
    _ = chosen.card := congrArg Finset.card selected
    _ = (fromIndex ∅ F chosen).card := (Finset.card_image_of_injective _ injective).symm
    _ = (rawFiber W w).card := congrArg Finset.card (from_to ∅ F _ supported)

private theorem guard_scope (F : Formula v m len) (w : RawVertex v len) {h : Fin m}
    (hit : guards w = some h) : vertexSupport F w = clauseScope F h := by
  rcases w with (s | (⟨i,b⟩ | (o | g))) | ((s | (i | o)) | ⟨i | o,b⟩) <;>
    simp_all [guards, vertexSupport]

/-- An indexed fiber depends on at most the variables of one source clause. -/
theorem index_fiber_local (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (size : ∀ h, len h ≤ 3) (i : Fin 3) (a : Fin (width v len)) :
    ∃ (support : Finset (Fin v)) (guard : Option (Fin m)), support.card ≤ 3 ∧
      (∀ h, guard = some h → support = clauseScope F h) ∧
      (∀ {Y Z : Fin v → Bool}, Set.EqOn Y Z ↑support →
        ∀ r, E ∅ F r i = a →
          (r ∈ indexSelection F positive Y ↔ r ∈ indexSelection F positive Z)) ∧
      (∀ Y, (∀ h, guard = some h → clauseHolds F Y h) →
        ((indexSelection F positive Y).filter (fun r => E ∅ F r i = a)).card =
          if a ∈ menu (fun _ => false) i then 1 else 0) := by
  classical
  by_cases found : ∃ w : RawVertex v len, location w = (i,a)
  · obtain ⟨w,label⟩ := found
    have bank : (location w).1 = i := congrArg Prod.fst label
    have number : (location w).2 = a := congrArg Prod.snd label
    rw [← bank, ← number]
    refine ⟨vertexSupport F w,guards w,vertexSupport_le F (by decide) size w,
      fun _ => guard_scope F w,?_,?_⟩
    · intro Y Z agree r hit
      simp only [indexSelection, mem_toIndex]
      exact raw_selection_agrees F positive agree (enum ∅ F r).property
        ((encoded_touch w (enum ∅ F r).val).mp hit)
    · intro Y ready
      change ((toIndex ∅ F (rawSelection F positive Y)).filter _).card = _
      rw [indexed_count F _ (rawSelection_subset F positive Y) w]
      have exact := raw_fiber_exact F positive Y w ready
      change (rawFiber (rawSelection F positive Y) w).card = _ at exact
      by_cases need : needed w
      · simpa only [ite_eq_left need, ite_eq_left ((menu_at_location w).mpr need)] using exact
      · have unrequested : (location w).2 ∉ menu (fun _ => false) (location w).1 :=
          fun hit => need ((menu_at_location w).mp hit)
        simpa only [ite_eq_right need, ite_eq_right unrequested] using exact
  · have unseen (r : Fin (count ∅ F)) : E ∅ F r i ≠ a := by
      intro hit
      obtain ⟨w,label⟩ := row_location F i r
      exact found ⟨w,by simpa only [hit] using label⟩
    have unrequested : a ∉ menu (fun _ => false) i := fun hit => found (menu_location hit)
    refine ⟨∅,none,by simp,by simp,?_,?_⟩
    · intro Y Z _ r hit
      exact (unseen r hit).elim
    · intro Y _
      have empty : (indexSelection F positive Y).filter (fun r => E ∅ F r i = a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hit
        exact unseen r (Finset.mem_filter.mp hit).2
      rw [empty, Finset.card_empty, ite_eq_right unrequested]

end PEqualNP.ResolutionCover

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

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers
open scoped BigOperators

namespace ClauseIndex

variable {v : Nat} (F : Finset (Clause (Fin v)))

noncomputable def row (h : Fin F.card) : Clause (Fin v) :=
  (F.equivFin.symm h).val

theorem row_mem (h : Fin F.card) : row F h ∈ F :=
  (F.equivFin.symm h).property

theorem mem_family_iff (C : Clause (Fin v)) :
    C ∈ F ↔ ∃ h : Fin F.card, row F h = C := by
  constructor
  · intro hC
    refine ⟨F.equivFin ⟨C,hC⟩, ?_⟩
    exact congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨C,hC⟩)
  · rintro ⟨h,rfl⟩
    exact row_mem F h

noncomputable def lengths (h : Fin F.card) : Nat := (row F h).card

/-- The dependent clause representation used by `SparseTriples.Formula`. -/
noncomputable def formula (h : Fin F.card) (j : Fin (lengths F h)) : Fin v × Bool :=
  ((row F h).equivFin.symm j).val

theorem mem_row_iff (h : Fin F.card) (l : Fin v × Bool) :
    l ∈ row F h ↔ ∃ j : Fin (lengths F h), formula F h j = l := by
  constructor
  · intro hl
    refine ⟨(row F h).equivFin ⟨l,hl⟩, ?_⟩
    exact congrArg Subtype.val ((row F h).equivFin.symm_apply_apply ⟨l,hl⟩)
  · rintro ⟨j,rfl⟩
    exact ((row F h).equivFin.symm j).property

theorem row_eq_image (h : Fin F.card) :
    row F h = Finset.univ.image (formula F h) := by
  ext l
  rw [mem_row_iff, Finset.mem_image]
  simp

theorem indexed_satisfies_iff (Y : Fin v → Bool) :
    (∀ h : Fin F.card, ∃ j : Fin (lengths F h), Y (formula F h j).1 = (formula F h j).2) ↔
      Satisfies Y (↑F : Set (Clause (Fin v))) := by
  constructor
  · intro sat C hC
    obtain ⟨h,rfl⟩ := (mem_family_iff F C).mp hC
    obtain ⟨j,hj⟩ := sat h
    exact ⟨formula F h j, (mem_row_iff F h _).mpr ⟨j,rfl⟩, hj⟩
  · intro sat h
    obtain ⟨l,hl,truth⟩ := sat (row F h) (row_mem F h)
    obtain ⟨j,rfl⟩ := (mem_row_iff F h l).mp hl
    exact ⟨j,truth⟩

end ClauseIndex

namespace GridSource

def gridParameter (K : Nat) : Nat := 3 * (K + 1)

def sideLength (K : Nat) : Nat := gridParameter K + 2

abbrev variableCount (K : Nat) : Nat := Fintype.card (SplitGrid.E (gridParameter K))

abbrev vertices (K : Nat) : Nat := Fintype.card (SplitGrid.V (gridParameter K))

theorem variables_eq (K : Nat) : variableCount K = 3 * (sideLength K)^2 := by
  simp only [variableCount, sideLength, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem vertices_eq (K : Nat) : vertices K = 2 * (sideLength K)^2 := by
  simp only [vertices, sideLength, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

noncomputable def graph (K : Nat) : EdgeGraph (vertices K) (variableCount K) :=
  SplitGrid.G (gridParameter K)

private theorem vertices_two (K : Nat) : 2 ≤ vertices K := by
  rw [vertices_eq]
  have positive : 1 ≤ sideLength K := by unfold sideLength; omega
  nlinarith

private theorem degree_le (K : Nat) (x : Fin (vertices K)) :
    ((graph K).incident x).card ≤ 3 := by
  exact (EdgeGraph.ofEquiv_incident_card _ _ _ (SplitGrid.loopless _) x).trans
    (SplitGrid.deg_le _ _)

private theorem big_component (K : Nat) (S : Finset (Fin (variableCount K)))
    (hS : S.card ≤ K + 1) : ∃ x, (graph K).BigComp S x :=
  SplitGrid.bigComp (gridParameter K) (K + 1) (by rfl) S hS

noncomputable def charge (K : Nat) : Fin (vertices K) :=
  Classical.choose (big_component K ∅ (by simp))

noncomputable def clauses (K : Nat) : Finset (Clause (Fin (variableCount K))) :=
  tseitin (graph K) (charge K)

noncomputable def lengths (K : Nat) := ClauseIndex.lengths (clauses K)

noncomputable def formula (K : Nat) (h : Fin (clauses K).card) (j : Fin (lengths K h)) :
    Fin (variableCount K) × Bool := ClauseIndex.formula (clauses K) h j

theorem width3 (K : Nat) (h : Fin (clauses K).card) : lengths K h ≤ 3 :=
  tseitin_width (graph K) (charge K) (degree_le K) _ (ClauseIndex.row_mem (clauses K) h)

theorem unsat (K : Nat) : ¬ Satisfiable (↑(clauses K) : Set (Clause (Fin (variableCount K)))) :=
  tseitin_unsat (graph K) (charge K)

theorem duplicator (K : Nat) :
    Nonempty (DuplicatorStrategy (↑(clauses K) : Set (Clause (Fin (variableCount K)))) K) :=
  tseitin_duplicator (graph K) (charge K) K (vertices_two K) (big_component K)
    (Classical.choose_spec (big_component K ∅ (by simp)))

theorem lengths_positive (K : Nat) (h : Fin (clauses K).card) : 0 < lengths K h := by
  obtain ⟨D⟩ := duplicator K
  by_contra! small
  have empty : ClauseIndex.row (clauses K) h = ∅ := Finset.card_eq_zero.mp (by
    change lengths K h = 0
    omega)
  exact D.no_falsify ∅ D.empty_mem _ (ClauseIndex.row_mem (clauses K) h)
    (by simp [empty, Falsifies])

theorem indexed_unsat (K : Nat) (Y : Fin (variableCount K) → Bool) :
    ¬ ∀ h : Fin (clauses K).card, ∃ j : Fin (lengths K h),
      Y (formula K h j).1 = (formula K h j).2 := by
  intro sat
  exact unsat K ⟨Y, (ClauseIndex.indexed_satisfies_iff (clauses K) Y).mp sat⟩

private theorem tseitin_card_le {m v : Nat} (G : EdgeGraph m v) (z : Fin m)
    (hdegree : ∀ x, (G.incident x).card ≤ 3) : (tseitin G z).card ≤ 8 * m := by
  classical
  let part (x : Fin m) := ((G.incident x).powerset.filter
    (fun T => (T.card % 2 = 1) ≠ (x = z))).image (tseitinClause G x)
  have hpart (x : Fin m) : (part x).card ≤ 8 := by
    unfold part
    calc
      _ ≤ ((G.incident x).powerset.filter (fun T => (T.card % 2 = 1) ≠ (x = z))).card :=
        Finset.card_image_le
      _ ≤ (G.incident x).powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ (G.incident x).card := Finset.card_powerset _
      _ ≤ 8 := Nat.pow_le_pow_right (by decide) (hdegree x)
  change (Finset.univ.biUnion part).card ≤ 8 * m
  calc
    _ ≤ ∑ x, (part x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin m, 8 := Finset.sum_le_sum fun x _ => hpart x
    _ = 8 * m := by simp [Nat.mul_comm]

theorem card_le (K : Nat) : (clauses K).card ≤ 16 * (sideLength K)^2 := by
  calc
    (clauses K).card ≤ 8 * vertices K := tseitin_card_le (graph K) (charge K) (degree_le K)
    _ = 16 * (sideLength K)^2 := by rw [vertices_eq]; omega

theorem occurrences_le (K : Nat) :
    (∑ h : Fin (clauses K).card, lengths K h) ≤ 3 * (clauses K).card := by
  calc
    _ ≤ ∑ _ : Fin (clauses K).card, 3 := Finset.sum_le_sum fun h _ => width3 K h
    _ = 3 * (clauses K).card := by simp [Nat.mul_comm]

end GridSource

end PEqualNP.ResolutionCover

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity (Clause ClauseSat IsRefutation)
open PEqualNP.Search.Helpers (DuplicatorStrategy)
open PEqualNP.SparseTriples (Formula Board slots occurrences)
open PEqualNP.SparseDegree (width count E enum menu fromIndex old_iff)
open PEqualNP.Outside.L_meta_61142_aux

variable {v m : Nat} {len : Fin m → Nat}

def sourceCNF (F : Formula v m len) : Set (Clause (Fin v)) :=
  Set.range (fun h => Finset.univ.image (F h))

theorem source_satisfies (F : Formula v m len) (α : Fin v → Bool) :
    PEqualNP.ProofComplexity.Satisfies α (sourceCNF F) ↔ ∀ h, clauseHolds F α h := by
  constructor
  · intro ok h
    obtain ⟨l, inClause, value⟩ := ok _ ⟨h, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp inClause
    exact ⟨j, value⟩
  · rintro ok _ ⟨h, rfl⟩
    obtain ⟨j, value⟩ := ok h
    exact ⟨F h j, Finset.mem_image_of_mem _ (Finset.mem_univ j), value⟩

private theorem guard_holds (F : Formula v m len) {S : Finset (Fin v)} {g : Option (Fin m)}
    (scope : ∀ h, g = some h → S = clauseScope F h) (α : Fin v → Bool)
    (localSat : ∀ C ∈ sourceCNF F, C.image Prod.fst ⊆ S → ClauseSat α C) :
    ∀ h, g = some h → clauseHolds F α h := by
  intro h guards
  have inside : (Finset.univ.image (F h)).image Prod.fst ⊆ S := by
    rw [scope h guards, Finset.image_image]
    exact Finset.Subset.rfl
  obtain ⟨l, hl, value⟩ := localSat _ ⟨h, rfl⟩ inside
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
  exact ⟨j, value⟩

noncomputable def degreeBoard (F : Formula v m len) : Finset (Fin 3 → Nat) :=
  BF (width v len) (count ∅ F) (E ∅ F)

abbrev BoardRow (F : Formula v m len) := {t // t ∈ degreeBoard F}

noncomputable def liftedFiber (F : Formula v m len) (p : Fin 3 × Nat) : Finset (BoardRow F) :=
  Finset.univ.filter (fun t : BoardRow F => t.val p.1 = p.2)

noncomputable def liftedDemand (F : Formula v m len) (p : Fin 3 × Nat) : Prop :=
  activeF (width v len) (count ∅ F) (menu (fun _ => false)) p.1 p.2

noncomputable def degreeCNF (F : Formula v m len) : Set (Clause (BoardRow F)) :=
  coverCNF (liftedFiber F) (liftedDemand F)

noncomputable def degreeFlags (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) (t : BoardRow F) : Bool :=
  decide (t.val ∈ liftF (width v len) (count ∅ F) (E ∅ F) (indexSelection F positive Y))

private noncomputable def rowsFor (F : Formula v m len) (f : BoardRow F → Bool) :
    Finset (Fin 3 → Nat) :=
  (Finset.univ.filter (fun t : BoardRow F => f t = true)).image Subtype.val

private theorem rowsFor_subset (F : Formula v m len) (f : BoardRow F → Bool) :
    rowsFor F f ⊆ degreeBoard F := by
  rintro t ht
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
  exact r.property

private theorem flag_count (F : Formula v m len) (p : Fin 3 × Nat) (f : BoardRow F → Bool) :
    ((liftedFiber F p).filter (fun t => f t = true)).card =
      (degreeFiber (rowsFor F f) p.1 p.2).card := by
  unfold degreeFiber rowsFor liftedFiber
  rw [Finset.filter_image, Finset.card_image_of_injective _ Subtype.val_injective]
  simp only [Finset.filter_filter, and_comm]

private theorem rows_degreeFlags (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (Y : Fin v → Bool) :
    rowsFor F (degreeFlags F positive Y) =
      liftF (width v len) (count ∅ F) (E ∅ F) (indexSelection F positive Y) := by
  ext t
  constructor
  · intro ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    exact of_decide_eq_true (Finset.mem_filter.mp hr).2
  · intro ht
    have inBoard := (lift_subset_and_ext (width v len) (count ∅ F) (E ∅ F)
      (indexSelection F positive Y)).1 ht
    exact Finset.mem_image.mpr ⟨⟨t, inBoard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ht⟩, rfl⟩

private theorem flags_local (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (size : ∀ h, len h ≤ 3) (t : BoardRow F) :
    ∃ S : Finset (Fin v), S.card ≤ 3 ∧ ∀ α β : Fin v → Bool,
      Set.EqOn α β ↑S → degreeFlags F positive α t = degreeFlags F positive β t := by
  have hit : t.val ∈ degreeFiber (degreeBoard F) 0 (t.val 0) :=
    mem_degreeFiber.mpr ⟨t.property, rfl⟩
  rcases degree_fiber_support (E ∅ F) 0 (t.val 0) with empty | ⟨i,a,scope⟩
  · change t.val ∈ degreeFiber (BF (width v len) (count ∅ F) (E ∅ F)) 0 (t.val 0) at hit
    rw [empty] at hit
    exact (Finset.notMem_empty _ hit).elim
  · obtain ⟨S,g,cap,guard,agrees,valid⟩ := index_fiber_local F positive size i a
    refine ⟨S,cap,fun α β eq => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [degreeFlags, decide_eq_true_eq]
    exact scope t.val hit _ _ (agrees eq)

private theorem fiber_local (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (size : ∀ h, len h ≤ 3) (i : Fin 3) (j : Nat) :
    ∃ S : Finset (Fin v), S.card ≤ 3 ∧ ∀ α : Fin v → Bool,
      (∀ C ∈ sourceCNF F, C.image Prod.fst ⊆ S → ClauseSat α C) →
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      (degreeFiber (liftF (width v len) (count ∅ F) (E ∅ F) (indexSelection F positive α))
        i j).card = if liftedDemand F (i,j) then 1 else 0 := by
  classical
  by_cases low : j < width v len
  · let a : Fin (width v len) := ⟨j,low⟩
    obtain ⟨S,g,cap,guard,agrees,valid⟩ := index_fiber_local F positive size i a
    refine ⟨S,cap,fun α small => ?_⟩
    apply degree_vertex_exact_of_local
    · intro b label
      have same : b = a := Fin.ext label.symm
      subst b
      exact valid α (guard_holds F guard α small)
    · intro r label
      omega
  · by_cases mid : j < width v len + count ∅ F
    · let r : Fin (count ∅ F) := ⟨j-width v len,by omega⟩
      have label : j = width v len + r.val := by dsimp [r]; omega
      obtain ⟨S,g,cap,guard,agrees,valid⟩ := index_fiber_local F positive size i (E ∅ F r i)
      refine ⟨S,cap,fun α small => ?_⟩
      apply degree_vertex_exact_of_local
      · intro b eq
        exact (low (eq ▸ b.isLt)).elim
      · intro t eq
        have e : t = r := Fin.ext (by omega)
        subst t
        rw [valid α (guard_holds F guard α small)]
        split <;> omega
    · refine ⟨∅,by simp,fun α _ => ?_⟩
      apply degree_vertex_exact_of_local
      · intro a eq
        exact (low (eq ▸ a.isLt)).elim
      · intro r eq
        have := r.isLt
        omega

/-- The degree-three board gives a local Boolean substitution on every source assignment. -/
noncomputable def degreeEncoding (F : Formula v m len) (positive : ∀ h, 0 < len h)
    (size : ∀ h, len h ≤ 3) : LocalEncoding (sourceCNF F) (degreeCNF F) 3 3 := by
  classical
  choose supports bounded agrees using flags_local F positive size
  refine ⟨degreeFlags F positive,supports,bounded,?_,?_⟩
  · intro t α β agree
    exact agrees t α β agree
  · rintro C ⟨⟨i,j⟩,inFiber⟩
    obtain ⟨S,cap,exactAt⟩ := fiber_local F positive size i j
    refine ⟨S,cap,fun α localSat => ?_⟩
    have cardinal :
        ((liftedFiber F (i,j)).filter (fun t => degreeFlags F positive α t = true)).card =
        if liftedDemand F (i,j) then 1 else 0 := by
      rw [flag_count, rows_degreeFlags]
      exact exactAt α localSat
    exact (satisfies_fiber_iff _ _ _).mpr cardinal C inFiber

theorem degree_satisfiable_source (F : Formula v m len)
    (ok : PEqualNP.ProofComplexity.Satisfiable (degreeCNF F)) :
    PEqualNP.ProofComplexity.Satisfiable (sourceCNF F) := by
  classical
  obtain ⟨flags,holds⟩ := ok
  have valid : exactOnF (width v len) (count ∅ F) (menu (fun _ => false)) (rowsFor F flags) := by
    intro i j
    have known := (satisfies_cover_iff flags (liftedFiber F) (liftedDemand F)).mp holds (i,j)
    rw [flag_count] at known
    exact known
  obtain ⟨S,⟨old,_⟩,_⟩ := exactOn_exists_unique
    (width v len) (count ∅ F) (E ∅ F) _ _ (rowsFor_subset F flags) valid
  let W := fromIndex ∅ F S
  have cover : PEqualNP.SparseTriples.Covers (fun _ => false) W :=
    (old_iff ∅ F (fun _ => false) S).mp old
  let Y (i : Fin v) : Bool := decide (PEqualNP.SparseTriples.cycleTrip F (.inl i) true ∈ W)
  have solves : PEqualNP.SparseTriples.Solves ∅ F (fun _ => false) Y W := by
    refine ⟨?_,cover,?_⟩
    · intro t ht
      obtain ⟨r,_,rfl⟩ := (PEqualNP.SparseDegree.mem_fromIndex ∅ F).mp ht
      exact (enum ∅ F r).property
    · intro i
      simp [Y]
  exact ⟨Y,(source_satisfies F Y).mpr (PEqualNP.SparseTriples.solves_requires_sat solves).2⟩

private theorem source_grid_eq (K : Nat) :
    sourceCNF (GridSource.formula K) = (↑(GridSource.clauses K) : Set _) := by
  ext C
  change (∃ h, Finset.univ.image (GridSource.formula K h) = C) ↔ C ∈ GridSource.clauses K
  constructor
  · rintro ⟨h,rfl⟩
    have eq := ClauseIndex.row_eq_image (GridSource.clauses K) h
    change ClauseIndex.row (GridSource.clauses K) h = Finset.univ.image (GridSource.formula K h) at eq
    rw [← eq]
    exact ClauseIndex.row_mem (GridSource.clauses K) h
  · intro known
    obtain ⟨h,eh⟩ := (ClauseIndex.mem_family_iff _ _).mp known
    exact ⟨h,(ClauseIndex.row_eq_image (GridSource.clauses K) h).symm.trans eh⟩

/-- The Tseitin family yields degree-three exact-cover boards requiring width greater than k. -/
theorem grid_3matching_width (k : Nat) :
    let F := GridSource.formula (3*k+5)
    (degreeBoard F).card ≤ 2142 * (9*k+20)^2 ∧
    (∀ i j, (degreeFiber (degreeBoard F) i j).card ≤ 3) ∧
    ¬ PEqualNP.ProofComplexity.Satisfiable (degreeCNF F) ∧
    ∀ π : List (Clause (BoardRow F)), IsRefutation (degreeCNF F) π →
      (∀ C ∈ π, C.card ≤ k) → False := by
  dsimp only
  let K := 3*k+5
  let F := GridSource.formula K
  have side : GridSource.sideLength K = 9*k+20 := by
    simp [GridSource.sideLength,GridSource.gridParameter,K]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have rows : (degreeBoard F).card = 7 * count ∅ F :=
      BF_card (width _ _) (count ∅ F) (E ∅ F)
    have upper : count ∅ F ≤ 6 * slots (GridSource.variableCount K) (GridSource.lengths K) :=
      PEqualNP.SparseTriples.board_card ∅ F
    have vars := GridSource.variables_eq K
    have clauses := GridSource.card_le K
    have occ : occurrences (GridSource.lengths K) ≤ 3 * (GridSource.clauses K).card :=
      GridSource.occurrences_le K
    change (degreeBoard F).card ≤ _
    rw [rows, ← side]
    unfold slots at upper
    omega
  · intro i j
    exact (BF_deg (width _ _) (count ∅ F) (E ∅ F) i j).trans (by split <;> decide)
  · intro sat
    have source := degree_satisfiable_source F sat
    rw [source_grid_eq K] at source
    exact GridSource.unsat K source
  · intro π refuted width
    obtain ⟨D⟩ := GridSource.duplicator K
    have DS : DuplicatorStrategy (sourceCNF F) K := (source_grid_eq K).symm ▸ D
    let enc := degreeEncoding F (GridSource.lengths_positive K) (GridSource.width3 K)
    exact local_encoding_no_refutation enc DS (by dsimp [K]; omega) π refuted width

end PEqualNP.ResolutionCover
