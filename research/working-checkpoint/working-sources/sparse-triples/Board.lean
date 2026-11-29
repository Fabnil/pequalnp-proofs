import Types
import Fiber
import ClauseBase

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
