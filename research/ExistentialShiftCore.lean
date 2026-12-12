import Mathlib

namespace ExistentialShiftCore

def bit (b : Bool) : ℤ := if b then 1 else 0

def trace (h : ℤ) : List ℤ → List ℤ
  | [] => [h]
  | d :: w => h :: trace (h+d) w

def inBand (h : ℤ) (word : List ℤ) : Prop :=
  (trace h word).all (fun z => decide (0 ≤ z ∧ z ≤ 1)) = true

theorem band_append (a b : List ℤ) (h : ℤ) :
    inBand h (a ++ b) ↔ inBand h a ∧ inBand (h+a.sum) b := by
  induction a generalizing h with
  | nil =>
    simp only [List.nil_append, List.sum_nil, add_zero, iff_and_self]
    cases b <;> simp [inBand, trace]
    tauto
  | cons d a ih =>
    simp only [List.cons_append, inBand, trace, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq, List.sum_cons]
    have h' := ih (h+d)
    simp only [inBand, add_assoc] at h'
    rw [h']
    tauto

/-- A fixed up/down marker fits in the one-unit band exactly at its lower end. -/
theorem marker_anchor (h : ℤ) : inBand h [1, -1] ↔ h = 0 := by
  simp [inBand, trace, Bool.and_eq_true]
  omega

def rowsWord : List (List ℤ) → List ℤ
  | [] => []
  | w :: ws => w ++ [1,-1] ++ rowsWord ws

/-- When a marker follows each row, every row must return to height zero. -/
theorem rows_band (rows : List (List ℤ)) :
    inBand 0 (rowsWord rows) ↔ ∀ w ∈ rows, inBand 0 w ∧ w.sum = 0 := by
  induction rows with
  | nil => simp [rowsWord, inBand, trace]
  | cons w ws ih =>
    rw [rowsWord, band_append, band_append, marker_anchor]
    simp only [zero_add]
    rw [List.forall_mem_cons, ← ih]
    by_cases h : w.sum = 0 <;> simp [h]

def copyRow (x y z : Bool) : List ℤ := [bit x, 1-2*bit z, bit y, -1]

def exactOneRow (x y z : Bool) : List ℤ := [bit x, bit y, bit z, -1]

def sameRow (x y : Bool) : List ℤ := [bit x, -bit y]

theorem copyRow_spec (x y z : Bool) :
    inBand 0 (copyRow x y z) ∧ (copyRow x y z).sum = 0 ↔ x = y ∧ y = z := by
  unfold inBand copyRow
  cases x <;> cases y <;> cases z <;> decide

theorem exactOneRow_spec (x y z : Bool) :
    inBand 0 (exactOneRow x y z) ∧ (exactOneRow x y z).sum = 0 ↔
      bit x + bit y + bit z = 1 := by
  unfold inBand exactOneRow
  cases x <;> cases y <;> cases z <;> decide

theorem sameRow_spec (x y : Bool) : inBand 0 (sameRow x y) ∧ (sameRow x y).sum = 0 ↔ x = y := by
  unfold inBand sameRow
  cases x <;> cases y <;> decide

def clip (x : ℤ) : ℤ := min 2 (max 0 x)

def walk : List ℤ → ℤ → ℤ
  | [], x => x
  | d :: w, x => walk w (clip (x+d))

theorem walk_append (a b : List ℤ) (x : ℤ) : walk (a++b) x = walk b (walk a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons d a ih => simpa only [List.cons_append, walk] using ih (clip (x+d))

private theorem band_cons (h d : ℤ) (w : List ℤ) :
    inBand h (d :: w) ↔ (0 ≤ h ∧ h ≤ 1) ∧ inBand (h+d) w := by
  simp only [inBand, trace, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]

private theorem band_head (h : ℤ) (w : List ℤ) (fit : inBand h w) : 0 ≤ h ∧ h ≤ 1 := by
  cases w <;> simp [inBand, trace] at fit ⊢ <;> tauto

private theorem clip_fits {x : ℤ} (lo : 0 ≤ x) (hi : x ≤ 2) : clip x = x := by
  simp [clip, max_eq_right lo, min_eq_right hi]

/-- The adjacent tracks of a three-state chain stay apart exactly while
the signed height fits in the one-unit band. -/
theorem two_tracks_iff_band (w : List ℤ) (h : ℤ) (lo : 0 ≤ h) (hi : h ≤ 1)
    (unit : ∀ d ∈ w, -1 ≤ d ∧ d ≤ 1) :
    walk w h ≠ walk w (h+1) ↔ inBand h w := by
  induction w generalizing h with
  | nil => simp [walk, inBand, trace, lo, hi]
  | cons d w ih =>
    have hd := unit d (by simp)
    have later : ∀ z ∈ w, -1 ≤ z ∧ z ≤ 1 := fun z hz => unit z (by simp [hz])
    rw [band_cons, and_iff_right ⟨lo, hi⟩]
    simp only [walk]
    have hr : h+1+d = h+d+1 := by ring
    rw [hr]
    by_cases fit : 0 ≤ h+d ∧ h+d ≤ 1
    · rw [clip_fits fit.1 (by omega), clip_fits (by omega : 0 ≤ h+d+1) (by omega)]
      exact ih _ fit.1 fit.2 later
    · have same : clip (h+d) = clip (h+d+1) := by
        have endpoints : h+d = -1 ∨ h+d = 2 := by omega
        rcases endpoints with low | high
        · rw [low]
          decide
        · rw [high]
          decide
      rw [same]
      simpa using fun good => fit (band_head _ _ good)

/-- The initial up/down marker already merges the top two states. The full
three-state product has rank two exactly for words fitting the band. -/
theorem rank_two_iff_band (w : List ℤ) (unit : ∀ d ∈ w, -1 ≤ d ∧ d ≤ 1) :
    ({walk ([1,-1]++w) 0, walk ([1,-1]++w) 1, walk ([1,-1]++w) 2} : Finset ℤ).card = 2 ↔
      inBand 0 w := by
  have init0 : walk [1,-1] 0 = 0 := by decide
  have init1 : walk [1,-1] 1 = 1 := by decide
  have init2 : walk [1,-1] 2 = 1 := by decide
  simp only [walk_append, init0, init1, init2]
  rw [← two_tracks_iff_band w 0 (by decide) (by decide) unit]
  by_cases eq : walk w 0 = walk w 1 <;> simp [eq]

theorem marked_rows_rank_two (rows : List (List ℤ))
    (unit : ∀ d ∈ rowsWord rows, -1 ≤ d ∧ d ≤ 1) :
    ({walk ([1,-1]++rowsWord rows) 0, walk ([1,-1]++rowsWord rows) 1,
      walk ([1,-1]++rowsWord rows) 2} : Finset ℤ).card = 2 ↔
      ∀ w ∈ rows, inBand 0 w ∧ w.sum = 0 :=
  (rank_two_iff_band (rowsWord rows) unit).trans (rows_band rows)

inductive Row (I : Type) where
  | copy (a b c : I)
  | exactOne (a b c : I)
  | equal (a b : I)

def Row.word {I : Type} (x : I → Bool) : Row I → List ℤ
  | .copy a b c => copyRow (x a) (x b) (x c)
  | .exactOne a b c => exactOneRow (x a) (x b) (x c)
  | .equal a b => sameRow (x a) (x b)

def Row.holds {I : Type} (x : I → Bool) : Row I → Prop
  | .copy a b c => x a = x b ∧ x b = x c
  | .exactOne a b c => bit (x a) + bit (x b) + bit (x c) = 1
  | .equal a b => x a = x b

private theorem Row.band_iff {I : Type} (r : Row I) (x : I → Bool) :
    inBand 0 (r.word x) ∧ (r.word x).sum = 0 ↔ r.holds x := by
  cases r
  · exact copyRow_spec _ _ _
  · exact exactOneRow_spec _ _ _
  · exact sameRow_spec _ _

private theorem Row.unit {I : Type} (x : I → Bool) (r : Row I) :
    ∀ d ∈ r.word x, -1 ≤ d ∧ d ≤ 1 := by
  cases r <;> simp [Row.word, copyRow, exactOneRow, sameRow, bit] <;> split_ifs <;> decide

private theorem rowsWord_unit (rows : List (List ℤ))
    (unit : ∀ w ∈ rows, ∀ d ∈ w, -1 ≤ d ∧ d ≤ 1) :
    ∀ d ∈ rowsWord rows, -1 ≤ d ∧ d ≤ 1 := by
  induction rows with
  | nil => simp [rowsWord]
  | cons w rows ih =>
    intro d hd
    simp only [rowsWord, List.mem_append] at hd
    rcases hd with (hw | hm) | ht
    · exact unit w (by simp) d hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h
      · subst d
        decide
      · subst d
        decide
    · exact ih (fun v hv => unit v (by simp [hv])) d ht

def rankOnThree (w : List ℤ) : ℕ := ({walk w 0, walk w 1, walk w 2} : Finset ℤ).card

/-- The explicit unary compiler on three states has rank two exactly when
all source equality and exact-one rows hold on the raw assignment. -/
theorem row_program_rank_two {I : Type} (rows : List (Row I)) (x : I → Bool) :
    rankOnThree ([1,-1] ++ rowsWord (rows.map (Row.word x))) = 2 ↔
      ∀ r ∈ rows, r.holds x := by
  unfold rankOnThree
  rw [marked_rows_rank_two]
  · constructor
    · intro h r hr
      exact (r.band_iff x).mp (h _ (List.mem_map_of_mem hr))
    · intro h w hw
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
      exact (r.band_iff x).mpr (h _ hr)
  · apply rowsWord_unit
    intro w hw
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
    exact r.unit x

end ExistentialShiftCore

#print axioms ExistentialShiftCore.rows_band
#print axioms ExistentialShiftCore.copyRow_spec
#print axioms ExistentialShiftCore.exactOneRow_spec
#print axioms ExistentialShiftCore.sameRow_spec
#print axioms ExistentialShiftCore.rank_two_iff_band
#print axioms ExistentialShiftCore.marked_rows_rank_two
#print axioms ExistentialShiftCore.row_program_rank_two
