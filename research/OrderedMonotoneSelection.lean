import OrderedWitnessCut
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedMonotoneSelection

variable {α : Type*} {n : ℕ}

/-- A selected rank is a witness index plus one, or zero on an empty row. -/
def ValidRank (test : Fin n → Bool) (r : Fin (n + 1)) : Prop :=
  (∃ i : Fin n, r = i.succ ∧ test i = true) ∨
    (r = 0 ∧ ∀ i : Fin n, test i = false)

/-- The three properties of the clear scan used by OrderedWitnessCut. -/
structure ClearScan (test : α → Fin n → Bool) (b : α → Fin (n + 1) → Bool) : Prop where
  start : ∀ x, b x 0 = true ↔ ∃ i, test x i = true
  finish : ∀ x, b x (Fin.last n) = false
  drop : ∀ x (i : Fin n), b x i.castSucc = true → b x i.succ = false → test x i = true

def trueIndices (b : Fin (n + 1) → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b i.castSucc = true)

@[simp] theorem mem_trueIndices (b : Fin (n + 1) → Bool) (i : Fin n) :
    i ∈ trueIndices b ↔ b i.castSucc = true := by
  simp [trueIndices]

def lastTrueRank (b : Fin (n + 1) → Bool) : Fin (n + 1) :=
  if nonempty : (trueIndices b).Nonempty then ((trueIndices b).max' nonempty).succ else 0

theorem lastTrueRank_mono {b c : Fin (n + 1) → Bool} (below : b ≤ c) :
    lastTrueRank b ≤ lastTrueRank c := by
  have contained : trueIndices b ⊆ trueIndices c := by
    intro i hi
    have one := (mem_trueIndices b i).mp hi
    have le := below i.castSucc
    rw [one] at le
    exact (mem_trueIndices c i).mpr (le_antisymm (Bool.le_true _) le)
  unfold lastTrueRank
  split
  next nonempty =>
    let top := (trueIndices b).max' nonempty
    have inB : top ∈ trueIndices b := Finset.max'_mem _ _
    have inC := contained inB
    rw [dite_eq_left ⟨top, inC⟩]
    exact Fin.succ_le_succ_iff.mpr (Finset.le_max' _ _ inC)
  next => exact Fin.zero_le _

theorem lastTrueRank_valid {test : α → Fin n → Bool} {b : α → Fin (n + 1) → Bool}
    (scan : ClearScan test b) (x : α) : ValidRank (test x) (lastTrueRank (b x)) := by
  unfold lastTrueRank
  split
  next nonempty =>
    let top := (trueIndices (b x)).max' nonempty
    have inTop : top ∈ trueIndices (b x) := Finset.max'_mem _ _
    have after : b x top.succ = false := by
      by_cases h : top.val + 1 < n
      · let next : Fin n := ⟨top.val + 1, h⟩
        have same : next.castSucc = top.succ := Fin.ext rfl
        cases value : b x top.succ
        · rfl
        · have nextIn : next ∈ trueIndices (b x) := by
            rw [mem_trueIndices, same, value]
          have le : next ≤ top := Finset.le_max' _ _ nextIn
          have valLe : next.val ≤ top.val := le
          change top.val + 1 ≤ top.val at valLe
          omega
      · have same : top.succ = Fin.last n := Fin.ext (by
          have bound := top.isLt
          simp only [Fin.val_succ, Fin.val_last]
          omega)
        rw [same]
        exact scan.finish x
    exact Or.inl ⟨top, rfl, scan.drop x top ((mem_trueIndices _ _).mp inTop) after⟩
  next none =>
    refine Or.inr ⟨rfl, fun i => ?_⟩
    cases hit : test x i
    · rfl
    · let zero : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      have yes : b x 0 = true := (scan.start x).mpr ⟨i, hit⟩
      have zin : zero ∈ trueIndices (b x) := by
        rw [mem_trueIndices]
        exact yes
      exact (none ⟨zero, zin⟩).elim

def thresholds (rank : α → Fin (n + 1)) (x : α) (j : Fin (n + 1)) : Bool :=
  decide (j < rank x)

theorem thresholds_scan {test : α → Fin n → Bool} {rank : α → Fin (n + 1)}
    (valid : ∀ x, ValidRank (test x) (rank x)) : ClearScan test (thresholds rank) := by
  constructor
  · intro x
    rcases valid x with ⟨i, hi, hit⟩ | ⟨none, empty⟩
    · have hpos : (0 : Fin (n + 1)) < i.succ := by
        change 0 < i.val + 1
        omega
      simpa [thresholds, hi, hpos] using (show ∃ j, test x j = true from ⟨i, hit⟩)
    · simp [thresholds, none, empty]
  · intro x
    exact decide_eq_false fun h => not_lt_of_ge (Fin.le_last (rank x)) h
  · intro x i yes no
    have before : i.castSucc < rank x := of_decide_eq_true yes
    have after : rank x ≤ i.succ := le_of_not_gt (of_decide_eq_false no)
    have same : rank x = i.succ := Fin.ext (by
      change i.val < (rank x).val at before
      change (rank x).val ≤ i.val + 1 at after
      change (rank x).val = i.val + 1
      omega)
    rcases valid x with ⟨j, hj, hit⟩ | ⟨none, _⟩
    · have eq : j = i := Fin.succ_injective _ (hj.symm.trans same)
      simpa [eq] using hit
    · rw [none] at before
      exact (not_lt_of_ge (Fin.zero_le _) before).elim

theorem monotone_scan_iff_monotone_rank [Preorder α] (test : α → Fin n → Bool) :
    (∃ b : α → Fin (n + 1) → Bool, ClearScan test b ∧
      ∀ j, Monotone fun x => b x j) ↔
    (∃ rank : α → Fin (n + 1), Monotone rank ∧ ∀ x, ValidRank (test x) (rank x)) := by
  constructor
  · rintro ⟨b, scan, mono⟩
    refine ⟨fun x => lastTrueRank (b x), ?_, lastTrueRank_valid scan⟩
    exact fun _ _ xy => lastTrueRank_mono (fun j => mono j xy)
  · rintro ⟨rank, mono, valid⟩
    refine ⟨thresholds rank, thresholds_scan valid, fun j x y xy => ?_⟩
    apply Bool.le_iff_imp.mpr
    intro yes
    exact decide_eq_true ((of_decide_eq_true yes : j < rank x).trans_le (mono xy))

open CutWitnessSearch (Word value descend search)

/-- Pointwise larger answers cannot lower the numeric bisection result. -/
theorem descend_value_mono (zero one : Bool) {a b : Word n → Bool}
    (below : ∀ w, a w ≤ b w) : value (descend zero one a) ≤ value (descend zero one b) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    let middle : Word (k + 1) := Fin.cons one fun _ => zero
    change value (Fin.cons (a middle) (descend zero one (fun w => a (Fin.cons (a middle) w)))) ≤
      value (Fin.cons (b middle) (descend zero one (fun w => b (Fin.cons (b middle) w))))
    cases ha : a middle <;> cases hb : b middle
    · simpa [ha, hb] using ih (fun w => below (Fin.cons false w))
    · have bound := CutWitnessSearch.value_lt (descend zero one (fun w => a (Fin.cons false w)))
      simp
      omega
    · have boom := below middle
      rw [ha, hb] at boom
      exact ((show ¬ (true : Bool) ≤ false by decide) boom).elim
    · have tail := ih (fun w => below (Fin.cons true w))
      simpa [ha, hb] using tail

theorem search_value_monotone {d p : ℕ} {κ : Type} (query : (κ → Bool) → Bool)
    (wiring : κ → (Fin d ⊕ Bool) ⊕ Fin p)
    (portwise : ∀ w : Word p,
      Monotone fun x : Word d => query (Sum.elim (Sum.elim x id) w ∘ wiring)) :
    Monotone fun x => value (search query wiring x) := by
  intro x y xy
  exact descend_value_mono false true (fun w => portwise w xy)

/-! Two possible witnesses encode positive and negative certificates. -/

def separatorTests (positive negative : α → Bool) (x : α) (i : Fin 2) : Bool :=
  if i.val = 0 then !(positive x) else !(negative x)

theorem separator_column [Preorder α] {positive negative : α → Bool}
    {b : α → Fin 3 → Bool} (scan : ClearScan (separatorTests positive negative) b)
    (mono : Monotone fun x => b x 1)
    (disjoint : ∀ x, positive x = true → negative x = false) :
    Monotone (fun x => b x 1) ∧
      (∀ x, positive x = true → b x 1 = true) ∧
      (∀ x, negative x = true → b x 1 = false) := by
  refine ⟨mono, ?_, ?_⟩
  · intro x hp
    have pop : b x 0 = true := (scan.start x).mpr
      ⟨1, by simp [separatorTests, disjoint x hp]⟩
    cases value : b x 1
    · have bad := scan.drop x 0 pop value
      simp [separatorTests, hp] at bad
    · rfl
  · intro x hn
    cases value : b x 1
    · rfl
    · have bad := scan.drop x 1 value (scan.finish x)
      simp [separatorTests, hn] at bad

theorem force_at_projections [Preorder α] {β : Type*} {f : β → Bool}
    (probe : β → α) {positive negative h : α → Bool} (mono : Monotone h)
    (accept : ∀ x, positive x = true → h x = true)
    (reject : ∀ x, negative x = true → h x = false)
    (below : ∀ x, f x = true → ∃ u ≤ probe x, positive u = true)
    (above : ∀ x, f x = false → ∃ u, probe x ≤ u ∧ negative u = true) :
    ∀ x, h (probe x) = f x := by
  intro x
  cases value : f x
  · obtain ⟨u, xu, hu⟩ := above x value
    have bound := mono xu
    rw [reject u hu] at bound
    exact le_antisymm bound (Bool.false_le _)
  · obtain ⟨u, ux, hu⟩ := below x value
    have bound := mono ux
    rw [accept u hu] at bound
    exact le_antisymm (Bool.le_true _) bound

end PEqualNP.ResolutionCover.SliceComparator.OrderedMonotoneSelection
