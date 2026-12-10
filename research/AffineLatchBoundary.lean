import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Research.AffineLatchBoundary

open scoped BigOperators

private def bit (v : Bool) : Nat := if v then 1 else 0

def hit (v mode feed : Bool) : Bool := mode && (v && feed)

def keep (v mode feed : Bool) : Bool := mode || (v && feed)

def tick (w : Nat) (v mode feed : Bool) : Nat × Bool :=
  (w + bit (hit v mode feed), xor mode (v && feed))

theorem tick_code (w : Nat) (v mode feed : Bool) :
    2 * (tick w v mode feed).1 + bit (tick w v mode feed).2 =
      2 * w + bit mode + bit v * bit feed := by
  cases v <;> cases mode <;> cases feed <;> simp [tick, hit, bit, Nat.mul_add]

private theorem tick_flag_of_no_hit (v mode feed : Bool) (h : hit v mode feed = false) :
    xor mode (v && feed) = keep v mode feed := by
  cases v <;> cases mode <;> cases feed <;> simp_all [hit, keep]

def run (x : Nat × Bool) (rows : List (Bool × Bool)) : Nat × Bool :=
  rows.foldl (fun (w, v) (mode, feed) => tick w v mode feed) x

def scan (v : Bool) : List (Bool × Bool) → Bool
  | [] => false
  | (mode, feed) :: tail => hit v mode feed || scan (keep v mode feed) tail

theorem run_work_le (rows : List (Bool × Bool)) (x : Nat × Bool) : x.1 ≤ (run x rows).1 := by
  induction rows generalizing x with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨w, v⟩ := x
    obtain ⟨mode, feed⟩ := row
    exact le_trans (Nat.le_add_right _ _) (ih (tick w v mode feed))

theorem advance_iff_scan (rows : List (Bool × Bool)) (w : Nat) (v : Bool) :
    w < (run (w, v) rows).1 ↔ scan v rows = true := by
  induction rows generalizing w v with
  | nil => simp [run, scan]
  | cons row rows ih =>
    obtain ⟨mode, feed⟩ := row
    change w < (run (tick w v mode feed) rows).1 ↔
      (hit v mode feed || scan (keep v mode feed) rows) = true
    cases h : hit v mode feed with
    | false =>
      simpa [tick, bit, h, tick_flag_of_no_hit v mode feed h] using ih w (keep v mode feed)
    | true =>
      constructor
      · intro _
        rfl
      · intro _
        exact lt_of_lt_of_le (by simp [tick, bit, h]) (run_work_le rows (tick w v mode feed))

theorem active_then_idle_clears (v feed : Bool) :
    keep (keep v true feed) false false = false := rfl

private theorem sum_monomial_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (i : ι) (hi : i ∉ s) :
    ∑ a : ι → Bool, ∏ j ∈ s, (if a j then 1 else 0 : ZMod 2) = 0 := by
  classical
  let factor (j : ι) (b : Bool) : ZMod 2 := if j ∈ s then if b then 1 else 0 else 1
  have hfactor (a : ι → Bool) :
      ∏ j ∈ s, (if a j then 1 else 0 : ZMod 2) = ∏ j, factor j (a j) := by
    rw [← Finset.prod_subset (Finset.subset_univ s) (fun j _ h => by simp [factor, h])]
    exact Finset.prod_congr rfl (fun j hj => by simp [factor, hj])
  simp_rw [hfactor]
  calc
    _ = ∏ j, ∑ b : Bool, factor j b := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) factor)
    _ = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [factor, hi, show (2 : ZMod 2) = 0 by decide]

/-- A Boolean polynomial missing the full monomial cannot be supported at a single point. -/
theorem anfs_with_proper_monomials_cannot_spike {ι : Type*} [Fintype ι]
    (terms : Finset (Finset ι)) (coeff : Finset ι → ZMod 2)
    (proper : ∀ s ∈ terms, ∃ i : ι, i ∉ s)
    (f : (ι → Bool) → ZMod 2)
    (expansion : ∀ a, f a = ∑ s ∈ terms, coeff s * ∏ j ∈ s, (if a j then 1 else 0))
    (point : ι → Bool) (zero_off_point : ∀ a, a ≠ point → f a = 0) : f point = 0 := by
  classical
  have htotal : (∑ a, f a) = 0 := by
    simp_rw [expansion]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨i, hi⟩ := proper s hs
    rw [← Finset.mul_sum, sum_monomial_zero s i hi, mul_zero]
  have honly : (∑ a, f a) = f point := by
    apply Finset.sum_eq_single point
    · intro a _ ha
      exact zero_off_point a ha
    · simp
  exact honly.symm.trans htotal

structure DelayedState where
  work : Nat
  flag : Bool
  scratch : Bool
  deriving DecidableEq

def delayed (x : DelayedState) (mode next : Bool) : DelayedState :=
  let result := tick x.work x.flag mode x.scratch
  ⟨result.1, result.2, next⟩

def checkCell (x : DelayedState) (bad : Bool) : DelayedState :=
  delayed (delayed (delayed (delayed x false (!bad)) false (!bad)) false (!bad)) false (!bad)

def executeCell (x : DelayedState) (bad : Bool) : DelayedState :=
  delayed (delayed (delayed (delayed x true (!bad)) false (!bad)) false bad) false (!bad)

def reloadCell (x : DelayedState) (bad : Bool) : DelayedState :=
  delayed (delayed (delayed (delayed x false (!bad)) false (!bad)) false bad) true (!bad)

theorem check_cell (w : Nat) (v b q : Bool) :
    checkCell ⟨w, v, b⟩ q = ⟨w, (v && b) && !q, !q⟩ := by
  cases v <;> cases b <;> cases q <;> rfl

theorem execute_cell (w : Nat) (v b q : Bool) :
    executeCell ⟨w, v, b⟩ q = ⟨w + bit (v && b), false, !q⟩ := by
  cases v <;> cases b <;> cases q <;> rfl

theorem reload_cell (w : Nat) (v b q : Bool) :
    reloadCell ⟨w, v, b⟩ q = ⟨w, true, !q⟩ := by
  cases v <;> cases b <;> cases q <;> rfl

private theorem check_all (qs : List Bool) (x : DelayedState) :
    let y := qs.foldl checkCell x
    y.work = x.work ∧ (y.flag && y.scratch) = (x.flag && x.scratch && !(qs.any id)) := by
  induction qs generalizing x with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨w, v, b⟩ := x
    simp only [List.foldl_cons, List.any_cons, id_eq]
    rw [check_cell]
    obtain ⟨hw, hf⟩ := ih ⟨w, (v && b) && !q, !q⟩
    refine ⟨hw, hf.trans ?_⟩
    cases v <;> cases b <;> cases q <;> cases qs.any id <;> rfl

private theorem execute_all_false (qs : List Bool) (w : Nat) (b : Bool) :
    let y := qs.foldl executeCell ⟨w, false, b⟩
    y.work = w ∧ y.flag = false := by
  induction qs generalizing b with
  | nil => simp
  | cons q qs ih => simpa [execute_cell, bit] using ih (!q)

private theorem reload_work (qs : List Bool) (x : DelayedState) :
    (qs.foldl reloadCell x).work = x.work := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨w, v, b⟩ := x
    simpa [reload_cell] using ih ⟨w, true, !q⟩

def fullScan (qs : List Bool) (x : DelayedState) : DelayedState :=
  let challenges := qs ++ [false]
  let validated := challenges.foldl checkCell (challenges.foldl checkCell x)
  let executed := challenges.foldl executeCell validated
  challenges.foldl reloadCell executed

/-- The four chronological phases count one success and restore both entering bits. -/
theorem full_scan (qs : List Bool) (w : Nat) :
    fullScan qs ⟨w, true, true⟩ = ⟨w + bit (!(qs.any id)), true, true⟩ := by
  let xs := qs ++ [false]
  let first := xs.foldl checkCell ⟨w, true, true⟩
  let checked := xs.foldl checkCell first
  let executed := xs.foldl executeCell checked
  have any_xs : xs.any id = qs.any id := by simp [xs, List.any_append]
  have hfirst := check_all xs ⟨w, true, true⟩
  have hchecked := check_all xs first
  change first.work = w ∧ (first.flag && first.scratch) = _ at hfirst
  change checked.work = first.work ∧ (checked.flag && checked.scratch) = _ at hchecked
  have hwork : checked.work = w := hchecked.1.trans hfirst.1
  have hbit : (checked.flag && checked.scratch) = !(qs.any id) := by
    rw [hchecked.2, hfirst.2, any_xs]
    cases qs.any id <;> rfl
  have hx : ∃ q tail, xs = q :: tail := by
    cases qs <;> simp [xs]
  obtain ⟨q, tail, ht⟩ := hx
  have he : executed.work = w + bit (!(qs.any id)) := by
    change (xs.foldl executeCell checked).work = _
    rw [ht, List.foldl_cons]
    obtain ⟨wc, vc, bc⟩ := checked
    rw [execute_cell, (execute_all_false tail _ _).1]
    change wc = w at hwork
    change (vc && bc) = _ at hbit
    rw [hwork, hbit]
  change (qs ++ [false]).foldl reloadCell executed = _
  rw [List.foldl_append]
  generalize hlast : qs.foldl reloadCell executed = last
  have hlast_work := (reload_work qs executed).symm
  rw [hlast, he] at hlast_work
  obtain ⟨we, ve, be⟩ := last
  change w + bit (!(qs.any id)) = we at hlast_work
  simp [reload_cell, ← hlast_work]

#print axioms advance_iff_scan
#print axioms anfs_with_proper_monomials_cannot_spike
#print axioms full_scan

end PEqualNP.Research.AffineLatchBoundary
