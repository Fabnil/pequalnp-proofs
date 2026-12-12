import Mathlib

namespace CheapLetterCut

abbrev Q := Fin 4
abbrev Table := Q → Q

def prepare : Table := ![1,1,2,3]
def low : Table := ![0,1,1,3]
def high : Table := ![0,2,2,3]
def commitLow : Table := ![0,0,1,3]
def commitHigh : Table := ![0,1,3,3]

def run (w : List Table) (q : Q) : Q := w.foldl (fun s f => f s) q

@[simp] theorem run_nil (q : Q) : run [] q = q := rfl

@[simp] theorem run_cons (f : Table) (w : List Table) (q : Q) :
    run (f :: w) q = run w (f q) := rfl

theorem run_append (u v : List Table) (q : Q) :
    run (u ++ v) q = run v (run u q) := by simp [run, List.foldl_append]

def checks (fail : Table) (row : List Bool) : List Table :=
  row.map fun b => if b then id else fail

theorem checks_fix (fail : Table) (q : Q) (h : fail q = q) (row : List Bool) :
    run (checks fail row) q = q := by
  induction row with
  | nil => rfl
  | cons b bs ih => cases b <;> simpa [checks, h] using ih

theorem high_checks (row : List Bool) :
    run (checks high row) 1 = (if row.all id then 1 else 2) := by
  induction row with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change run (checks high bs) (high 1) = 2
      rw [show high 1 = 2 by decide]
      exact checks_fix high 2 (by decide) bs
    · simpa [checks] using ih

theorem low_checks (row : List Bool) :
    run (checks low row) 2 = (if row.all id then 2 else 1) := by
  induction row with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change run (checks low bs) (low 2) = 1
      rw [show low 2 = 1 by decide]
      exact checks_fix low 1 (by decide) bs
    · simpa [checks] using ih

def forwardRow (row : List Bool) : List Table :=
  [low] ++ checks high row ++ [commitLow]

def reverseRow (row : List Bool) : List Table :=
  [high] ++ checks low row ++ [commitHigh]

theorem forward_row (row : List Bool) :
    run (forwardRow row) 1 = (if row.all id then 0 else 1) := by
  simp only [forwardRow, run_append, run_cons, run_nil]
  rw [show low 1 = 1 by decide, high_checks]
  split <;> decide

theorem reverse_row (row : List Bool) :
    run (reverseRow row) 1 = (if row.all id then 3 else 1) := by
  simp only [reverseRow, run_append, run_cons, run_nil]
  rw [show high 1 = 2 by decide, low_checks]
  split <;> decide

theorem forward_floor (row : List Bool) : run (forwardRow row) 0 = 0 := by
  simp only [forwardRow, run_append, run_cons, run_nil]
  rw [show low 0 = 0 by decide, checks_fix high 0 (by decide)]
  decide

theorem forward_top (row : List Bool) : run (forwardRow row) 3 = 3 := by
  simp only [forwardRow, run_append, run_cons, run_nil]
  rw [show low 3 = 3 by decide, checks_fix high 3 (by decide)]
  decide

theorem reverse_floor (row : List Bool) : run (reverseRow row) 0 = 0 := by
  simp only [reverseRow, run_append, run_cons, run_nil]
  rw [show high 0 = 0 by decide, checks_fix low 0 (by decide)]
  decide

theorem reverse_top (row : List Bool) : run (reverseRow row) 3 = 3 := by
  simp only [reverseRow, run_append, run_cons, run_nil]
  rw [show high 3 = 3 by decide, checks_fix low 3 (by decide)]
  decide

def scan (block : List Bool → List Table) : List (List Bool) → List Table
  | [] => []
  | row :: rows => block row ++ scan block rows

def accepts (rows : List (List Bool)) : Bool := rows.any fun row => row.all id

theorem scan_fix (block : List Bool → List Table) (q : Q) (h : ∀ row, run (block row) q = q)
    (rows : List (List Bool)) : run (scan block rows) q = q := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simpa [scan, run_append, h] using ih

theorem scan_has_witness (block : List Bool → List Table) (out : Q)
    (hfix : ∀ row, run (block row) out = out)
    (hrow : ∀ row, run (block row) 1 = (if row.all id then out else 1))
    (rows : List (List Bool)) :
    run (scan block rows) 1 = (if accepts rows then out else 1) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [scan, run_append, hrow, accepts, List.any_cons]
    by_cases h : r.all id = true
    · simp [h, scan_fix block out hfix]
    · have hfalse : r.all id = false := by
        cases hh : r.all id <;> simp_all
      simpa [hfalse, accepts] using ih

def frontWord (rows : List (List Bool)) : List Table := prepare :: scan forwardRow rows
def backWord (rows : List (List Bool)) : List Table := scan reverseRow rows ++ [commitLow]

theorem prefix_at_start (rows : List (List Bool)) :
    run (frontWord rows) 0 = (if accepts rows then 0 else 1) := by
  simp only [frontWord, run_cons]
  rw [show prepare 0 = 1 by decide]
  exact scan_has_witness forwardRow 0 forward_floor forward_row rows

theorem suffix_at_probe (rows : List (List Bool)) :
    run (backWord rows) 1 = (if accepts rows then 3 else 0) := by
  simp only [backWord, run_append, run_cons, run_nil,
    scan_has_witness reverseRow 3 reverse_top reverse_row rows]
  split <;> decide

theorem suffix_at_floor (rows : List (List Bool)) : run (backWord rows) 0 = 0 := by
  simp only [backWord, run_append, scan_fix reverseRow 0 reverse_floor, run_cons, run_nil]
  decide

theorem full_block_tracks (rows : List (List Bool)) :
    run (frontWord rows ++ backWord rows) 0 = 0 ∧ run (frontWord rows ++ backWord rows) 3 = 3 := by
  constructor
  · rw [run_append, prefix_at_start]
    by_cases h : accepts rows = true
    · simp [h, suffix_at_floor]
    · simp [h, suffix_at_probe]
  · simp only [run_append, frontWord, backWord, run_cons, run_nil,
      show prepare 3 = 3 by decide, scan_fix forwardRow 3 forward_top,
      scan_fix reverseRow 3 reverse_top]
    decide


def rank (f : Table) : ℕ := (Finset.univ.image f).card

theorem letter_ranks :
    rank prepare = 3 ∧ rank low = 3 ∧ rank high = 3 ∧
      rank commitLow = 3 ∧ rank commitHigh = 3 ∧ rank id = 4 := by decide

theorem front_one (rows : List (List Bool)) : run (frontWord rows) 1 = run (frontWord rows) 0 := by
  simp [frontWord, show prepare 1 = 1 by decide, show prepare 0 = 1 by decide]

theorem front_two (row : List Bool) (rows : List (List Bool)) :
    run (frontWord (row :: rows)) 2 = run (frontWord (row :: rows)) 0 := by
  simp [frontWord, forwardRow, scan, run_append,
    show prepare 2 = 2 by decide, show prepare 0 = 1 by decide,
    show low 2 = 1 by decide, show low 1 = 1 by decide]

theorem full_block_product (row : List Bool) (rows : List (List Bool)) :
    run (frontWord (row :: rows) ++ backWord (row :: rows)) = ![0,0,0,3] := by
  funext q
  fin_cases q
  · exact (full_block_tracks (row :: rows)).1
  · change run (frontWord (row :: rows) ++ backWord (row :: rows)) 1 = 0
    rw [run_append, front_one, ← run_append]
    exact (full_block_tracks (row :: rows)).1
  · change run (frontWord (row :: rows) ++ backWord (row :: rows)) 2 = 0
    rw [run_append, front_two, ← run_append]
    exact (full_block_tracks (row :: rows)).1
  · exact (full_block_tracks (row :: rows)).2

theorem full_block_rank (row : List Bool) (rows : List (List Bool)) :
    rank (run (frontWord (row :: rows) ++ backWord (row :: rows))) = 2 := by
  rw [full_block_product]
  decide

def Coherent (C : ℕ → Q → Prop) (t : ℕ) : List Table → Prop
  | [] => True
  | f :: fs => (∀ q, C t q → C (t + 1) (f q)) ∧ Coherent C (t + 1) fs

theorem coherent_split (C : ℕ → Q → Prop) (t : ℕ) (u v : List Table)
    (h : Coherent C t (u ++ v)) : Coherent C t u ∧ Coherent C (t + u.length) v := by
  induction u generalizing t with
  | nil => simpa [Coherent] using h
  | cons f fs ih =>
    have ⟨h₁,h₂⟩ := ih (t+1) h.2
    refine ⟨⟨h.1,h₁⟩, ?_⟩
    exact (by simp only [List.length_cons]; omega :
      t + 1 + fs.length = t + (f :: fs).length) ▸ h₂

theorem coherent_propagate (C : ℕ → Q → Prop) (t : ℕ) (w : List Table) (q : Q)
    (h : Coherent C t w) (inC : C t q) : C (t + w.length) (run w q) := by
  induction w generalizing t q with
  | nil => simpa using inC
  | cons f fs ih =>
    have eq : t + (f :: fs).length = t + 1 + fs.length := by
      simp only [List.length_cons]
      omega
    rw [eq, run_cons]
    exact ih (t+1) (f q) h.2 (h.1 q inC)

/-- The split probe is one exactly when no row passes all its local checks. -/
theorem forced_midpoint (rows : List (List Bool)) (C : ℕ → Q → Prop) (t : ℕ)
    (h : Coherent C t (frontWord rows ++ backWord rows)) (entry : C t 0)
    (finish : ¬ C (t + (frontWord rows).length + (backWord rows).length) 3) :
    C (t + (frontWord rows).length) 1 ↔ accepts rows = false := by
  obtain ⟨hp,hs⟩ := coherent_split C t (frontWord rows) (backWord rows) h
  cases hmark : accepts rows
  · have hit := coherent_propagate C t (frontWord rows) 0 hp entry
    simpa [prefix_at_start, hmark] using hit
  · have hnot : ¬ C (t + (frontWord rows).length) 1 := by
      intro hit
      have exit := coherent_propagate C (t + (frontWord rows).length) (backWord rows) 1 hs hit
      exact finish (by simpa [suffix_at_probe, hmark] using exit)
    simpa using hnot

end CheapLetterCut
