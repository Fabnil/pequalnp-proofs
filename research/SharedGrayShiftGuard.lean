import Mathlib

namespace PEqualNP.Research.SharedGrayShiftGuard

def pairs : ℕ → List Bool
  | 0 => []
  | n + 1 => false :: true :: pairs n

def orient (odd : Bool) (events : List Bool) : List Bool :=
  if odd then events.reverse.map Bool.not else events

theorem pairs_append (m n : ℕ) : pairs m ++ pairs n = pairs (m + n) := by
  induction m with
  | zero => simp [pairs]
  | succ m ih => simp [pairs, ih, Nat.succ_add]

theorem orient_pairs (odd : Bool) (n : ℕ) : orient odd (pairs n) = pairs n := by
  cases odd with
  | false => rfl
  | true =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change (pairs n).reverse.map Bool.not = pairs n at ih
      change (pairs (n + 1)).reverse.map Bool.not = pairs (n + 1)
      simp only [pairs, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [ih, List.append_assoc]
      exact pairs_append n 1

/-- Parities of reflected Gray order with unmarked coordinates frozen. -/
def maskedParity : List Bool → List Bool
  | [] => [false]
  | false :: rest => maskedParity rest
  | true :: rest => maskedParity rest ++ orient true (maskedParity rest)

theorem masked_empty (marks : List Bool) (h : true ∉ marks) :
    maskedParity marks = [false] := by
  induction marks with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => exact ih fun yes => h (List.mem_cons_of_mem _ yes)
    | true => exact False.elim (h List.mem_cons_self)

theorem masked_nonempty (marks : List Bool) (h : true ∈ marks) :
    ∃ n, maskedParity marks = pairs (n + 1) := by
  induction marks with
  | nil => simp at h
  | cons b rest ih =>
    cases b with
    | false => exact ih (by simpa using h)
    | true =>
      by_cases restHit : true ∈ rest
      · obtain ⟨n, hn⟩ := ih restHit
        use (n + 1) + n
        simp only [maskedParity, hn, orient_pairs, pairs_append, Nat.add_assoc]
      · use 0
        simp [maskedParity, masked_empty rest restHit, orient, pairs]

def groupedParity (marks : List Bool) (laterParities : List Bool) : List Bool :=
  laterParities.flatMap fun odd => orient odd (maskedParity marks)

/-- Exact enumeration of the first nonempty bucket makes all surrounding groups alternate. -/
theorem grouped_nonempty (marks laterParities : List Bool) (marksHit : true ∈ marks)
    (laterChoice : laterParities ≠ []) :
    ∃ n, groupedParity marks laterParities = pairs (n + 1) := by
  obtain ⟨k, hk⟩ := masked_nonempty marks marksHit
  have grouped (os : List Bool) : groupedParity marks os = pairs (os.length * (k + 1)) := by
    induction os with
    | nil => simp [groupedParity, pairs]
    | cons odd os ih =>
      change orient odd (maskedParity marks) ++ groupedParity marks os =
        pairs ((os.length + 1) * (k + 1))
      rw [hk, orient_pairs, ih, pairs_append, Nat.succ_mul, Nat.add_comm]
  rw [grouped]
  obtain ⟨o, os, rfl⟩ := List.exists_cons_of_ne_nil laterChoice
  use (os.length + 1) * k + os.length
  rw [List.length_cons, Nat.mul_succ]
  congr 1

/-- A nonempty fully enumerated bucket gives alternating Gray parities
even when surrounded by an arbitrary list of later bucket parities. -/
theorem masked_gray_groups_alternate (marks later : List Bool)
    (hit : true ∈ marks) (someGroup : later ≠ []) :
    let parity := marks.foldr (fun mark tail =>
      if mark then tail ++ tail.reverse.map Bool.not else tail) [false]
    ∃ n : ℕ, 0 < n ∧
      later.flatMap (fun odd => if odd then parity.reverse.map Bool.not else parity) =
        (List.replicate n [false, true]).flatten := by
  have masked : ∀ bs : List Bool, bs.foldr (fun mark tail =>
      if mark then tail ++ tail.reverse.map Bool.not else tail) [false] =
      maskedParity bs := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      cases b with
      | false => exact ih
      | true =>
        simp only [List.foldr_cons, ite_true, maskedParity, orient, ih]
  have repeated : ∀ n, pairs n = (List.replicate n [false, true]).flatten := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [pairs, List.replicate_succ, ih]
  dsimp only
  rw [masked]
  change ∃ n : ℕ, 0 < n ∧ groupedParity marks later = (List.replicate n [false, true]).flatten
  obtain ⟨n, eqPairs⟩ := grouped_nonempty marks later hit someGroup
  exact ⟨n + 1, Nat.succ_pos n, eqPairs.trans (repeated (n + 1))⟩

def up : Fin 4 → Fin 4 := ![1, 2, 3, 3]

def down : Fin 4 → Fin 4 := ![0, 0, 1, 2]

def step (x : Fin 4) (event : Bool) : Fin 4 := if event then up x else down x

def run (events : List Bool) (x : Fin 4) : Fin 4 := events.foldl step x

private theorem up_down_up (x : Fin 4) : up (down (up x)) = up x := by
  fin_cases x <;> decide

private theorem down_up_down (x : Fin 4) : down (up (down x)) = down x := by
  fin_cases x <;> decide

theorem run_guard (n : ℕ) (x : Fin 4) : run (true :: pairs n) x = up x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change run (true :: pairs n) (down (up x)) = up x
    rw [ih, up_down_up]

theorem run_reflected_guard (n : ℕ) (x : Fin 4) :
    run (orient true (true :: pairs n)) x = down x := by
  have reflected : orient true (true :: pairs n) = pairs n ++ [false] := by
    have swap := orient_pairs true n
    change (pairs n).reverse.map Bool.not = pairs n at swap
    simp [orient, swap]
  rw [reflected]
  clear reflected
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change run (pairs n ++ [false]) (up (down x)) = down x
    rw [ih, down_up_down]

theorem guard_runs (marks laterParities : List Bool) (marksHit : true ∈ marks)
    (laterChoice : laterParities ≠ []) (x : Fin 4) :
    let events := (groupedParity marks laterParities).drop 1
    run events x = up x ∧ run (orient true events) x = down x := by
  obtain ⟨n, hn⟩ := grouped_nonempty marks laterParities marksHit laterChoice
  simp only [hn, pairs, List.drop_succ_cons, List.drop_zero]
  exact ⟨run_guard n x, run_reflected_guard n x⟩

def block (occupied : Bool) (x : Fin 4) : Fin 4 :=
  if occupied then down (up x) else x

theorem block_fixes_anchors (occupied : Bool) : block occupied 1 = 1 ∧ block occupied 2 = 2 := by
  cases occupied <;> decide

theorem final_product_is_up (occupied : List Bool) (x : Fin 4) :
    up (occupied.foldl (fun x b => block b x) x) = up x := by
  induction occupied generalizing x with
  | nil => rfl
  | cons b rest ih =>
    rw [List.foldl_cons, ih]
    cases b
    · rfl
    · exact up_down_up x

/-- The midpoint probe is reached on occupied blocks and reaches the forbidden top on empty blocks. -/
theorem probe_forced (occupied : Bool) (label : Fin 4 → Bool)
    (reach : label (if occupied then up 1 else 1) = true)
    (forbid : ∀ s, up (if occupied then down s else s) = 3 → label s = false) :
    label 2 = occupied := by
  cases occupied with
  | false => exact forbid 2 (by decide)
  | true => exact reach

end PEqualNP.Research.SharedGrayShiftGuard

#print axioms PEqualNP.Research.SharedGrayShiftGuard.grouped_nonempty
#print axioms PEqualNP.Research.SharedGrayShiftGuard.masked_gray_groups_alternate
#print axioms PEqualNP.Research.SharedGrayShiftGuard.guard_runs
#print axioms PEqualNP.Research.SharedGrayShiftGuard.block_fixes_anchors
#print axioms PEqualNP.Research.SharedGrayShiftGuard.final_product_is_up
#print axioms PEqualNP.Research.SharedGrayShiftGuard.probe_forced
