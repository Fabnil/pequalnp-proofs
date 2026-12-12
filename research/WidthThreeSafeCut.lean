import Mathlib

namespace WidthThreeSafeCut

abbrev Q := Fin 3
abbrev S := Fin 4

def sizeUpdate (f : Q → Q) (k : S) : S :=
  let A := Finset.univ.filter (fun q => (f q).val < k.val)
  ⟨A.card, by
    have bound : A.card ≤ (Finset.univ : Finset Q).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact Nat.lt_succ_of_le (by simpa using bound)⟩

private theorem table_eq (f : Q → Q) : ![f 0, f 1, f 2] = f := by
  funext q
  fin_cases q <;> rfl

private theorem tables (a b c : Q) (k : S) (q : Q) (ab : a ≤ b) (bc : b ≤ c) :
    let f : Q → Q := ![a, b, c]
    ((f q).val < k.val ↔ q.val < (sizeUpdate f k).val) ∧
    (sizeUpdate f k = 0 ↔ ¬ a.val < k.val) ∧
    (2 ≤ (sizeUpdate f k).val ↔ b.val < k.val) ∧
    (sizeUpdate f k = 3 ↔ c.val < k.val) := by
  revert a b c k q
  decide

/-- Only the first, middle and last table entries are needed respectively
for the lower exit, live update and upper exit. -/
theorem segment_update (f : Q → Q) (mono : Monotone f) (k : S) (q : Q) :
    ((f q).val < k.val ↔ q.val < (sizeUpdate f k).val) ∧
    (sizeUpdate f k = 0 ↔ ¬ (f 0).val < k.val) ∧
    (2 ≤ (sizeUpdate f k).val ↔ (f 1).val < k.val) ∧
    (sizeUpdate f k = 3 ↔ (f 2).val < k.val) := by
  have h := tables (f 0) (f 1) (f 2) k q (mono (by decide)) (mono (by decide))
  simpa only [table_eq] using h

/-- The two interior segment sizes determine the whole ordered table. -/
theorem sizes_identify (f g : Q → Q) (mf : Monotone f) (mg : Monotone g)
    (one : sizeUpdate f 1 = sizeUpdate g 1)
    (two : sizeUpdate f 2 = sizeUpdate g 2) : f = g := by
  funext q
  have finThree :
      ∀ a b : Q, ((a.val < 1 ↔ b.val < 1) ∧ (a.val < 2 ↔ b.val < 2)) → a = b := by decide
  apply finThree
  constructor
  · exact (segment_update f mf 1 q).1.trans
      (one ▸ (segment_update g mg 1 q).1.symm)
  · exact (segment_update f mf 2 q).1.trans
      (two ▸ (segment_update g mg 2 q).1.symm)

abbrev inAllowed (inside : Bool) (a b : S) (q : Q) : Prop :=
  if inside then a.val ≤ q.val ∧ q.val < b.val else ¬(a.val ≤ q.val ∧ q.val < b.val)

abbrev live (k : S) : Prop := k = 1 ∨ k = 2

/-- After leaving the sole all-live ordered pair, the preimage is already all
states, or one endpoint has become permanent. -/
theorem classify_safe_exit (inside : Bool) (a b : S) (ordered : a ≤ b)
    (nonempty : ∃ q, inAllowed inside a b q) (exited : (a, b) ≠ (1, 2)) :
    (∀ q, inAllowed inside a b q) ∨ (a = 0 ∧ live b) ∨ (b = 3 ∧ live a) := by
  revert inside a b
  decide

def sideA (left : Bool) (k : S) : S := if left then 0 else k
def sideB (left : Bool) (k : S) : S := if left then k else 3
def success (inside left : Bool) : S := if inside = left then 3 else 0
def impossible (inside left : Bool) : S := if inside = left then 0 else 3

theorem side_extremes (inside left : Bool) (k : S) :
    ((∃ q, inAllowed inside (sideA left k) (sideB left k) q) ↔
      k ≠ impossible inside left) ∧
    (k = success inside left → ∀ q, inAllowed inside (sideA left k) (sideB left k) q) := by
  revert inside left k
  decide

def clampLive (k : S) : S := if k.val ≤ 1 then 1 else 2

theorem clamp_mono : Monotone clampLive := by
  change ∀ a b : S, a ≤ b → clampLive a ≤ clampLive b
  decide

theorem extremes_or_live (inside left : Bool) (k : S) :
    k = success inside left ∨ k = impossible inside left ∨ clampLive k = k := by
  revert inside left k
  decide

def run : List (S → S) → S → S
  | [], a => a
  | f :: w, a => run w (f a)

theorem run_fixed (w : List (S → S)) (a : S) (h : ∀ f ∈ w, f a = a) :
    run w a = a := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    change run w (f a) = a
    rw [h f (by simp)]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))

def hits (yes : S) : List (S → S) → S → Prop
  | [], _ => False
  | f :: w, s => f s = yes ∨ hits yes w (clampLive (f s))

/-- If the forbidden absorbing extreme never occurs, the final predicate is
the OR of success hits and the final test on the clamped two-state run. -/
theorem clamped_or_hits (w : List (S → S)) (s : S) (inside left : Bool)
    (probe : Q)
    (fixed : ∀ f ∈ w, f 0 = 0 ∧ f 3 = 3)
    (safe : run w s ≠ impossible inside left) :
    let good := fun k => inAllowed inside (sideA left k) (sideB left k) probe
    good (run w s) ↔
      hits (success inside left) w s ∨ good (run (w.map (fun f => clampLive ∘ f)) s) := by
  intro good
  induction w generalizing s with
  | nil => simp [run, hits]
  | cons f w ih =>
    have rest : ∀ g ∈ w, g 0 = 0 ∧ g 3 = 3 :=
      fun g hg => fixed g (List.mem_cons_of_mem _ hg)
    have fixExtreme (e : S) (he : e = 0 ∨ e = 3) : ∀ g ∈ w, g e = e := by
      intro g hg
      rcases he with rfl | rfl
      · exact (rest g hg).1
      · exact (rest g hg).2
    change good (run w (f s)) ↔
      (f s = success inside left ∨ hits (success inside left) w (clampLive (f s))) ∨
      good (run (w.map (fun g => clampLive ∘ g)) (clampLive (f s)))
    by_cases hy : f s = success inside left
    · have ends : run w (f s) = success inside left := by
        rw [hy]
        apply run_fixed
        exact fixExtreme _ (by unfold success; split <;> simp)
      have ok := (side_extremes inside left (run w (f s))).2 ends probe
      exact iff_of_true ok (Or.inl (Or.inl hy))
    · rcases extremes_or_live inside left (f s) with yes | hn | hm
      · exact False.elim (hy yes)
      · have ends : run w (f s) = impossible inside left := by
          rw [hn]
          apply run_fixed
          exact fixExtreme _ (by unfold impossible; split <;> simp)
        exact False.elim (safe ends)
      · rw [hm]
        simpa only [hy, false_or] using ih (f s) rest safe

end WidthThreeSafeCut

#print axioms WidthThreeSafeCut.sizes_identify
#print axioms WidthThreeSafeCut.classify_safe_exit
#print axioms WidthThreeSafeCut.clamped_or_hits
