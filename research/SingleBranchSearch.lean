import PromiseCriticalPair
import BranchSelector
import UnambiguousSearch

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {a b g p r s : ℕ}

def AgreesBefore (depth : ℕ) (q word : Fin b → Bool) : Prop :=
  ∀ j : Fin b, j.val < depth → word j = q j

instance (depth : ℕ) (q word : Fin b → Bool) : Decidable (AgreesBefore depth q word) := by
  unfold AgreesBefore
  infer_instance

def PrefixViable (V : (Fin a → Bool) → (Fin b → Bool) → Bool)
    (x : Fin a → Bool) (depth : ℕ) (q : Fin b → Bool) : Prop :=
  ∃ u, V x u = true ∧ AgreesBefore depth q u

def prefixBranch (V : (Fin a → Bool) → (Fin b → Bool) → Bool)
    (i : Fin b) (desired : Bool) : PairVerifier (a+b) :=
  fun z w =>
    let x := z ∘ Fin.castAdd b
    let q := z ∘ Fin.natAdd a
    let word := w ∘ Fin.natAdd a
    (V x word && decide (AgreesBefore i.val q word)) && decide (word i = desired)

theorem prefixBranch_exists_iff (V : (Fin a → Bool) → (Fin b → Bool) → Bool)
    (i : Fin b) (desired : Bool) (x : Fin a → Bool) (q : Fin b → Bool) :
    (∃ w, prefixBranch V i desired (Fin.addCases x q) w = true) ↔
      ∃ u, V x u = true ∧ AgreesBefore i.val q u ∧ u i = desired := by
  have head : Fin.addCases x q ∘ Fin.castAdd b = x := by funext j; simp
  have tail : Fin.addCases x q ∘ Fin.natAdd a = q := by funext j; simp
  simp only [prefixBranch, head, tail, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine ⟨fun ⟨w, ok⟩ => ⟨w ∘ Fin.natAdd a, ok⟩, ?_⟩
  rintro ⟨u, ok⟩
  let w : Fin (a+b) → Bool := Fin.addCases (fun _ : Fin a => false) u
  have out : w ∘ Fin.natAdd a = u := by funext j; simp [w]
  exact ⟨w, by simpa only [out] using ok⟩

private theorem prefixBranch_steps {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    (i : Fin b) (x : Fin a → Bool) (q : Fin b → Bool) (d : (Fin (a+b) → Bool) → Bool)
    (safe : SeparatesConflictFree (prefixBranch V i true) (prefixBranch V i false) d)
    (viable : PrefixViable V x i.val q) :
    PrefixViable V x (i.val+1) (Function.update q i (d (Fin.addCases x q))) := by
  let z : Fin (a+b) → Bool := Fin.addCases x q
  have enough (w : Fin (a+b) → Bool) (ok : prefixBranch V i (d z) z w = true) :
      PrefixViable V x (i.val+1) (Function.update q i (d z)) := by
    obtain ⟨u, accept, agrees, bit⟩ := (prefixBranch_exists_iff V i (d z) x q).mp ⟨w, ok⟩
    refine ⟨u, accept, fun j before => ?_⟩
    by_cases equal : j = i
    · subst j
      simpa using bit
    · rw [Function.update_of_ne equal]
      apply agrees
      have val_ne : j.val ≠ i.val := fun h => equal (Fin.ext h)
      omega
  obtain ⟨u, accept, agrees⟩ := viable
  by_cases succeeds : ∃ w, prefixBranch V i (d z) z w = true
  · obtain ⟨w, ok⟩ := succeeds
    exact enough w ok
  · have other : ∃ w, prefixBranch V i (u i) z w = true :=
      (prefixBranch_exists_iff V i (u i) x q).mpr ⟨u, accept, agrees, rfl⟩
    obtain ⟨w, ok⟩ := other
    have different : u i ≠ d z := by
      intro same
      exact succeeds ⟨w, by rwa [same] at ok⟩
    exfalso
    cases chosen : d z <;> cases bit : u i
    · exact different (bit.trans chosen.symm)
    · rw [bit] at ok
      have free : ConflictFree (prefixBranch V i true) (prefixBranch V i false) z :=
        fun both => succeeds (by simpa only [chosen] using both.2)
      exact Bool.noConfusion (chosen.symm.trans (safe.1 z w free ok))
    · rw [bit] at ok
      have free : ConflictFree (prefixBranch V i true) (prefixBranch V i false) z :=
        fun both => succeeds (by simpa only [chosen] using both.1)
      exact Bool.noConfusion (chosen.symm.trans (safe.2 z w free ok))
    · exact different (bit.trans chosen.symm)

/-- The selected bits keep a prefix viable all the way to a witness. -/
theorem branchSelector_succeeds_of_prefixBranch_separators
    {V : (Fin a → Bool) → (Fin b → Bool) → Bool} (d : Fin b → (Fin (a+b) → Bool) → Bool)
    (safe : ∀ i, SeparatesConflictFree (prefixBranch V i true) (prefixBranch V i false) (d i))
    (x : Fin a → Bool) (h : ∃ u, V x u = true) :
    V x (branchSelector (fun i z q => d i (Fin.addCases z q)) x) = true := by
  let D (i : Fin b) (z : Fin a → Bool) (q : Fin b → Bool) := d i (Fin.addCases z q)
  change V x (branchSelector D x) = true
  have viable (j : ℕ) (within : j ≤ b) : PrefixViable V x j (branchPrefix D x j) := by
    induction j with
    | zero =>
      obtain ⟨u, accept⟩ := h
      exact ⟨u, accept, fun j before => (Nat.not_lt_zero j.val before).elim⟩
    | succ j ih =>
      let i : Fin b := ⟨j, by omega⟩
      rw [show j+1 = i.val+1 from rfl, branchPrefix_succ]
      exact prefixBranch_steps i x _ (d i) (safe i) (ih (by omega))
  obtain ⟨u, accept, agrees⟩ := viable b le_rfl
  have final : u = branchSelector D x := funext (fun j => agrees j j.isLt)
  simpa only [final] using accept

/-- For each fixed prefix length, the promise leaves both-viable branches
free. One circuit per position chooses a viable branch at every prefix. -/
theorem selector_of_prefixBranch_separators {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    {k : ℕ} (d : Fin b → (Fin (a+b) → Bool) → Bool)
    (safe : ∀ i, SeparatesConflictFree (prefixBranch V i true) (prefixBranch V i false) (d i))
    (fit : ∀ i, Cb (Fin (a+b)) k (d i)) :
    ∃ f : (Fin a → Bool) → Fin b → Bool,
      Cmp (Fin a) (Fin b) (1+b*k) f ∧
      ∀ x, (∃ u, V x u = true) → V x (f x) = true := by
  let D (i : Fin b) (x : Fin a → Bool) (q : Fin b → Bool) := d i (Fin.addCases x q)
  let select : Fin (a+b) → Fin a ⊕ Fin b := Fin.addCases Sum.inl Sum.inr
  have used (i : Fin b) :
      Cb (Fin a ⊕ Fin b) k (fun z => D i (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
    apply Cb.congr (Cmp.sel select (fit i))
    intro z
    congr 1
    funext j
    exact Fin.addCases (motive := fun j => z (select j) =
      Fin.addCases (z ∘ Sum.inl) (z ∘ Sum.inr) j) (fun _ => by simp [select])
      (fun _ => by simp [select]) j
  exact ⟨branchSelector D, cmp_branchSelector D used,
    branchSelector_succeeds_of_prefixBranch_separators d safe⟩

/-- A bounded-NOT completion for each position gives an ordinary selector
even when a solvable input has multiple witnesses. -/
theorem selector_of_prefixBranch_completions {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    (positive : 0 < a+b) (shape : 6*(a+b)+p+1 = 2*2^r)
    (fits : ∀ i : Fin b, ∃ f, CheckpointCompletion p (prefixBranch V i true)
      (prefixBranch V i false) f ∧ NegationComputes s r f) :
    ∃ f : (Fin a → Bool) → Fin b → Bool,
      Cmp (Fin a) (Fin b) (1+b*fixedPivotSeparatorBudget (a+b) r s) f ∧
      ∀ x, (∃ u, V x u = true) → V x (f x) = true := by
  have each (i : Fin b) : ∃ d,
      SeparatesConflictFree (prefixBranch V i true) (prefixBranch V i false) d ∧
      Cb (Fin (a+b)) (fixedPivotSeparatorBudget (a+b) r s) d := by
    obtain ⟨f, complete, fit⟩ := fits i
    exact fixedPivot_of_checkpoint_completion positive shape complete fit
  choose d safe fit using each
  exact selector_of_prefixBranch_separators d safe fit

theorem cb_hasWitness_of_prefixBranch_completions {V : (Fin a → Bool) → (Fin b → Bool) → Bool}
    (positive : 0 < a+b) (shape : 6*(a+b)+p+1 = 2*2^r) (check : ChecksWitness g V)
    (fits : ∀ i : Fin b, ∃ f, CheckpointCompletion p (prefixBranch V i true)
      (prefixBranch V i false) f ∧ NegationComputes s r f) :
    Cb (Fin a) (1+b*fixedPivotSeparatorBudget (a+b) r s+g)
      (fun x => decide (∃ u, V x u = true)) := by
  obtain ⟨f, fit, correct⟩ := selector_of_prefixBranch_completions positive shape fits
  apply Cb.congr (Cb.comp fit.keep check)
  intro x
  change V x (f x) = decide (∃ u, V x u = true)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ⟨fun accept => ⟨f x, accept⟩, correct x⟩

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
