import PEqualNP.Outside.L_lib_823

namespace PEqualNP.PaddedClique.FiniteScan

open PEqualNP.Outside.L_lib_823

variable {Q : Type}

def oneHot [DecidableEq Q] (q : Q) : Q → Bool := fun p => decide (p = q)

def before {n : ℕ} (step : Q → Bool → Q) (start : Q) (x : Fin n → Bool) (i : ℕ) : Q :=
  ((List.ofFn x).take i).foldl step start

theorem before_succ {n : ℕ} (step : Q → Bool → Q) (start : Q) (x : Fin n → Bool)
    {i : ℕ} (hi : i < n) : before step start x (i + 1) = step (before step start x i) (x ⟨i, hi⟩) := by
  have inList : i < (List.ofFn x).length := by simpa using hi
  unfold before
  rw [List.take_succ_eq_append_getElem inList, List.foldl_append]
  simp

variable [DecidableEq Q]

def candidate {n : ℕ} (step : Q → Bool → Q) (input : Fin n)
    (target : Q) (source : Q × Bool) (v : Fin n ⊕ Q → Bool) : Bool :=
  if step source.1 source.2 = target then
    v (.inr source.1) && (if source.2 then v (.inl input) else !(v (.inl input)))
  else false

theorem candidate_true {n : ℕ} (step : Q → Bool → Q) (input : Fin n)
    (target : Q) (source : Q × Bool) (v : Fin n ⊕ Q → Bool) :
    candidate step input target source v = true ↔
      step source.1 source.2 = target ∧ v (.inr source.1) = true ∧ v (.inl input) = source.2 := by
  by_cases works : step source.1 source.2 = target
  · rw [candidate, ite_eq_left works]
    simp only [works, true_and]
    cases b : source.2 <;> simp [b]
  · simp [candidate, works]

private theorem cb_candidate {n : ℕ} (step : Q → Bool → Q) (input : Fin n)
    (target : Q) (source : Q × Bool) : Cb (Fin n ⊕ Q) 2 (candidate step input target source) := by
  have old := Cb.var (ι := Fin n ⊕ Q) (Sum.inr source.1)
  have bit := Cb.var (ι := Fin n ⊕ Q) (Sum.inl input)
  by_cases works : step source.1 source.2 = target
  · cases b : source.2 with
    | false =>
      refine Cb.congr (Cb.and old (Cb.not bit)) ?_
      intro v
      rw [candidate, ite_eq_left works]
      simp [b]
    | true =>
      refine Cb.congr ((Cb.and old bit).mono (show 1 ≤ 2 by decide)) ?_
      intro v
      rw [candidate, ite_eq_left works]
      simp [b]
  · refine Cb.congr ((Cb.const (ι := Fin n ⊕ Q) false).mono (show 1 ≤ 2 by decide)) ?_
    intro v
    rw [candidate, ite_eq_right works]

variable [Fintype Q]

def update {n : ℕ} (step : Q → Bool → Q) (input : Fin n) (v : Fin n ⊕ Q → Bool) (target : Q) : Bool :=
  decide (∃ source : Q × Bool, candidate step input target source v = true)

def stepCost (Q : Type) [Fintype Q] : ℕ := Fintype.card Q * (Fintype.card (Q × Bool) * 3 + 1)

theorem cmp_update {n : ℕ} (step : Q → Bool → Q) (input : Fin n) :
    Cmp (Fin n ⊕ Q) Q (stepCost Q) (update step input) := by
  apply Cmp.ofBits
  intro target
  exact Cb.bigOr (cb_candidate step input target)

theorem update_oneHot {n : ℕ} (step : Q → Bool → Q) (input : Fin n)
    (x : Fin n → Bool) (q : Q) :
    update step input (Sum.elim x (oneHot q)) = oneHot (step q (x input)) := by
  funext target
  rw [Bool.eq_iff_iff]
  simp only [update, oneHot, decide_eq_true_eq, candidate_true,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨source, b⟩, next, located, observed⟩
    change source = q at located
    change x input = b at observed
    change step source b = target at next
    rw [located, ← observed] at next
    exact next.symm
  · intro found
    exact ⟨(q, x input), found.symm, rfl, rfl⟩

/-- A finite-state bit scan supplies all prefix states as one-hot wires. Its
cost is linear in word length and quadratic in the number of states. -/
theorem cmp_prefixes (n : ℕ) (step : Q → Bool → Q) (start : Q) :
    Cmp (Fin n) (Fin (n + 1) × Q) ((n + 1) * stepCost Q)
      (fun x p => oneHot (before step start x p.1.val) p.2) := by
  let G (i : ℕ) (v : Fin n ⊕ Q → Bool) (q : Q) :=
    if h : i < n then update step ⟨i, h⟩ v q else false
  have base : Cmp (Fin n) Q (stepCost Q) (fun x => oneHot (before step start x 0)) := by
    have seed : Cmp (Fin n) Q (Fintype.card Q * 1) (fun _ q => oneHot start q) :=
      Cmp.ofBits (fun q => Cb.const (oneHot start q))
    refine Cmp.mono (Cmp.congr seed (fun x q => rfl)) ?_
    apply Nat.mul_le_mul_left
    omega
  have stage : ∀ i < n, Cmp (Fin n ⊕ Q) Q (stepCost Q) (G i) := by
    intro i hi
    simpa [G, hi] using cmp_update step ⟨i, hi⟩
  have recurrence : ∀ i < n, ∀ x : Fin n → Bool,
      oneHot (before step start x (i + 1)) = G i (Sum.elim x (oneHot (before step start x i))) := by
    intro i hi x
    rw [before_succ step start x hi]
    exact (show G i (Sum.elim x (oneHot (before step start x i))) = _ from by
      funext q
      simp only [G, hi, dite_true]
      exact congrFun (update_oneHot step ⟨i, hi⟩ x (before step start x i)) q).symm
  exact Cmp.chain n (stepCost Q) (fun i x => oneHot (before step start x i)) G base stage recurrence

end PEqualNP.PaddedClique.FiniteScan
