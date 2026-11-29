import Types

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
