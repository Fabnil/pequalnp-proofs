import SparseBase

namespace PEqualNP.SparseDegree

open PEqualNP.Outside.L_meta_61135.Compiler

variable {v m : Nat} {β : Type*} [DecidableEq β]

def suffixSignal (key : Fin m → β) (p : Fin m → Sig v) (r : Fin m) : Sig v :=
  fun X => decide (∃ s : Fin m, r ≤ s ∧ key s = key r ∧ p s X = true)

theorem suffix_true (key : Fin m → β) (p : Fin m → Sig v) (r : Fin m) (X : Fin v → Bool) :
    suffixSignal key p r X = true ↔ ∃ s : Fin m, r ≤ s ∧ key s = key r ∧ p s X = true := by
  simp only [suffixSignal, decide_eq_true_eq]

private theorem firstLater (key : Fin m → β) (r : Fin m)
    (existsLater : ∃ s : Fin m, r < s ∧ key s = key r) :
    ∃ q : Fin m, r < q ∧ key q = key r ∧
      ∀ s : Fin m, r < s → key s = key r → q ≤ s := by
  let later := Finset.univ.filter fun s : Fin m => r < s ∧ key s = key r
  have mem (s : Fin m) : s ∈ later ↔ r < s ∧ key s = key r := by simp [later]
  obtain ⟨s, hs⟩ := existsLater
  have nonempty : later.Nonempty := ⟨s, (mem s).mpr hs⟩
  let q := later.min' nonempty
  have hq := (mem q).mp (Finset.min'_mem later nonempty)
  exact ⟨q, hq.1, hq.2, fun t ht same => Finset.min'_le later t ((mem t).mpr ⟨ht, same⟩)⟩

theorem suffix_next (key : Fin m → β) (p : Fin m → Sig v) {r q : Fin m}
    (later : r < q) (same : key q = key r)
    (first : ∀ s : Fin m, r < s → key s = key r → q ≤ s) :
    suffixSignal key p r = bor (p r) (suffixSignal key p q) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [bor, Bool.or_eq_true, suffix_true]
  constructor
  · rintro ⟨s, hrs, sameClass, hs⟩
    rcases lt_or_eq_of_le hrs with before | rfl
    · exact Or.inr ⟨s, first s before sameClass, sameClass.trans same.symm, hs⟩
    · exact Or.inl hs
  · rintro (here | ⟨s, hrs, sameClass, hs⟩)
    · exact ⟨r, le_rfl, rfl, here⟩
    · exact ⟨s, later.le.trans hrs, sameClass.trans same, hs⟩

theorem suffix_last (key : Fin m → β) (p : Fin m → Sig v) (r : Fin m)
    (last : ¬ ∃ s : Fin m, r < s ∧ key s = key r) : suffixSignal key p r = p r := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [suffix_true]
  constructor
  · rintro ⟨s, hrs, same, hs⟩
    rcases lt_or_eq_of_le hrs with before | rfl
    · exact (last ⟨s, before, same⟩).elim
    · exact hs
  · intro here
    exact ⟨r, le_rfl, rfl, here⟩

private theorem one_suffix (key : Fin m → β) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) (r : Fin m)
    (rest : ∀ q, r < q → suffixSignal key p q ∈ A) :
    Build A {suffixSignal key p r} 1 := by
  by_cases existsLater : ∃ s : Fin m, r < s ∧ key s = key r
  · obtain ⟨q, later, same, first⟩ := firstLater key r existsLater
    rw [suffix_next key p later same first]
    exact orG (hp r) (rest q later)
  · rw [suffix_last key p r existsLater]
    have same : bor (p r) (fun _ => false) = p r := by
      funext X
      exact Bool.or_false _
    rw [← same]
    exact orG (hp r) hfalse

private def suffixRange (key : Fin m → β) (p : Fin m → Sig v) (n : Nat) : Set (Sig v) :=
  {u | ∃ r : Fin m, n ≤ r.val ∧ u = suffixSignal key p r}

theorem suffixes (key : Fin m → β) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A (Set.range (suffixSignal key p)) m := by
  have descend : ∀ k ≤ m, Build A (suffixRange key p (m-k)) k := by
    intro k
    induction k with
    | zero =>
      intro _
      apply idle
      rintro _ ⟨r, hr, _⟩
      have bound := r.isLt
      omega
    | succ k ih =>
      intro bound
      let r : Fin m := ⟨m-(k+1), by omega⟩
      have done := ih (by omega)
      have current : Build (A ∪ suffixRange key p (m-k)) {suffixSignal key p r} 1 := by
        apply one_suffix key p (fun q => Or.inl (hp q)) (Or.inl hfalse) r
        intro q later
        have hv : r.val < q.val := later
        exact Or.inr ⟨q, by dsimp [r] at hv; omega, rfl⟩
      refine relax (seq done current) le_rfl ?_ le_rfl
      rintro _ ⟨q,hq,rfl⟩
      by_cases done : m-k ≤ q.val
      · exact Or.inl ⟨q,done,rfl⟩
      · have same : q = r := Fin.ext (by dsimp [r]; omega)
        exact Or.inr (congrArg (suffixSignal key p) same)
  refine relax (descend m le_rfl) le_rfl ?_ le_rfl
  rintro _ ⟨r,rfl⟩
  exact ⟨r, by omega, rfl⟩

theorem suffixes_with_negations (key : Fin m → β) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A (Set.range (suffixSignal key p) ∪ Set.range (fun r => bnt (suffixSignal key p r))) (2*m) := by
  have positive := suffixes key p hp hfalse
  have negative := finG (A := A ∪ Set.range (suffixSignal key p))
    (fun r => bnt (suffixSignal key p r)) 1
    (fun r => notG (Or.inr ⟨r,rfl⟩))
  exact relax (seq positive negative) le_rfl le_rfl (by omega)

end PEqualNP.SparseDegree
