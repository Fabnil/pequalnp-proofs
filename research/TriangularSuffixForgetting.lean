import Mathlib

namespace PEqualNP.Research.TriangularSuffixForgetting

abbrev Word (s : ℕ) := Fin s → Bool

def agreesBefore {s : ℕ} (k : ℕ) (x y : Word s) : Prop :=
  ∀ j : Fin s, j.val < k → x j = y j

def triangular {s : ℕ} (f : Word s → Word s) : Prop :=
  ∀ (j : Fin s) (x y : Word s), agreesBefore (j.val + 1) x y → f x j = f y j

def strictFrom {s : ℕ} (k : ℕ) (f : Word s → Word s) : Prop :=
  ∀ (j : Fin s) (x y : Word s), k ≤ j.val → agreesBefore j.val x y → f x j = f y j

private theorem preserve {s k : ℕ} {f : Word s → Word s} (hf : triangular f)
    {x y : Word s} (hxy : agreesBefore k x y) : agreesBefore k (f x) (f y) := by
  intro j hj
  exact hf j x y (fun l hl => hxy l (by omega))

private theorem extend {s k e : ℕ} {f : Word s → Word s} (hf : triangular f)
    (hs : strictFrom k f) {x y : Word s} (hxy : agreesBefore (k + e) x y) :
    agreesBefore (k + e + 1) (f x) (f y) := by
  intro j hj
  by_cases h : j.val < k
  · exact hf j x y (fun l hl => hxy l (by omega))
  · exact hs j x y (by omega) (fun l hl => hxy l (by omega))

def run {s : ℕ} (letters : List (Bool × (Word s → Word s))) (x : Word s) : Word s :=
  letters.foldl (fun state letter => letter.2 state) x

theorem fold_agrees {s : ℕ} (k : ℕ) (letters : List (Bool × (Word s → Word s)))
    (h : ∀ letter ∈ letters, triangular letter.2 ∧ (letter.1 = true → strictFrom k letter.2))
    (e : ℕ) (x y : Word s) (hxy : agreesBefore (k + e) x y) :
    agreesBefore (k + e + letters.countP Prod.fst) (run letters x) (run letters y) := by
  induction letters generalizing e x y with
  | nil => simpa [run] using hxy
  | cons first rest ih =>
    have hfirst := h first (List.mem_cons_self ..)
    have hrest : ∀ letter ∈ rest,
        triangular letter.2 ∧ (letter.1 = true → strictFrom k letter.2) :=
      fun letter hm => h letter (List.mem_cons_of_mem _ hm)
    cases hf : first.1 with
    | false =>
      simpa [run, List.countP_cons, hf] using
        ih hrest e (first.2 x) (first.2 y) (preserve hfirst.1 hxy)
    | true =>
      have hnext : agreesBefore (k + (e + 1)) (first.2 x) (first.2 y) := by
        simpa [Nat.add_assoc] using extend hfirst.1 (hfirst.2 hf) hxy
      simpa [run, List.countP_cons, hf, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih hrest (e + 1) (first.2 x) (first.2 y) hnext

theorem suffix_forget {s : ℕ} (k : ℕ) (letters : List (Bool × (Word s → Word s)))
    (h : ∀ letter ∈ letters, triangular letter.2 ∧ (letter.1 = true → strictFrom k letter.2))
    (enough : s ≤ k + letters.countP Prod.fst) (x y : Word s)
    (hxy : agreesBefore k x y) : run letters x = run letters y := by
  have hagree := fold_agrees k letters h 0 x y (by simpa using hxy)
  funext j
  exact hagree j (by simpa using lt_of_lt_of_le j.isLt enough)

#print axioms fold_agrees
#print axioms suffix_forget

end PEqualNP.Research.TriangularSuffixForgetting
