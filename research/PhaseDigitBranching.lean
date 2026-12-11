import Mathlib

namespace PEqualNP.Research.PhaseDigitBranching

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def children (words : Finset (List A)) (initial : List A) : Finset A := by
  classical
  exact Finset.univ.filter (fun a => ∃ suffix, initial ++ a :: suffix ∈ words)

omit [DecidableEq A] in
theorem mem_children {words : Finset (List A)} {initial : List A} {a : A} :
    a ∈ children words initial ↔ ∃ suffix, initial ++ a :: suffix ∈ words := by
  classical
  simp [children]

def tails (words : Finset (List A)) (a : A) : Finset (List A) :=
  (words.filter (fun w => w.head? = some a)).image List.tail

omit [Fintype A] in
theorem mem_tails {words : Finset (List A)} {a : A} {suffix : List A} :
    suffix ∈ tails words a ↔ a :: suffix ∈ words := by
  simp only [tails, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨w, ⟨hw, hhead⟩, htail⟩
    cases w with
    | nil => simp at hhead
    | cons b rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.tail_cons] at htail
        simpa [hhead, htail] using hw
  · intro h
    exact ⟨a :: suffix, ⟨h, rfl⟩, rfl⟩

open scoped BigOperators in
theorem card_le_pow_of_child_cap (words : Finset (List A)) (n cap : ℕ)
    (hlen : ∀ word ∈ words, word.length = n)
    (hcap : ∀ initial : List A, initial.length < n → (children words initial).card ≤ cap) :
    words.card ≤ cap ^ n := by
  classical
  induction n generalizing words with
  | zero =>
      have hsub : words ⊆ ({[]} : Finset (List A)) := by
        intro w hw
        simpa using List.length_eq_zero_iff.mp (hlen w hw)
      simpa using Finset.card_le_card hsub
  | succ n ih =>
      let first := children words []
      let fibre (a : A) := (tails words a).image (List.cons a)
      have hfirst : first.card ≤ cap := hcap [] (by simp)
      have hfibre (a : A) : (fibre a).card ≤ cap ^ n := by
        apply Finset.card_image_le.trans
        apply ih
        · intro w hw
          have hh := hlen (a :: w) (mem_tails.mp hw)
          simpa using hh
        · intro initial hp
          have hchildren : children (tails words a) initial = children words (a :: initial) := by
            ext b
            simp only [mem_children, mem_tails, List.cons_append]
          rw [hchildren]
          exact hcap (a :: initial) (by simpa using hp)
      have hsub : words ⊆ first.biUnion fibre := by
        intro w hw
        cases w with
        | nil => simpa using hlen [] hw
        | cons a rest =>
            apply Finset.mem_biUnion.mpr
            refine ⟨a, mem_children.mpr ⟨rest, hw⟩, ?_⟩
            exact Finset.mem_image.mpr ⟨rest, mem_tails.mpr hw, rfl⟩
      calc
        words.card ≤ (first.biUnion fibre).card := Finset.card_le_card hsub
        _ ≤ ∑ a ∈ first, (fibre a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ first, cap ^ n := Finset.sum_le_sum (fun a _ => hfibre a)
        _ = first.card * cap ^ n := by simp
        _ ≤ cap ^ (n + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right (cap ^ n) hfirst

theorem exists_prefix_large_children (words : Finset (List A)) (n cap : ℕ)
    (hlen : ∀ word ∈ words, word.length = n) (h : cap ^ n < words.card) :
    ∃ initial : List A, initial.length < n ∧ cap < (children words initial).card := by
  by_contra! h'
  exact (not_lt_of_ge (card_le_pow_of_child_cap words n cap hlen h')) h

theorem paddedFiveSquaredMargin : (4 / 3 : ℚ) < ((11 : ℚ) / 5 - 6 / 200 - 1) ^ 2 := by
  norm_num

#print axioms exists_prefix_large_children
#print axioms paddedFiveSquaredMargin

end PEqualNP.Research.PhaseDigitBranching
