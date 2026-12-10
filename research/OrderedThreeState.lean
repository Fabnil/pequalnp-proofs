import Std

namespace PEqualNP.Research.OrderedThreeState

def Ordered (f : Fin 3 → Fin 3) : Prop :=
  ∀ i j, i ≤ j → f i ≤ f j

/-- A map with three distinct outputs on a three-point chain is identity. -/
theorem full_rank_eq_identity (f : Fin 3 → Fin 3) (ordered : Ordered f)
    (distinct01 : f 0 ≠ f 1) (distinct12 : f 1 ≠ f 2) :
    ∀ i, f i = i := by
  have order01 := ordered 0 1 (by decide)
  have order12 := ordered 1 2 (by decide)
  have zero : f 0 = 0 := by omega
  have one : f 1 = 1 := by omega
  have two : f 2 = 2 := by omega
  intro i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases choices with rfl | rfl | rfl
  · exact zero
  · exact one
  · exact two

/-- Two values already surviving the first rank-two letter occupy exactly its
two-point image. The second letter merges them precisely when it collapses
that image. The disjunction also accounts for a merger at the first letter. -/
theorem two_output_merge_iff {α β γ : Type} (f : α → β) (g : β → γ)
    (lower upper : β)
    (image : ∀ x, f x = lower ∨ f x = upper) (p q : α) :
    g (f p) = g (f q) ↔ f p = f q ∨ g lower = g upper := by
  constructor
  · intro collapse
    rcases image p with hp | hp <;> rcases image q with hq | hq
    · exact Or.inl (hp.trans hq.symm)
    · exact Or.inr (by simpa only [hp, hq] using collapse)
    · exact Or.inr (by simpa only [hp, hq] using collapse.symm)
    · exact Or.inl (hp.trans hq.symm)
  · intro causes
    rcases causes with same | collapse
    · exact congrArg g same
    · rcases image p with hp | hp <;> rcases image q with hq | hq
      · rw [hp, hq]
      · simpa only [hp, hq] using collapse
      · simpa only [hp, hq] using collapse.symm
      · rw [hp, hq]

/-- When the two-point image survives, its lower and upper ordinals remain in
that order. -/
theorem preserves_two_ordinals (g : Fin 3 → Fin 3) (ordered : Ordered g)
    (lower upper : Fin 3) (before : lower < upper)
    (survives : g lower ≠ g upper) :
    g lower < g upper := by
  have h := ordered lower upper (by omega)
  omega

theorem product_identity_iff (letters : List (Fin 3 → Fin 3))
    (ordered : ∀ f ∈ letters, Ordered f) :
    (∀ i, letters.foldl (fun j f => f j) i = i) ↔
      ∀ f ∈ letters, ∀ i, f i = i := by
  induction letters with
  | nil => simp
  | cons head tail ih =>
    have head_ordered := ordered head (by simp)
    have tail_ordered : ∀ f ∈ tail, Ordered f := by
      intro f mem
      exact ordered f (List.mem_cons_of_mem _ mem)
    constructor
    · intro product_id
      change (∀ i, tail.foldl (fun j f => f j) (head i) = i) at product_id
      have separate (i j : Fin 3) (distinct : i ≠ j) : head i ≠ head j := by
        intro same
        apply distinct
        calc
          i = tail.foldl (fun j f => f j) (head i) := (product_id i).symm
          _ = tail.foldl (fun j f => f j) (head j) := by rw [same]
          _ = j := product_id j
      have head_id := full_rank_eq_identity head head_ordered
        (separate 0 1 (by decide)) (separate 1 2 (by decide))
      have tail_id : ∀ i, tail.foldl (fun j f => f j) i = i := by
        intro i
        simpa only [head_id] using product_id i
      intro f mem i
      rcases List.mem_cons.mp mem with same | later
      · subst f
        exact head_id i
      · exact (ih tail_ordered).mp tail_id f later i
    · intro individual i
      have tail_id := (ih tail_ordered).mpr fun f mem => individual f (List.mem_cons_of_mem _ mem)
      change tail.foldl (fun j f => f j) (head i) = i
      rw [individual head (by simp) i]
      exact tail_id i

#print axioms full_rank_eq_identity
#print axioms two_output_merge_iff
#print axioms preserves_two_ordinals
#print axioms product_identity_iff

end PEqualNP.Research.OrderedThreeState
