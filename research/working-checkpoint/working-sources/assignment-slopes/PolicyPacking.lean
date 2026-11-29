import MaxPolicies

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval)

variable {I V : Type} {s : ℕ}

theorem policy_count (C : Circuit V s) : Fintype.card (MaxPolicy C) = 2 ^ C.nonlinearGates.card := by
  simp only [MaxPolicy, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Choose a policy attaining the output for each input. The choices are
injective if distinct inputs in the family cannot share an attaining policy. -/
theorem exists_policy_injection (C : Circuit V s) (maxOnly : MaxOnly C)
    (S : Finset I) (weights : I → V → ℝ)
    (separated : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ p : MaxPolicy C,
      policyEval C p (weights i) C.output = eval C (weights i) C.output →
      policyEval C p (weights j) C.output = eval C (weights j) C.output → False) :
    ∃ pick : ↥S → MaxPolicy C, Function.Injective pick ∧ ∀ i : ↥S,
      policyEval C (pick i) (weights i.val) C.output = eval C (weights i.val) C.output := by
  have available (i : ↥S) : ∃ p : MaxPolicy C,
      policyEval C p (weights i.val) C.output = eval C (weights i.val) C.output := by
    obtain ⟨p, exactPolicy⟩ := exists_exact_policy C maxOnly (weights i.val)
    exact ⟨p, exactPolicy C.output⟩
  choose pick fits using available
  refine ⟨pick, ?_, fits⟩
  intro i j same
  apply Subtype.ext
  by_contra different
  have fitJ := fits j
  rw [← same] at fitJ
  exact separated i.val i.property j.val j.property different (pick i) (fits i) fitJ

theorem policy_packing (C : Circuit V s) (maxOnly : MaxOnly C)
    (S : Finset I) (weights : I → V → ℝ)
    (separated : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ p : MaxPolicy C,
      policyEval C p (weights i) C.output = eval C (weights i) C.output →
      policyEval C p (weights j) C.output = eval C (weights j) C.output → False) :
    S.card ≤ 2 ^ C.nonlinearGates.card := by
  obtain ⟨pick, injective, _⟩ := exists_policy_injection C maxOnly S weights separated
  simpa only [Fintype.card_coe, policy_count] using Fintype.card_le_of_injective pick injective

/-- Each policy's attaining inputs fit in a neighborhood about any one of
them. The neighborhoods bound the size of an arbitrary finite input family. -/
theorem policy_cover_count (C : Circuit V s) (maxOnly : MaxOnly C)
    (S : Finset I) (weights : I → V → ℝ) (near : I → I → Prop) [DecidableRel near] (B : ℕ)
    (cap : ∀ i ∈ S, (S.filter (near i)).card ≤ B)
    (samePolicy : ∀ i ∈ S, ∀ j ∈ S, ∀ p : MaxPolicy C,
      policyEval C p (weights i) C.output = eval C (weights i) C.output →
      policyEval C p (weights j) C.output = eval C (weights j) C.output → near i j) :
    S.card ≤ 2 ^ C.nonlinearGates.card * B := by
  classical
  let covered (p : MaxPolicy C) := S.filter (fun i =>
    policyEval C p (weights i) C.output = eval C (weights i) C.output)
  have mem_covered {p : MaxPolicy C} {i : I} : i ∈ covered p ↔ i ∈ S ∧
      policyEval C p (weights i) C.output = eval C (weights i) C.output := Finset.mem_filter
  have cover : Finset.univ.biUnion covered = S := by
    ext i
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, _, hi⟩
      exact (mem_covered.mp hi).1
    · intro hi
      obtain ⟨p, exactPolicy⟩ := exists_exact_policy C maxOnly (weights i)
      exact ⟨p, Finset.mem_univ p, mem_covered.mpr ⟨hi, exactPolicy C.output⟩⟩
  have covered_bound (p : MaxPolicy C) : (covered p).card ≤ B := by
    by_cases present : (covered p).Nonempty
    · obtain ⟨i, hi⟩ := present
      obtain ⟨inS, fitI⟩ := mem_covered.mp hi
      have included : covered p ⊆ S.filter (near i) := by
        intro j hj
        obtain ⟨inS', fitJ⟩ := mem_covered.mp hj
        exact Finset.mem_filter.mpr ⟨inS', samePolicy i inS j inS' p fitI fitJ⟩
      exact (Finset.card_le_card included).trans (cap i inS)
    · have empty := Finset.not_nonempty_iff_eq_empty.mp present
      simp [empty]
  calc
    S.card = (Finset.univ.biUnion covered).card := congrArg Finset.card cover.symm
    _ ≤ ∑ p : MaxPolicy C, (covered p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : MaxPolicy C, B := Finset.sum_le_sum fun p _ => covered_bound p
    _ = 2 ^ C.nonlinearGates.card * B := by
      simp only [Finset.sum_const, Finset.card_univ, policy_count, nsmul_eq_mul, Nat.cast_id]

end PEqualNP.ResolutionCover.Assignment
