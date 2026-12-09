import Mathlib

namespace PEqualNP.Research.OrderedCompactMask

open Finset
open scoped BigOperators

variable {Seed Cell : Type*} [DecidableEq Cell]

/-- The mass on outputs with at least `t` marks is bounded by the number of
seeds times the upper bound on one `t`-mark event. -/
theorem heavy_mass_le (pool : Finset Seed) (sample : Seed → Finset Cell)
    (mass : Seed → ℝ) (p : ℝ) (t : ℕ) (p_nonneg : 0 ≤ p)
    (mass_nonneg : ∀ s ∈ pool, 0 ≤ mass s)
    (moment : ∀ I : Finset Cell, I.card = t →
      (∑ s ∈ pool.filter (fun s => I ⊆ sample s), mass s) ≤ p ^ t) :
    (∑ s ∈ pool.filter (fun s => t ≤ (sample s).card), mass s) ≤
      (pool.card : ℝ) * p ^ t := by
  classical
  let heavy := pool.filter (fun s => t ≤ (sample s).card)
  have one_bound (s : Seed) (hs : s ∈ heavy) : mass s ≤ p ^ t := by
    obtain ⟨hpool, hsize⟩ := mem_filter.mp hs
    obtain ⟨I, hI, hIcard⟩ := exists_subset_card_eq hsize
    let event := pool.filter (fun s => I ⊆ sample s)
    have hs_event : s ∈ event := mem_filter.mpr ⟨hpool, hI⟩
    calc
      mass s ≤ ∑ u ∈ event, mass u :=
        single_le_sum (fun u hu => mass_nonneg u (mem_filter.mp hu).1) hs_event
      _ ≤ p ^ t := moment I hIcard
  change (∑ s ∈ heavy, mass s) ≤ _
  calc
    _ ≤ ∑ _s ∈ heavy, p ^ t := sum_le_sum one_bound
    _ = (heavy.card : ℝ) * p ^ t := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_filter_le pool (fun s => t ≤ (sample s).card))
      (pow_nonneg p_nonneg _)

/-- The marked-path union bound, with one candidate per pool element,
cannot be small on a finite moment sampler whose outputs are all heavy. -/
theorem prefix_budget_ge_one (pool : Finset Seed) (sample : Seed → Finset Cell)
    (mass : Seed → ℝ) (p r : ℝ) (t : ℕ) (p_nonneg : 0 ≤ p) (r_one : 1 ≤ r)
    (mass_nonneg : ∀ s ∈ pool, 0 ≤ mass s) (total_mass : ∑ s ∈ pool, mass s = 1)
    (heavy : ∀ s ∈ pool, t ≤ (sample s).card)
    (moment : ∀ I : Finset Cell, I.card = t →
      (∑ s ∈ pool.filter (fun s => I ⊆ sample s), mass s) ≤ p ^ t) :
    1 ≤ (pool.card : ℝ) * (2 * r * p) ^ t := by
  classical
  have hfilter : pool.filter (fun s => t ≤ (sample s).card) = pool :=
    filter_true_of_mem heavy
  have cost := heavy_mass_le pool sample mass p t p_nonneg mass_nonneg moment
  rw [hfilter, total_mass] at cost
  calc
    _ ≤ (pool.card : ℝ) * p ^ t := cost
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ p_nonneg
      simpa using mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 2 * r) p_nonneg

section HornCounterexample

open Polynomial

variable {Bin Row F : Type*} [Field F]

/-- The Horn implications of the construction, indexed by a polynomial and a bin. -/
def HornValid (k : ℕ) (point : Bin ↪ F) (row : Bin → Row)
    (anchor : Row → Fin k ↪ Bin) (marked : Bin → F → Prop) : Prop :=
  ∀ f : F[X], f.natDegree < k → ∀ b : Bin,
    (∀ j, marked ((anchor (row b)) j) (f.eval (point ((anchor (row b)) j)))) →
      marked b (f.eval (point b))

/-- Each polynomial sample satisfies every guarded implication. -/
theorem sample_satisfies_horn {k : ℕ} (point : Bin ↪ F) (row : Bin → Row)
    (anchor : Row → Fin k ↪ Bin) (g : F[X]) (small : g.natDegree < k) :
    HornValid k point row anchor (fun b u => u = g.eval (point b)) := by
  intro f hf b agrees
  have equal : f = g := eq_of_natDegree_lt_card_of_eval_eq f g
    (point.injective.comp (anchor (row b)).injective) agrees (by simpa [max_lt_iff] using ⟨hf, small⟩)
  rw [equal]

/-- Deletions confined to one row cannot remove any sample mark while
preserving these Horn clauses. -/
theorem keep_mark_of_outside_rows {k : ℕ} (point : Bin ↪ F) (row : Bin → Row)
    (anchor : Row → Fin k ↪ Bin) (outside : ∀ i j, row (anchor i j) ≠ i)
    (g : F[X]) (small : g.natDegree < k) (b : Bin) (marked : Bin → F → Prop)
    (valid : HornValid k point row anchor marked)
    (unchanged : ∀ a, row a ≠ row b → marked a (g.eval (point a))) :
    marked b (g.eval (point b)) :=
  valid g small b (fun j => unchanged (anchor (row b) j) (outside (row b) j))

end HornCounterexample

end PEqualNP.Research.OrderedCompactMask

#print axioms PEqualNP.Research.OrderedCompactMask.heavy_mass_le
#print axioms PEqualNP.Research.OrderedCompactMask.prefix_budget_ge_one
#print axioms PEqualNP.Research.OrderedCompactMask.sample_satisfies_horn
#print axioms PEqualNP.Research.OrderedCompactMask.keep_mark_of_outside_rows
