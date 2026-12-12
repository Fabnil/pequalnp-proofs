import Mathlib

namespace PEqualNP.Research.OddFieldCubicProducts

def Preserves {I S B O : Type*} (f : S → (I → B) → O) (perm : Equiv.Perm I) : Prop :=
  ∀ x t, f x (t ∘ perm) = f x t

theorem preserves_comp {I S B O : Type*} {f : S → (I → B) → O}
    {π τ : Equiv.Perm I} (hp : Preserves f π) (ht : Preserves f τ) :
    Preserves f (π * τ) := by
  intro x t
  change f x ((t ∘ π) ∘ τ) = f x t
  rw [ht, hp]

theorem swap_equivalence {I S B O : Type*} [DecidableEq I]
    (f : S → (I → B) → O) : Equivalence (fun i j => Preserves f (Equiv.swap i j)) := by
  constructor
  · intro i x t
    simp
  · intro i j h
    rwa [Equiv.swap_comm]
  · intro i j k hij hjk
    by_cases h : i = j
    · subst j
      exact hjk
    by_cases h' : i = k
    · subst k
      intro x t
      simp
    rw [Equiv.swap_comm i k, ← Equiv.swap_mul_swap_mul_swap h h']
    exact preserves_comp (preserves_comp hjk hij) hjk

theorem repeated_columns_zero {I J : Type*} (p : ℕ) (g : Finset I)
    (columns : I → J → ZMod p) (column : J → ZMod p)
    (size : g.card = p) (equal : ∀ i ∈ g, columns i = column) :
    ∑ i ∈ g, columns i = 0 := by
  calc
    ∑ i ∈ g, columns i = ∑ _i ∈ g, column := Finset.sum_congr rfl equal
    _ = p • column := by rw [Finset.sum_const, size]
    _ = 0 := by
      ext j
      change p • column j = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem large_class_repeats {I J : Type*} [Fintype J] [DecidableEq J]
    (p : ℕ) (g : Finset I) (columns : I → J)
    (large : (p - 1) * Fintype.card J < g.card) :
    ∃ c, p ≤ (g.filter (fun i => columns i = c)).card := by
  by_contra! h
  have bound := Finset.card_le_mul_card_image_of_maps_to
    (f := columns) (s := g) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) (p - 1) (fun c _ => by specialize h c; omega)
  simp only [Finset.card_univ] at bound
  omega

theorem reduce_periodic_weight {O : Type*} (f : ℕ → O) {p limit : ℕ}
    (prime_pos : 0 < p) (period : ∀ k, k + p ≤ limit → f (k + p) = f k)
    (k : ℕ) : k ≤ limit → f k = f (k % p) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro within
    by_cases small : k < p
    · rw [Nat.mod_eq_of_lt small]
    have step : k - p + p = k := by omega
    calc
      f k = f (k - p) := by simpa only [step] using period (k - p) (by omega)
      _ = f ((k - p) % p) := ih (k - p) (by omega) (by omega)
      _ = f (k % p) := by rw [Nat.mod_eq_sub_mod (show p ≤ k by omega)]

theorem periodic_weight_fibres {O : Type*} (f : ℕ → O) {p limit : ℕ}
    (prime_pos : 0 < p) (period : ∀ k, k + p ≤ limit → f (k + p) = f k)
    {k l : ℕ} (hk : k ≤ limit) (hl : l ≤ limit) (same : k % p = l % p) :
    f k = f l := by
  rw [reduce_periodic_weight f prime_pos period k hk, reduce_periodic_weight f prime_pos period l hl,
    same]

def offsetWord {G : Type*} [AddMonoid G] : List G → List G
  | [] => [0]
  | w :: ws => offsetWord ws ++ (offsetWord ws).map (w + ·)

def run {G S : Type*} [AddMonoid G] (table : G → S → S)
    (offset : G) (weights : List G) (start : S) : S :=
  (offsetWord weights).foldl (fun state suffix => table (offset + suffix) state) start

theorem run_empty {G S : Type*} [AddMonoid G] (table : G → S → S)
    (offset : G) (start : S) : run table offset [] start = table offset start := by
  simp [run, offsetWord]

theorem run_cons {G S : Type*} [AddMonoid G] (table : G → S → S)
    (offset w : G) (weights : List G) (start : S) :
    run table offset (w :: weights) start =
      run table (offset + w) weights (run table offset weights start) := by
  simp [run, offsetWord, List.foldl_append, List.foldl_map, add_assoc]

end PEqualNP.Research.OddFieldCubicProducts

#print axioms PEqualNP.Research.OddFieldCubicProducts.swap_equivalence
#print axioms PEqualNP.Research.OddFieldCubicProducts.repeated_columns_zero
#print axioms PEqualNP.Research.OddFieldCubicProducts.large_class_repeats
#print axioms PEqualNP.Research.OddFieldCubicProducts.periodic_weight_fibres
#print axioms PEqualNP.Research.OddFieldCubicProducts.run_empty
#print axioms PEqualNP.Research.OddFieldCubicProducts.run_cons
