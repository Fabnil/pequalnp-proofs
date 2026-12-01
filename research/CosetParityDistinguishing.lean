import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.CosetParityDistinguishing

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

abbrev Word (n : ℕ) := Fin n → Bool

/-- The two scalars encode even and odd selection sizes. -/
def parity {n : ℕ} (z : Word n) : ZMod 2 := ∑ j, if z j then 1 else 0

def selectedSum {A : Type*} [AddCommMonoid A] {n : ℕ} (b : Fin n → A) (z : Word n) : A :=
  ∑ j, if z j then b j else 0

theorem parity_cases {n : ℕ} (z : Word n) : parity z = 0 ∨ parity z = 1 := by
  generalize parity z = a
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

variable (U : Submodule (ZMod 2) M) (x : M) {n : ℕ} (b : Fin n → M)

/-- The sum of the deviations from the base belongs to the zero coset. -/
def correction (sameCoset : ∀ j, b j - x ∈ U) (z : Word n) : U :=
  selectedSum (fun j => ⟨b j - x, sameCoset j⟩) z

theorem selectedSum_eq (sameCoset : ∀ j, b j - x ∈ U) (z : Word n) :
    selectedSum b z = parity z • x + (correction U x b sameCoset z : M) := by
  calc
    selectedSum b z = ∑ j, ((if z j then (1 : ZMod 2) else 0) • x +
        U.subtype (if z j then ⟨b j - x, sameCoset j⟩ else 0)) := by
      unfold selectedSum
      refine Finset.sum_congr rfl fun j _ => ?_
      cases h : z j <;> simp_all
    _ = parity z • x + (correction U x b sameCoset z : M) := by
      simp only [parity, correction, selectedSum, Finset.sum_smul, Finset.sum_add_distrib]
      congr 1
      exact (map_sum U.subtype _ _).symm

theorem selectedSum_mem_iff_even (bad : x ∉ U) (sameCoset : ∀ j, b j - x ∈ U)
    (z : Word n) (u : U) :
    (u : M) + selectedSum b z ∈ U ↔ parity z = 0 := by
  rw [selectedSum_eq U x b sameCoset z]
  rcases parity_cases z with even | odd
  · simp only [even, zero_smul, zero_add, iff_true]
    exact U.add_mem u.property (correction U x b sameCoset z).property
  · simp only [odd, one_smul, one_ne_zero, iff_false]
    intro h
    apply bad
    have h' : x + ((u : M) + (correction U x b sameCoset z : M)) ∈ U := by
      simpa [add_left_comm] using h
    simpa using U.sub_mem h' (U.add_mem u.property (correction U x b sameCoset z).property)

noncomputable def mean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

private theorem mean_swap {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  unfold mean
  simp only [← Finset.sum_div, div_div]
  congr 1
  · exact Finset.sum_comm
  · exact mul_comm _ _

private theorem mean_neg {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    mean (fun i => -f i) = -mean f := by
  simp [mean, neg_div]

/-- For every fixed selection, a uniform translation ranges once over the corresponding coset. -/
theorem mean_translate_selectedSum [Fintype U] (sameCoset : ∀ j, b j - x ∈ U)
    (z : Word n) (score : M → ℝ) :
    mean (fun u : U => score ((u : M) + selectedSum b z)) =
      mean (fun u : U => score ((u : M) + parity z • x)) := by
  unfold mean
  rw [selectedSum_eq U x b sameCoset z]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (correction U x b sameCoset z)) _ _ fun u => ?_
  change score ((u : M) + (parity z • x + (correction U x b sameCoset z : M))) =
    score (((u + correction U x b sameCoset z : U) : M) + parity z • x)
  rw [Submodule.coe_add, add_assoc, add_comm (parity z • x)]

@[simp] theorem parity_cons (bit : Bool) (z : Word n) :
    parity (Fin.cons bit z) = (if bit then 1 else 0) + parity z := by
  simp only [parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- A bijection using the desired parity as the first coordinate. -/
def parityWordEquiv (k : ℕ) : Bool × Word k ≃ Word (k + 1) where
  toFun w := Fin.cons (w.1 ^^ decide (parity w.2 = 1)) w.2
  invFun z := (z 0 ^^ decide (parity (Fin.tail z) = 1), Fin.tail z)
  left_inv := by rintro ⟨h, z⟩; simp
  right_inv := by intro z; simp [Fin.cons_self_tail]

@[simp] theorem parity_parityWordEquiv (bit : Bool) (z : Word n) :
    parity (parityWordEquiv n (bit, z)) = if bit then 1 else 0 := by
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  rcases parity_cases z with h | h <;> cases bit <;> simp [parityWordEquiv, h, two]

private theorem mean_by_parity (pos neg : ℝ) :
    mean (fun z : Word (n + 1) => if parity z = 0 then pos else neg) = (pos + neg) / 2 := by
  unfold mean
  have total := Equiv.sum_comp (parityWordEquiv n)
    (fun z => if parity z = 0 then pos else neg)
  rw [← total, ← Fintype.card_congr (parityWordEquiv n)]
  have nonzero : (Fintype.card (Word n) : ℝ) ≠ 0 := by positivity
  simp [Fintype.sum_prod_type, Fintype.card_prod]
  field_simp
  ring

def signedScore (score : M → ℝ) (b : Fin n → M) (u : M) (z : Word n) : ℝ :=
  if parity z = 0 then score (u + selectedSum b z) else -score (u + selectedSum b z)

theorem mean_translated_correlation [Fintype U] {k : ℕ} (b : Fin (k + 1) → M)
    (sameCoset : ∀ j, b j - x ∈ U) (score : M → ℝ) :
    mean (fun u : U => mean (signedScore score b u)) =
      (mean (fun u : U => score u) - mean (fun u : U => score ((u : M) + x))) / 2 := by
  rw [mean_swap]
  have byBit (z : Word (k + 1)) : mean (fun u : U => signedScore score b u z) =
      if parity z = 0 then mean (fun u : U => score u)
      else -mean (fun u : U => score ((u : M) + x)) := by
    rcases parity_cases z with h | h
    · simpa [signedScore, h] using mean_translate_selectedSum U x b sameCoset z score
    · simpa [signedScore, h, mean_neg] using congrArg Neg.neg
        (mean_translate_selectedSum U x b sameCoset z score)
  simp only [byBit]
  simpa [sub_eq_add_neg] using mean_by_parity (n := k) (mean (fun u : U => score u))
    (-mean (fun u : U => score ((u : M) + x)))

private theorem exists_mean_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ i, mean f ≤ f i := by
  by_contra! no
  have h := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset ι))
    Finset.univ_nonempty (fun i _ => no i)
  have cardPos : 0 < (Fintype.card ι : ℝ) := by positivity
  have lt : mean f < mean f := (div_lt_iff₀ cardPos).mpr (by
    simpa [mul_comm] using h)
  exact lt_irrefl _ lt

/-- A fixed translation attains at least the mean signed correlation. For
scores in `{-1,1}`, the right side is the original acceptance probability gap. -/
theorem exists_translation_correlation [Fintype U] {k : ℕ} (b : Fin (k + 1) → M)
    (sameCoset : ∀ j, b j - x ∈ U) (score : M → ℝ) :
    ∃ u : U, (mean (fun v : U => score v) - mean (fun v : U => score ((v : M) + x))) / 2 ≤
      mean (signedScore score b u) := by
  rw [← mean_translated_correlation U x b sameCoset score]
  exact exists_mean_le _

omit [Module (ZMod 2) M] in
private theorem signedScore_neg (score : M → ℝ) (b : Fin n → M) (u : M) :
    signedScore (fun v => -score v) b u = fun z => -signedScore score b u z := by
  funext z
  unfold signedScore
  split <;> rfl

theorem exists_abs_translation_correlation [Fintype U] {k : ℕ} (b : Fin (k + 1) → M)
    (sameCoset : ∀ j, b j - x ∈ U) (score : M → ℝ) :
    ∃ u : U, |mean (fun v : U => score v) - mean (fun v : U => score ((v : M) + x))| / 2 ≤
      |mean (signedScore score b u)| := by
  by_cases gap : 0 ≤ mean (fun v : U => score v) - mean (fun v : U => score ((v : M) + x))
  · obtain ⟨u, better⟩ := exists_translation_correlation U x b sameCoset score
    rw [abs_of_nonneg gap]
    exact ⟨u, better.trans (le_abs_self _)⟩
  · obtain ⟨u, better⟩ := exists_translation_correlation U x b sameCoset (fun v => -score v)
    simp only [signedScore_neg, mean_neg] at better
    rw [abs_of_nonpos (le_of_lt (lt_of_not_ge gap))]
    exact ⟨u, (by linarith : _ ≤ -mean (signedScore score b u)).trans (neg_le_abs _)⟩

end PEqualNP.ResolutionCover.SliceComparator.CosetParityDistinguishing
