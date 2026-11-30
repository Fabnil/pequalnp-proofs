import AffineMaximumCounting
import DistanceCode

namespace PEqualNP.ResolutionCover.BalancedSlice

open PEqualNP.PaddedClique
open scoped BigOperators

abbrev BlockWord (m : ℕ) := Fin m → Bool → Bool

noncomputable def twoWeight (b : Bool) : ℝ := if b then 2 else 1

theorem twoWeight_range (b : Bool) : twoWeight b = 1 ∨ twoWeight b = 2 := by
  cases b <;> simp [twoWeight]

private def modeCount {m : ℕ} (z : BlockWord m) (j : Fin m) : ℕ :=
  (if z j false then 1 else 0) + (if z j true then 1 else 0)

/-- A balanced word assigns the large weight to exactly half of its modes. -/
def balancedWord {m : ℕ} (z : BlockWord m) : Prop := ∑ j, modeCount z j = m

noncomputable def blockScore {m : ℕ} (s : ℕ) (z : BlockWord m) : ℝ :=
  (s : ℝ) * ∑ j, max (twoWeight (z j false)) (twoWeight (z j true))

def PreservesPairSums {m : ℕ} {V : Type*} (probe : BlockWord m → V → ℝ) : Prop :=
  ∀ a b c d : BlockWord m,
    (∀ (j : Fin m) (mode : Bool),
      twoWeight (a j mode) + twoWeight (b j mode) =
        twoWeight (c j mode) + twoWeight (d j mode)) →
    ∀ v, probe a v + probe b v = probe c v + probe d v

theorem preservesPairSums_of_embedding {m s : ℕ} {V : Type*}
    (mark : (Fin m × (Bool × Fin s)) ↪ V) (pad : V → ℝ) (probe : BlockWord m → V → ℝ)
    (inside : ∀ z p, probe z (mark p) = twoWeight (z p.1 p.2.1))
    (outside : ∀ z v, v ∉ Set.range mark → probe z v = pad v) : PreservesPairSums probe := by
  intro a b c d pairs v
  by_cases hit : v ∈ Set.range mark
  · obtain ⟨p, rfl⟩ := hit
    simpa only [inside] using pairs p.1 p.2.1
  · rw [outside a v hit, outside b v hit, outside c v hit, outside d v hit]

theorem sum_block_weights {m s : ℕ} (z : BlockWord m) (balance : balancedWord z) :
    (∑ p : Fin m × (Bool × Fin s), twoWeight (z p.1 p.2.1)) = (3 : ℝ) * m * s := by
  have counts : (∑ j, (modeCount z j : ℝ)) = (m : ℝ) := by
    simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℝ))
      (show (∑ j, modeCount z j) = m from balance)
  have mode (j : Fin m) : twoWeight (z j false) + twoWeight (z j true) =
      2 + (modeCount z j : ℝ) := by
    cases hf : z j false <;> cases ht : z j true <;> norm_num [modeCount, twoWeight, hf, ht]
  calc
    _ = (s : ℝ) * ∑ j, (twoWeight (z j false) + twoWeight (z j true)) := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [mode, Finset.sum_add_distrib, counts, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

private def highWord {m : ℕ} (x : Fin m → Bool) : BlockWord m :=
  fun j b => decide (x j = b)

private def mixWord {m : ℕ} (x : Fin m → Bool) (zero double : Finset (Fin m)) : BlockWord m :=
  fun j b => if j ∈ zero then false else if j ∈ double then true else highWord x j b

private theorem mix_empty {m : ℕ} (x : Fin m → Bool) : mixWord x ∅ ∅ = highWord x := by
  funext j b
  simp [mixWord]

private theorem sum_members {m : ℕ} {R : Type*} [AddCommMonoidWithOne R] (A : Finset (Fin m)) :
    (∑ j : Fin m, if j ∈ A then (1 : R) else 0) = (A.card : R) := by
  rw [Finset.sum_boole, Finset.filter_mem_eq_of_subset (Finset.subset_univ A)]

private theorem mix_balanced {m : ℕ} (x : Fin m → Bool) {zero double : Finset (Fin m)}
    (separate : Disjoint zero double) (equal : zero.card = double.card) :
    balancedWord (mixWord x zero double) := by
  have count (j : Fin m) : modeCount (mixWord x zero double) j +
      (if j ∈ zero then (1 : ℕ) else 0) = 1 + (if j ∈ double then 1 else 0) := by
    by_cases h0 : j ∈ zero
    · have h2 : j ∉ double := fun member => Finset.disjoint_left.mp separate h0 member
      simp [modeCount, mixWord, h0, h2]
    · by_cases h2 : j ∈ double
      · simp [modeCount, mixWord, h0, h2]
      · cases hx : x j <;> simp [modeCount, mixWord, h0, h2, highWord, hx]
  have total := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl (fun j _ => count j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sum_members, Nat.cast_id] at total
  unfold balancedWord
  omega

private theorem mix_score {m : ℕ} (s : ℕ) (x : Fin m → Bool) (zero double : Finset (Fin m)) :
    blockScore s (mixWord x zero double) = (s : ℝ) * (2 * m) - (s : ℝ) * zero.card := by
  have score (j : Fin m) :
      max (twoWeight (mixWord x zero double j false)) (twoWeight (mixWord x zero double j true)) =
        2 - (if j ∈ zero then (1 : ℝ) else 0) := by
    by_cases h0 : j ∈ zero
    · norm_num [twoWeight, mixWord, h0]
    · by_cases h2 : j ∈ double
      · norm_num [twoWeight, mixWord, h0, h2]
      · cases hx : x j <;> norm_num [twoWeight, mixWord, h0, h2, highWord, hx, max_def]
  simp only [blockScore, score, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_members]
  ring

private theorem high_balanced {m : ℕ} (x : Fin m → Bool) : balancedWord (highWord x) := by
  simpa only [mix_empty] using (mix_balanced x (zero := ∅) (double := ∅) (by simp) rfl)

private theorem high_score {m : ℕ} (s : ℕ) (x : Fin m → Bool) :
    blockScore s (highWord x) = (s : ℝ) * (2 * m) := by
  simpa [mix_empty] using mix_score s x ∅ ∅

private theorem mix_preserves {m : ℕ} (x y : Fin m → Bool) {first second : Finset (Fin m)}
    (firstDiffers : ∀ j ∈ first, x j ≠ y j) (secondDiffers : ∀ j ∈ second, x j ≠ y j)
    (separate : Disjoint first second) (j : Fin m) (b : Bool) :
    twoWeight (highWord x j b) + twoWeight (highWord y j b) =
      twoWeight (mixWord x first second j b) + twoWeight (mixWord y second first j b) := by
  have differing (different : x j ≠ y j) :
      twoWeight (highWord x j b) + twoWeight (highWord y j b) = 3 := by
    cases hx : x j <;> cases hy : y j
    all_goals first
    | exact (different (hx.trans hy.symm)).elim
    | cases b <;> norm_num [twoWeight, highWord, hx, hy]
  by_cases hf : j ∈ first
  · have hs : j ∉ second := fun hit => Finset.disjoint_left.mp separate hf hit
    rw [differing (firstDiffers j hf)]
    norm_num [twoWeight, mixWord, hf, hs]
  · by_cases hs : j ∈ second
    · rw [differing (secondDiffers j hs)]
      norm_num [twoWeight, mixWord, hf, hs]
    · simp [mixWord, hf, hs]

private theorem balanced_mixture {m k : ℕ} (s : ℕ) (x y : Fin m → Bool)
    (enough : 2 * k ≤ DistanceCode.distance x y) :
    ∃ a b : BlockWord m, balancedWord a ∧ balancedWord b ∧
      blockScore s a = (s : ℝ) * (2 * m) - (s : ℝ) * k ∧
      blockScore s b = (s : ℝ) * (2 * m) - (s : ℝ) * k ∧
      ∀ j mode, twoWeight (highWord x j mode) + twoWeight (highWord y j mode) =
        twoWeight (a j mode) + twoWeight (b j mode) := by
  let differing := Finset.univ.filter fun j => x j ≠ y j
  change 2 * k ≤ differing.card at enough
  obtain ⟨first, firstSub, firstCard⟩ := Finset.exists_subset_card_eq (show k ≤ differing.card by omega)
  have leftover : k ≤ (differing \ first).card := by
    rw [Finset.card_sdiff_of_subset firstSub]
    omega
  obtain ⟨second, secondSub, secondCard⟩ := Finset.exists_subset_card_eq leftover
  have separate : Disjoint first second := Finset.disjoint_left.mpr fun j inFirst inSecond =>
    (Finset.mem_sdiff.mp (secondSub inSecond)).2 inFirst
  refine ⟨mixWord x first second, mixWord y second first,
    mix_balanced x separate (firstCard.trans secondCard.symm),
    mix_balanced y separate.symm (secondCard.trans firstCard.symm), ?_, ?_, ?_⟩
  · rw [mix_score, firstCard]
  · rw [mix_score, secondCard]
  · exact mix_preserves x y (fun _ h => (Finset.mem_filter.mp (firstSub h)).2)
      (fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (secondSub h)).1).2) separate

/-- Additive approximation of the paired-block score on balanced probes
requires at least `2^r` affine terms. -/
theorem paired_block_affine_lower_bound {V : Type} [Fintype V] (r s T : ℕ)
    (sPos : 0 < s) (cap : T ≤ 8 * s * DistanceCode.codeLength r) (base ε : ℝ)
    (err : 1024 * ε ≤ (T : ℝ)) (domain : (V → ℝ) → Prop) (F : (V → ℝ) → ℝ)
    (probe : BlockWord (DistanceCode.codeLength r) → V → ℝ) (probe_add : PreservesPairSums probe)
    (admissible : ∀ z, balancedWord z → domain (probe z))
    (approx : ∀ z, balancedWord z → |F (probe z) - (base + blockScore s z)| ≤ ε)
    {terms : ℕ} (form : AffineMaximumOn domain F terms) : 2 ^ r ≤ terms := by
  obtain ⟨A, code⟩ := DistanceCode.exists_distance_code r
  let m := DistanceCode.codeLength r
  let high (x : Fin r → Bool) : V → ℝ := probe (highWord (DistanceCode.encode A x))
  let optimum : ℝ := base + (s : ℝ) * (2 * m)
  let loss : ℝ := (s : ℝ) * ((r + 1 : ℕ) : ℝ)
  let threshold : ℝ := optimum - ε
  have capNat : T ≤ 64 * (s * (r + 1)) := by
    have bound : 8 * s * DistanceCode.codeLength r = 64 * (s * (r + 1)) := by
      rw [DistanceCode.codeLength]
      ring
    exact bound ▸ cap
  have capReal : (T : ℝ) ≤ 64 * loss := by
    dsimp [loss]
    exact_mod_cast capNat
  have lossPos : 0 < loss := mul_pos (by exact_mod_cast sPos) (by positivity)
  have margin : 2 * ε < loss := by linarith only [err, capReal, lossPos]
  have above (x : Fin r → Bool) : domain (high x) ∧ threshold ≤ F (high x) := by
    have balance := high_balanced (DistanceCode.encode A x)
    refine ⟨admissible _ balance, ?_⟩
    have bound := (abs_le.mp (approx _ balance)).1
    rw [high_score] at bound
    change -ε ≤ F (high x) - optimum at bound
    dsimp [threshold]
    linarith only [bound]
  have mixed (group : Fin 2 ↪ (Fin r → Bool)) : ∃ low : Fin 2 → V → ℝ,
      (∀ j, domain (low j) ∧ F (low j) < threshold) ∧
      ∀ v, (∑ j, high (group j) v) = ∑ j, low j v := by
    let x := DistanceCode.encode A (group 0)
    let y := DistanceCode.encode A (group 1)
    have farther : 2 * (r + 1) < DistanceCode.distance x y :=
      code _ _ fun same => (by decide : (0 : Fin 2) ≠ 1) (group.injective same)
    obtain ⟨a,b,balA,balB,scoreA,scoreB,sumAB⟩ := balanced_mixture s x y farther.le
    let low : Fin 2 → V → ℝ := ![probe a, probe b]
    have below (z : BlockWord m) (bal : balancedWord z)
        (score : blockScore s z = (s : ℝ) * (2 * m) - loss) :
        domain (probe z) ∧ F (probe z) < threshold := by
      refine ⟨admissible z bal, ?_⟩
      have bound := (abs_le.mp (approx z bal)).2
      rw [score] at bound
      have upper : F (probe z) ≤ optimum - loss + ε := by
        dsimp only [optimum]
        linarith only [bound]
      dsimp only [threshold]
      linarith only [upper, margin]
    refine ⟨low, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact below a balA scoreA
      · exact below b balB scoreB
    · intro v
      simp only [Fin.sum_univ_two]
      exact probe_add _ _ a b sumAB v
  have bound := card_le_affine_terms_mul (k := 2) (by decide) domain F threshold high above mixed form
  simpa using bound

end PEqualNP.ResolutionCover.BalancedSlice
