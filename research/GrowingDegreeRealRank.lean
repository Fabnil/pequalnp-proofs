import Mathlib

open Finset

namespace GrowingDegreeRealRank

variable {X I G Ω : Type*} [Fintype I] [Fintype X]

/-- Changing neighbors, indexed by directions, counted with multiplicity. -/
def changes {Y : Type*} [DecidableEq Y] (flip : X → I → X) (g : X → Y) (x : X) : ℕ :=
  (univ.filter fun i ↦ g (flip x i) ≠ g x).card

omit [Fintype X] in
/-- At a zero of P, every change modulo two crosses the boundary of P's zero set. -/
theorem changes_at_zero (flip : X → I → X) (P : X → ℤ) (x : X) (hx : P x = 0) :
    changes flip (fun y ↦ (P y : ZMod 2)) x ≤
    changes flip (fun y ↦ decide (P y = 0)) x := by
  apply card_le_card
  intro i hi
  have h := (mem_filter.mp hi).2
  have hn : P (flip x i) ≠ 0 := by
    intro hz
    simp [hx, hz] at h
  simp [hx, hn]

/-- Deterministic modular boundary transfer, before normalization by #X.
No distributional assumptions, no independence between vertices. -/
theorem modular_boundary (flip : X → I → X) (P : X → ℤ) :
    Fintype.card I * (univ.filter fun x ↦ P x = 0).card ≤
    Fintype.card I * (univ.filter fun x ↦
      4 * changes flip (fun y ↦ (P y : ZMod 2)) x < Fintype.card I).card +
    4 * ∑ x, changes flip (fun y ↦ decide (P y = 0)) x := by
  let n := Fintype.card I
  let L (x : X) := changes flip (fun y ↦ (P y : ZMod 2)) x
  let B (x : X) := changes flip (fun y ↦ decide (P y = 0)) x
  have h (x : X) : (if P x = 0 then n else 0) ≤
      (if 4 * L x < n then n else 0) + 4 * B x := by
    by_cases hz : P x = 0
    · have hle : L x ≤ B x := changes_at_zero flip P x hz
      rw [ite_eq_left hz]
      split <;> omega
    · simp [hz]
  have hh := sum_le_sum (s := univ) (fun x _ ↦ h x)
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter] at hh
  simpa only [sum_const, smul_eq_mul, mul_comm _ n, n, B, L] using hh

variable [DecidableEq I]

def addLinear (F : (I → ZMod 2) → ZMod 2) (a x : I → ZMod 2) :=
  F x + ∑ j, a j * x j

def gradient (F : (I → ZMod 2) → ZMod 2) (x : I → ZMod 2) (j : I) :=
  F (x + Pi.single j 1) - F x

theorem gradient_addLinear (F : (I → ZMod 2) → ZMod 2) (a x : I → ZMod 2) :
    gradient (addLinear F a) x = a + gradient F x := by
  funext i
  simp only [gradient, addLinear, Pi.add_apply, mul_add, sum_add_distrib]
  have he : ∑ j, a j * (Pi.single i (1 : ZMod 2) : I → ZMod 2) j = a i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [he]
  ring

/-- A uniform linear perturbation produces independent fair changes in every
direction, for a prescribed residual derivative vector at one vertex. -/
theorem fair_changes (w : I → ZMod 2) (p : (I → ZMod 2) → Prop) [DecidablePred p] :
    (univ.filter fun a : I → ZMod 2 ↦ p (a + w)).card = (univ.filter p).card := by
  classical
  apply card_bij' (fun a _ ↦ a + w) (fun a _ ↦ a - w)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  · intro a ha
    simpa using ha
  · simp
  · simp

variable [Fintype Ω] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- Unnormalized weight of samples whose kernel meets a fixed exceptional set.
H collects all nonzero high-bias words. The other words in E are each bounded
by b. The zero word must be kept out of E. -/
theorem exceptional_kernel (K : Ω → Finset G) (E H : Finset G) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (b : ℝ) (hb : 0 ≤ b)
    (hlow : ∀ g ∈ E, g ∉ H → (∑ ω, if g ∈ K ω then p ω else 0) ≤ b) :
    (∑ ω, if (K ω ∩ E).Nonempty then p ω else 0) ≤
    (∑ g ∈ H, ∑ ω, if g ∈ K ω then p ω else 0) + E.card * b := by
  let w (g : G) (ω : Ω) := if g ∈ K ω then p ω else 0
  have hw (g : G) (ω : Ω) : 0 ≤ w g ω := by
    dsimp [w]
    split <;> simp [hp]
  have he : (∑ ω, if (K ω ∩ E).Nonempty then p ω else 0) ≤
      ∑ g ∈ E, ∑ ω, w g ω := by
    rw [sum_comm]
    apply sum_le_sum
    intro ω _
    split
    · next h =>
      obtain ⟨g,hg⟩ := h
      obtain ⟨hk,he⟩ := mem_inter.mp hg
      exact le_trans (by simp [w, hk] : p ω ≤ w g ω)
        (single_le_sum (f := fun i ↦ w i ω) (fun i _ ↦ hw i ω) he)
    · exact sum_nonneg (fun i _ ↦ hw i ω)
  apply he.trans
  rw [← sum_inter_add_sum_sdiff E H]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ ↦
      sum_nonneg fun ω _ ↦ hw i ω)
  · calc
      _ ≤ ∑ _g ∈ E \ H, b := sum_le_sum fun i hi ↦
        hlow i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hb

/-- Excess kernel size controls rank failure. B is the minimal kernel size
and a rank drop at least doubles it. -/
theorem large_kernel (K : Ω → Finset G) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hone : ∑ ω, p ω = 1) (B : ℝ)
    (hmin : ∀ ω, B ≤ (K ω).card) :
    B * (∑ ω, if 2 * B ≤ (K ω).card then p ω else 0) ≤
      (∑ g : G, ∑ ω, if g ∈ K ω then p ω else 0) - B := by
  rw [sum_comm]
  have hh (ω : Ω) : (∑ g : G, if g ∈ K ω then p ω else 0) =
      (K ω).card * p ω := by
    simp
  simp_rw [hh]
  rw [sub_eq_add_neg, show -B = ∑ ω, -(B * p ω) from by
    rw [sum_neg_distrib, ← mul_sum, hone, mul_one], ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro ω _
  split
  · next h => nlinarith [mul_le_mul_of_nonneg_right h (hp ω)]
  · nlinarith [mul_le_mul_of_nonneg_right (hmin ω) (hp ω)]

def signBit (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

theorem signBit_add (b c : ZMod 2) : signBit (b + c) = signBit b * signBit c := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h b with rfl | rfl <;> rcases h c with rfl | rfl <;> simp [signBit, h11]

/-- Orthogonality of a binary linear character. For a subset of sample
positions, v is the binary sum of their evaluation columns. -/
theorem character_sum (v : G → ZMod 2) :
    (∑ g : G → ZMod 2, signBit (∑ j, g j * v j)) =
    if v = 0 then (Fintype.card (G → ZMod 2) : ℝ) else 0 := by
  classical
  by_cases hz : v = 0
  · simp [hz, signBit]
  rw [ite_eq_right hz]
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i,hi⟩ := hex
  let f := fun g : G → ZMod 2 ↦ signBit (∑ j, g j * v j)
  let e : G → ZMod 2 := Pi.single i 1
  have he : ∑ j, e j * v j = v i := by
    rw [sum_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e, hj]
    · simp
  have hneg (g : G → ZMod 2) : f (g + e) = -f g := by
    simp only [f, Pi.add_apply, add_mul, sum_add_distrib, he, signBit_add]
    simp [signBit, hi]
  have hsum : (∑ g, f (g + e)) = ∑ g, f g := Equiv.sum_comp (Equiv.addRight e) f
  simp_rw [hneg, sum_neg_distrib] at hsum
  change (∑ g, f g) = 0
  linarith

/-- Probability of k successive rank-preserving deletions, each chosen
uniformly among the positions still present. -/
noncomputable def keepRank (rank : Finset G → ℕ) : ℕ → Finset G → ℝ
  | 0, _ => 1
  | k+1, S =>
    (∑ i ∈ S.filter (fun i ↦ rank (S.erase i) = rank S),
      keepRank rank k (S.erase i)) / S.card

omit [Fintype G] in
/-- Every dependent subcollection has at least a quarter of its members
removable. This hypothesis follows from absence of short relations.
No step assumes that a random deletion preserves independence. -/
theorem deletion_charging (rank : Finset G → ℕ) (k : ℕ) (S : Finset G)
    (hdense : ∀ T ⊆ S, rank T < T.card →
      T.card ≤ 4 * (T.filter (fun i ↦ rank (T.erase i) = rank T)).card)
    (hcorank : rank S + k ≤ S.card) :
    (1 / 4 : ℝ) ^ k ≤ keepRank rank k S := by
  induction k generalizing S with
  | zero => simp [keepRank]
  | succ k ih =>
    have hdep : rank S < S.card := by omega
    have hp : 0 < (S.card : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hdep
    let T := S.filter (fun i ↦ rank (S.erase i) = rank S)
    have ht : (S.card : ℝ) ≤ 4 * (T.card : ℝ) := by
      dsimp [T]
      exact_mod_cast hdense S (Subset.refl _) hdep
    rw [keepRank, le_div_iff₀ hp]
    calc
      _ ≤ ∑ _i ∈ T, (1 / 4 : ℝ) ^ k := by
        rw [sum_const, nsmul_eq_mul, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right ht
          (show 0 ≤ (1 / 4 : ℝ) ^ k from by positivity)]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hmem, heq⟩ := mem_filter.mp hi
        apply ih (S.erase i)
        · intro U hU
          exact hdense U (hU.trans (erase_subset _ _))
        · rw [heq, card_erase_of_mem hmem]
          omega

end GrowingDegreeRealRank
