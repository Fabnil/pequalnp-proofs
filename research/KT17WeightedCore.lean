import Mathlib

namespace KT17WeightedCore

variable {V S : Type*} [DecidableEq V] [Fintype S]

def frequency (w : S → ℕ) (samples : S → Finset V) (v : V) : ℕ :=
  ∑ s, if v ∈ samples s then w s else 0

theorem sum_frequency (w : S → ℕ) (samples : S → Finset V) (F : Finset V)
    (inside : ∀ s, samples s ⊆ F) :
    ∑ v ∈ F, frequency w samples v = ∑ s, (samples s).card * w s := by
  simp only [frequency]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have fiber : F.filter (fun v => v ∈ samples s) = samples s := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨inside s h, h⟩⟩
  rw [← Finset.sum_filter, fiber]
  simp

def light (F : Finset V) (w : S → ℕ) (samples : S → Finset V) (Q : ℕ) : Finset V :=
  F.filter fun v => Q * frequency w samples v < ∑ s, w s

theorem discarded_bound (w : S → ℕ) (samples : S → Finset V)
    (F : Finset V) (Q K : ℕ) (positive : 0 < ∑ s, w s)
    (inside : ∀ s, samples s ⊆ F) (small : ∀ s, (samples s).card ≤ K) :
    (F \ light F w samples Q).card ≤ Q * K := by
  let W := ∑ s, w s
  let D := F \ light F w samples Q
  have D_sub : D ⊆ F := Finset.sdiff_subset
  have hD : ∀ v ∈ D, W ≤ Q * frequency w samples v := by
    intro v hv
    have hvm := Finset.mem_sdiff.mp hv
    exact Nat.le_of_not_gt (fun hlt => hvm.2 (Finset.mem_filter.mpr ⟨hvm.1, hlt⟩))
  have total_bound : ∑ v ∈ F, frequency w samples v ≤ K * W := by
    rw [sum_frequency w samples F inside, Finset.mul_sum]
    exact Finset.sum_le_sum (fun s _ => Nat.mul_le_mul_right _ (small s))
  have hcard : D.card * W ≤ (Q * K) * W := by
    calc
      D.card * W = ∑ _v ∈ D, W := by simp
      _ ≤ ∑ v ∈ D, Q * frequency w samples v := Finset.sum_le_sum hD
      _ ≤ ∑ v ∈ F, Q * frequency w samples v :=
        Finset.sum_le_sum_of_subset_of_nonneg D_sub (fun _ _ _ => Nat.zero_le _)
      _ = Q * ∑ v ∈ F, frequency w samples v := (Finset.mul_sum _ _ _).symm
      _ ≤ Q * (K * W) := Nat.mul_le_mul_left _ total_bound
      _ = (Q * K) * W := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_of_mul_le_mul_right hcard positive

theorem surviving_core (w : S → ℕ) (F : ℕ → Finset V)
    (samples : ℕ → S → Finset V) (p : ℕ → V → ℝ)
    (Q K L : ℕ) (δ : ℝ) (positive : 0 < ∑ s, w s)
    (inside : ∀ j < L, ∀ s, samples j s ⊆ F j)
    (small : ∀ j < L, ∀ s, (samples j s).card ≤ K)
    (update : ∀ j < L, F (j + 1) = light (F j) w (samples j) Q)
    (detect : ∀ j < L, ∀ v ∈ F j, δ ≤ p j v →
      (∑ s, w s) ≤ Q * frequency w (samples j) v)
    (budget : L * (Q * K) < (F 0).card) :
    (F L).Nonempty ∧ ∀ j < L, ∀ v ∈ F (j + 1), p j v < δ := by
  have inclusion (j : ℕ) (hj : j < L) : F (j + 1) ⊆ F j := by
    rw [update j hj]
    exact Finset.filter_subset _ _
  have step (j : ℕ) (hj : j < L) : (F j).card ≤ (F (j + 1)).card + Q * K := by
    have drop := discarded_bound w (samples j) (F j) Q K positive (inside j hj) (small j hj)
    rw [← update j hj, Finset.card_sdiff_of_subset (inclusion j hj)] at drop
    omega
  have telescope (j : ℕ) (hj : j ≤ L) : (F 0).card ≤ (F j).card + j * (Q * K) := by
    induction j with
    | zero => simp
    | succ j ih =>
        have prev := ih (by omega)
        have bound := step j (by omega)
        rw [Nat.succ_mul]
        omega
  constructor
  · have final := telescope L le_rfl
    exact Finset.card_pos.mp (by omega)
  · intro j hj v hv
    apply lt_of_not_ge
    intro high
    have smallFreq := (Finset.mem_filter.mp (update j hj ▸ hv)).2
    exact (not_lt_of_ge (detect j hj v (inclusion j hj hv) high)) smallFreq

theorem finite_schedule_exists_sample (w : S → ℕ) (F : ℕ → Finset V)
    (samples : ℕ → S → Finset V) (p : ℕ → V → ℝ)
    (Q K L : ℕ) (δ : ℝ) (positive : 0 < ∑ s, w s)
    (inside : ∀ j < L, ∀ s, samples j s ⊆ F j)
    (update : ∀ j < L, F (j + 1) = light (F j) w (samples j) Q)
    (detect : ∀ j < L, ∀ v ∈ F j, δ ≤ p j v →
      (∑ s, w s) ≤ Q * frequency w (samples j) v)
    (budget : L * (Q * K) < (F 0).card)
    (cover : (F L).Nonempty → ∃ j < L, ∃ v ∈ F (j + 1), δ ≤ p j v) :
    ∃ j < L, ∃ s, K < (samples j s).card := by
  classical
  by_contra! small
  obtain ⟨nonempty, rare⟩ :=
    surviving_core w F samples p Q K L δ positive inside small update detect budget
  obtain ⟨j, hj, v, hv, high⟩ := cover nonempty
  exact (not_lt_of_ge high) (rare j hj v hv)

end KT17WeightedCore
