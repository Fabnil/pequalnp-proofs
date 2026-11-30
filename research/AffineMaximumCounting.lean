import BalancedOptimizerTransfer

namespace PEqualNP.ResolutionCover.BalancedSlice

open scoped BigOperators

noncomputable def affineValue {V : Type} [Fintype V] (bias : ℝ) (coeff : V → ℝ)
    (w : V → ℝ) : ℝ := bias + ∑ v, coeff v * w v

/-- A finite maximum of affine forms on the given set of inputs. -/
def AffineMaximumOn {V : Type} [Fintype V] (domain : (V → ℝ) → Prop)
    (F : (V → ℝ) → ℝ) (terms : ℕ) : Prop :=
  ∃ (bias : Fin terms → ℝ) (coeff : Fin terms → V → ℝ),
    ∀ w, domain w → (∀ i, affineValue (bias i) (coeff i) w ≤ F w) ∧
      ∃ i, affineValue (bias i) (coeff i) w = F w

private theorem sum_affineValue_eq {V J : Type} [Fintype V] [Fintype J]
    (bias : ℝ) (coeff : V → ℝ) (high low : J → V → ℝ)
    (same : ∀ v, (∑ j, high j v) = ∑ j, low j v) :
    (∑ j, affineValue bias coeff (high j)) = ∑ j, affineValue bias coeff (low j) := by
  have reshuffle (w : J → V → ℝ) : (∑ j, ∑ v, coeff v*w j v) =
      ∑ v, coeff v * (∑ j, w j v) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    exact (Finset.mul_sum ..).symm
  simp only [affineValue, Finset.sum_add_distrib, reshuffle, same]

/-- If every group of k distinct high inputs has k low inputs with the same
coordinatewise sum, an affine form can attain the maximum on at most k-1
of the high inputs. -/
theorem card_le_affine_terms_mul {V I : Type} [Fintype V] [Fintype I] {k terms : ℕ}
    (kPos : 0<k) (domain : (V → ℝ) → Prop) (F : (V → ℝ) → ℝ) (threshold : ℝ)
    (high : I → V → ℝ) (above : ∀ i, domain (high i) ∧ threshold ≤ F (high i))
    (mixed : ∀ group : Fin k ↪ I, ∃ low : Fin k → V → ℝ,
      (∀ j, domain (low j) ∧ F (low j) < threshold) ∧
      ∀ v, (∑ j, high (group j) v) = ∑ j, low j v)
    (form : AffineMaximumOn domain F terms) : Fintype.card I ≤ terms*(k-1) := by
  classical
  obtain ⟨bias,coeff,env⟩ := form
  choose witness attains using fun i : I => (env (high i) (above i).1).2
  let fiber (j : Fin terms) : Finset I := Finset.univ.filter (fun i => witness i=j)
  have small (j : Fin terms) : (fiber j).card ≤ k-1 := by
    by_contra! big
    have plenty : k≤Fintype.card ↥(fiber j) := by
      rw [Fintype.card_coe]
      omega
    let item := (Fin.castLEEmb plenty).trans (Fintype.equivFin ↥(fiber j)).symm.toEmbedding
    let group : Fin k ↪ I := item.trans (Function.Embedding.subtype (fun i => i ∈ fiber j))
    obtain ⟨low,below,mass⟩ := mixed group
    have onHigh (u : Fin k) : threshold ≤ affineValue (bias j) (coeff j) (high (group u)) := by
      have assigned : witness (group u)=j := (Finset.mem_filter.mp (item u).property).2
      have equal := attains (group u)
      rw [assigned] at equal
      rw [equal]
      exact (above (group u)).2
    have onLow (u : Fin k) : affineValue (bias j) (coeff j) (low u) < threshold :=
      ((env (low u) (below u).1).1 j).trans_lt (below u).2
    have upper : (∑ u, affineValue (bias j) (coeff j) (low u)) < ∑ _u : Fin k, threshold :=
      Finset.sum_lt_sum (fun u _ => (onLow u).le)
        ⟨⟨0,kPos⟩,Finset.mem_univ _,onLow ⟨0,kPos⟩⟩
    have lower : (∑ _u : Fin k, threshold) ≤ ∑ u, affineValue (bias j) (coeff j) (high (group u)) :=
      Finset.sum_le_sum fun u _ => onHigh u
    have preserved := sum_affineValue_eq (bias j) (coeff j) (fun u => high (group u)) low mass
    exact (not_lt_of_ge lower) (preserved ▸ upper)
  calc
    Fintype.card I = ∑ j, (fiber j).card := by
      simpa only [Finset.card_univ, fiber] using
        Finset.card_eq_sum_card_fiberwise (f:=witness) (s:=Finset.univ) (t:=Finset.univ)
          (fun j _ => Finset.mem_univ _)
    _ ≤ ∑ _j : Fin terms, (k-1) := Finset.sum_le_sum fun j _ => small j
    _ = _ := by simp

end PEqualNP.ResolutionCover.BalancedSlice
