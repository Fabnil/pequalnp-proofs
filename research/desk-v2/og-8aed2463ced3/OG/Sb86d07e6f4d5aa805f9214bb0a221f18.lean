import Mathlib

namespace OG

open scoped BigOperators

private theorem countFilter {α : Type} (T : Finset α) (P : α → Prop) [DecidablePred P] :
    (T.filter P).card = ∑ x ∈ T, if P x then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem countOrderedDistinct (T : Finset ℕ) :
    T.offDiag.card = T.card * (T.card - 1) := by
  rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]

theorem Sb86d07e6f4d5aa805f9214bb0a221f18 :
    ∀ (W R : Finset ℕ) (H : ℕ → Finset ℕ), (∀ x ∈ W, H x ⊆ R) →
      let c := fun r => (W.filter (fun x => r ∈ H x)).card;
      ∀ b, (∀ x ∈ W, ∀ y ∈ W.erase x, (H x ∩ H y).card ≤ b) →
        (∑ r ∈ R, c r * (c r - 1)) ≤ W.card * (W.card - 1) * b := by
  intro W R H within
  dsimp only
  intro b pairBound
  let collide := fun r (p : ℕ × ℕ) => r ∈ H p.1 ∩ H p.2
  have pairFilter (r : ℕ) :
      W.offDiag.filter (collide r) = (W.filter (fun x => r ∈ H x)).offDiag := by
    ext p
    simp only [collide, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_inter]
    tauto
  have countSeed (r : ℕ) :
      ((W.filter (fun x => r ∈ H x)).card * ((W.filter (fun x => r ∈ H x)).card - 1)) =
        ∑ p ∈ W.offDiag, if collide r p then 1 else 0 := by
    rw [← countOrderedDistinct, ← pairFilter, countFilter]
  have countPair (p : ℕ × ℕ) (hp : p ∈ W.offDiag) :
      (∑ r ∈ R, if collide r p then 1 else 0) ≤ b := by
    obtain ⟨hx, hy, ne⟩ := Finset.mem_offDiag.mp hp
    have onlySeeds : (R.filter fun r => collide r p) = H p.1 ∩ H p.2 := by
      ext r
      simp only [Finset.mem_filter, collide]
      exact ⟨And.right, fun hr => ⟨within _ hx (Finset.mem_inter.mp hr).1, hr⟩⟩
    rw [← countFilter, onlySeeds]
    exact pairBound _ hx _ (Finset.mem_erase.mpr ⟨ne.symm, hy⟩)
  calc
    _ = ∑ r ∈ R, ∑ p ∈ W.offDiag, if collide r p then 1 else 0 := by
      exact Finset.sum_congr rfl fun r _ => countSeed r
    _ = ∑ p ∈ W.offDiag, ∑ r ∈ R, if collide r p then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _p ∈ W.offDiag, b := Finset.sum_le_sum countPair
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, countOrderedDistinct]

end OG
