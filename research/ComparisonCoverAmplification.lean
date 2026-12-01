import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace PEqualNP.CircuitLowerBounds.ComparisonCoverAmplification

open scoped BigOperators

open Classical in
private theorem exists_halving_seed {P H : Type*} [Fintype H] [Nonempty H]
    (bad : P → H → Bool) (S : Finset P)
    (bound : ∀ x ∈ S, 2 * (Finset.univ.filter (fun seed => bad x seed = true)).card ≤
      Fintype.card H) :
    ∃ seed : H, 2 * (S.filter (fun x => bad x seed = true)).card ≤ S.card := by
  have count : (∑ seed : H, 2 * (S.filter (fun x => bad x seed = true)).card) =
      ∑ x ∈ S, 2 * (Finset.univ.filter (fun seed => bad x seed = true)).card := by
    simp only [Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_comm
  have average : (∑ seed : H, 2 * (S.filter (fun x => bad x seed = true)).card) ≤
      ∑ _ : H, S.card := by
    rw [count]
    calc
      _ ≤ ∑ _ ∈ S, Fintype.card H := Finset.sum_le_sum bound
      _ = ∑ _ : H, S.card := by simp [Nat.mul_comm]
  obtain ⟨seed, _, h⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty average
  exact ⟨seed, h⟩

open Classical in
/-- If each point survives at least half the seeds, `r` seeds suffice to cover
all points of a finite set of cardinality less than `2^r`. -/
theorem exists_seed_cover {P H : Type*} [Fintype H] [Nonempty H]
    (bad : P → H → Bool) (S : Finset P)
    (bound : ∀ x ∈ S, 2 * (Finset.univ.filter (fun seed => bad x seed = true)).card ≤
      Fintype.card H)
    {r : ℕ} (size : S.card < 2^r) :
    ∃ seed : Fin r → H, ∀ x ∈ S, ∃ j, bad x (seed j) = false := by
  induction r generalizing S with
  | zero =>
    have empty : S = ∅ := Finset.card_eq_zero.mp (by simpa using size)
    subst S
    exact ⟨Fin.elim0, by simp⟩
  | succ r ih =>
    obtain ⟨first, halving⟩ := exists_halving_seed bad S bound
    let remaining := S.filter (fun x => bad x first = true)
    have small : remaining.card < 2^r := by
      change 2 * remaining.card ≤ S.card at halving
      rw [pow_succ] at size
      omega
    obtain ⟨seed, cover⟩ := ih remaining (fun x hx => bound x (Finset.mem_filter.mp hx).1) small
    refine ⟨Fin.cons first seed, fun x hx => ?_⟩
    by_cases h : bad x first = true
    · obtain ⟨j, hj⟩ := cover x (Finset.mem_filter.mpr ⟨hx, h⟩)
      exact ⟨j.succ, by simpa using hj⟩
    · exact ⟨0, by simpa using h⟩

open Classical in
private theorem card_colliding_hashes_mul {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    {u v : L} (distinct : u ≠ v) :
    (Finset.univ.filter (fun f : L → C => f u = f v)).card * Fintype.card C =
      Fintype.card (L → C) := by
  let E : {f : L → C // f u = f v} × C ≃ (L → C) :=
    { toFun := fun pair => Function.update pair.1.val u pair.2
      invFun := fun f => (⟨Function.update f u (f v), by simp [distinct.symm]⟩, f u)
      left_inv := by
        rintro ⟨⟨f, hf⟩, c⟩
        apply Prod.ext
        · apply Subtype.ext
          funext w
          by_cases h : w = u
          · subst w
            simpa [Function.update_of_ne distinct.symm] using hf.symm
          · simp [h]
        · simp
      right_inv := by
        intro f
        funext w
        by_cases h : w = u
        · subst w
          simp
        · simp [h] }
  simpa [Fintype.card_subtype] using Fintype.card_congr E

open Classical in
private theorem card_failing_term_mul_le {G L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (N : Finset G) (a b : G → L) (distinct : ∀ i ∈ N, a i ≠ b i) :
    (Finset.univ.filter (fun f : L → C => ∃ i ∈ N, f (a i) = f (b i))).card * Fintype.card C ≤
      N.card * Fintype.card (L → C) := by
  let collision (i : G) := Finset.univ.filter (fun f : L → C => f (a i) = f (b i))
  have union : Finset.univ.filter (fun f : L → C => ∃ i ∈ N, f (a i) = f (b i)) =
      N.biUnion collision := by
    ext f
    simp [collision]
  rw [union]
  calc
    _ ≤ (∑ i ∈ N, (collision i).card) * Fintype.card C :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ i ∈ N, (collision i).card * Fintype.card C := by rw [Finset.sum_mul]
    _ = N.card * Fintype.card (L → C) := by
      rw [Finset.sum_congr rfl (fun i hi => card_colliding_hashes_mul (C := C) (distinct i hi))]
      simp

open Classical in
/-- Compress every disequality in a signed DNF by the same trial hash. The
positive masks are kept unchanged. The OR of `r` trials is exact. -/
theorem exists_exact_hash_compression {X Y J G L : Type*} [Fintype X] [Fintype Y] [Fintype L]
    (P : J → X → Y → Prop) (N : J → Finset G) (a : G → X → L) (b : G → Y → L)
    {q r : ℕ} (colors : 0 < q) (width : ∀ j, 2 * (N j).card ≤ q)
    (trials : Fintype.card X * Fintype.card Y < 2^r) :
    ∃ f : Fin r → L → Fin q, ∀ x y,
      (∃ j, P j x y ∧ ∀ i ∈ N j, a i x ≠ b i y) ↔
      ∃ k j, P j x y ∧ ∀ i ∈ N j, f k (a i x) ≠ f k (b i y) := by
  let yes (xy : X × Y) := ∃ j, P j xy.1 xy.2 ∧ ∀ i ∈ N j, a i xy.1 ≠ b i xy.2
  let bad (xy : X × Y) (f : L → Fin q) :=
    decide (¬∃ j, P j xy.1 xy.2 ∧ ∀ i ∈ N j, f (a i xy.1) ≠ f (b i xy.2))
  let S := Finset.univ.filter yes
  have bounds : ∀ xy ∈ S, 2 * (Finset.univ.filter (fun f => bad xy f = true)).card ≤
      Fintype.card (L → Fin q) := by
    intro xy mem
    obtain ⟨j, hp, distinct⟩ := (Finset.mem_filter.mp mem).2
    let fails := Finset.univ.filter (fun f : L → Fin q => ∃ i ∈ N j, f (a i xy.1) = f (b i xy.2))
    have sub : Finset.univ.filter (fun f => bad xy f = true) ⊆ fails := by
      intro f hf
      have failed : ¬∃ j, P j xy.1 xy.2 ∧ ∀ i ∈ N j, f (a i xy.1) ≠ f (b i xy.2) :=
        of_decide_eq_true (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra h
      exact failed ⟨j, hp, fun i hi hEq => h ⟨i, hi, hEq⟩⟩
    have failedBound : fails.card * q ≤ (N j).card * Fintype.card (L → Fin q) := by
      simpa [fails] using card_failing_term_mul_le (C := Fin q) (N j) (a · xy.1) (b · xy.2) distinct
    have scaled : 2 * ((Finset.univ.filter (fun f => bad xy f = true)).card * q) ≤
        (2 * (N j).card) * Fintype.card (L → Fin q) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_right q (Finset.card_le_card sub)).trans failedBound)
    apply Nat.le_of_mul_le_mul_right _ colors
    calc
      _ = 2 * ((Finset.univ.filter (fun f => bad xy f = true)).card * q) := by rw [mul_assoc]
      _ ≤ _ := scaled
      _ ≤ q * Fintype.card (L → Fin q) := Nat.mul_le_mul_right _ (width j)
      _ = _ := Nat.mul_comm ..
  have size : S.card < 2^r := by
    have le : S.card ≤ Fintype.card X * Fintype.card Y := by
      simpa [S] using Finset.card_filter_le (Finset.univ : Finset (X × Y)) yes
    exact le.trans_lt trials
  let seedSpaceNonempty : Nonempty (L → Fin q) := ⟨fun _ => ⟨0, colors⟩⟩
  obtain ⟨f, cover⟩ := @exists_seed_cover (X × Y) (L → Fin q) _ seedSpaceNonempty bad S bounds _ size
  refine ⟨f, fun x y => ⟨?_, ?_⟩⟩
  · intro acc
    obtain ⟨k, good⟩ := cover (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, acc⟩)
    have accepted : ∃ j, P j x y ∧ ∀ i ∈ N j, f k (a i x) ≠ f k (b i y) := by
      simpa only [bad, decide_eq_false_iff_not, not_not] using good
    obtain ⟨j, hp, hne⟩ := accepted
    exact ⟨k, j, hp, hne⟩
  · rintro ⟨k, j, hp, hne⟩
    exact ⟨j, hp, fun i hi hEq => hne i hi (congrArg (f k) hEq)⟩

end PEqualNP.CircuitLowerBounds.ComparisonCoverAmplification
