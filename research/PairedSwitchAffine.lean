import Mathlib

open Finset MvPolynomial

namespace PairedSwitchAffine

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Every sequence of more than twice the dimension has a nonempty ternary zero-sum. -/
theorem ternary_zero_sum {ι : Type*} [Fintype ι] (r : ℕ)
    (a : ι → Fin r → ZMod 3) (large : 2 * r < Fintype.card ι) :
    ∃ S : Finset ι, S.Nonempty ∧ ∑ i ∈ S, a i = 0 := by
  classical
  let f (j : Fin r) : MvPolynomial ι (ZMod 3) := ∑ i, a i j • X i ^ 2
  have degrees (j : Fin r) : (f j).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_smul_le ..).trans (totalDegree_X_pow ..).le
  have sumDegree : (∑ j, (f j).totalDegree) < Fintype.card ι := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => degrees j) ?_
    simpa [Nat.mul_comm] using large
  let Solution := {x : ι → ZMod 3 // ∀ j, eval x (f j) = 0}
  let origin : Solution := ⟨0, by simp [f]⟩
  have pos : 0 < Fintype.card Solution := @Fintype.card_pos _ _ ⟨origin⟩
  have divisible : 3 ∣ Fintype.card Solution := by
    convert char_dvd_card_solutions_of_fintype_sum_lt 3 sumDegree using 3
  obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card
    ((by decide : 1 < 3).trans_le (Nat.le_of_dvd pos divisible)) origin
  have exists_coordinate : ∃ i, z.1 i ≠ 0 := by
    by_contra! equal_origin
    exact hz (Subtype.ext (funext equal_origin))
  refine ⟨univ.filter (fun i => z.1 i ≠ 0), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_coordinate
    exact ⟨i, by simp [hi]⟩
  · ext j
    have square : ∀ t : ZMod 3, t ^ 2 = if t ≠ 0 then 1 else 0 := by decide
    simpa [f, square, Finset.sum_filter] using z.2 j

def encode {m : ℕ} (x : Fin m × Bool → Bool) : Fin m × Bool → ZMod 3 :=
  fun i => if x i then 1 else 0

def good {m : ℕ} (x : Fin m × Bool → Bool) : Prop :=
  ∀ j, x (j, false) = false ∨ x (j, true) = false

/-- A nonempty sound ternary fibre has at least half as many equations as pairs. -/
theorem twice_rank_ge {m r : ℕ}
    (A : ((Fin m × Bool) → ZMod 3) →ₗ[ZMod 3] (Fin r → ZMod 3))
    (b : Fin r → ZMod 3)
    (nonempty : ∃ x, A (encode x) = b)
    (sound : ∀ x, A (encode x) = b → good x) : m ≤ 2 * r := by
  classical
  by_contra! large
  let C : Finset (Fin m × Bool → Bool) := univ.filter (fun x => A (encode x) = b)
  let weight (x : Fin m × Bool → Bool) := (univ.filter (fun c => x c = true)).card
  have present : C.Nonempty := by
    obtain ⟨x, hx⟩ := nonempty
    exact ⟨x, by simpa [C] using hx⟩
  obtain ⟨x, hx, maximal⟩ := C.exists_max_image weight present
  have on_fibre : A (encode x) = b := by simpa [C] using hx
  let pick (i : Fin m) : Fin m × Bool := (i, x (i, false))
  have pick_inj : Function.Injective pick := fun _ _ h => congrArg Prod.fst h
  have pick_zero (i : Fin m) : x (pick i) = false := by
    rcases sound x on_fibre i with h | h
    · simp [pick, h]
    · cases h' : x (i, false) <;> simp [pick, h, h']
  let oneCol (u : Fin m × Bool) : Fin m × Bool → ZMod 3 := Pi.single u 1
  let col (i : Fin m) : Fin r → ZMod 3 := A (oneCol (pick i))
  obtain ⟨S, nonemptyS, zeroSum⟩ := ternary_zero_sum r col (by simpa using large)
  let J : Finset (Fin m × Bool) := S.map ⟨pick, pick_inj⟩
  let y (u : Fin m × Bool) : Bool := if u ∈ J then true else x u
  have J_zero (u : Fin m × Bool) (hu : u ∈ J) : x u = false := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hu
    exact pick_zero i
  have delta : encode y = encode x + ∑ i ∈ S, oneCol (pick i) := by
    ext u
    simp only [Pi.add_apply, Finset.sum_apply, encode]
    have sumJ : (∑ v ∈ J, oneCol v u) = ∑ i ∈ S, oneCol (pick i) u :=
      Finset.sum_map S ⟨pick, pick_inj⟩ (fun v => oneCol v u)
    rw [← sumJ]
    simp only [oneCol, Pi.single_apply]
    by_cases hu : u ∈ J
    · simp [y, hu, J_zero u hu]
    · simp [y, hu]
  have hy : y ∈ C := by
    simp only [C, mem_filter, mem_univ, true_and]
    rw [delta, map_add, map_sum, on_fibre]
    change b + ∑ i ∈ S, col i = b
    rw [zeroSum, add_zero]
  have bigger : weight x < weight y := by
    apply Finset.card_lt_card
    obtain ⟨i, hi⟩ := nonemptyS
    have position : pick i ∈ J := mem_map.mpr ⟨i, hi, rfl⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro u hu
      have hit : x u = true := (mem_filter.mp hu).2
      simp [y, hit]
    · intro eq
      have hright : pick i ∈ univ.filter (fun c => y c = true) := by simp [y, position]
      have hleft : pick i ∈ univ.filter (fun c => x c = true) := eq ▸ hright
      have hit := (mem_filter.mp hleft).2
      simp [pick_zero i] at hit
  exact (not_lt_of_ge (maximal y hy)) bigger

end PairedSwitchAffine
