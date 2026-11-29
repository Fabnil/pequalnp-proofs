import PathCatalog

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

variable {V : Type} {s : ℕ} {gates : Finset (Fin s)}

/-- Positive dependency coefficients are powers of `M` with bounded integer exponents. -/
structure Diagram.PowerDependencies (D : Diagram V gates) (M : ℝ) (b : ℕ) : Prop where
  output : ∀ h, 0 < D.output.prior h → ∃ k : ℤ, k.natAbs ≤ b ∧ D.output.prior h = M ^ k
  left : ∀ g h, 0 < (D.left g).prior h → ∃ k : ℤ, k.natAbs ≤ b ∧ (D.left g).prior h = M ^ k
  right : ∀ g h, 0 < (D.right g).prior h → ∃ k : ℤ, k.natAbs ≤ b ∧ (D.right g).prior h = M ^ k

private def laterCount (gates : Finset (Fin s)) (h : Fin s) : ℕ :=
  (gates.filter (fun j => h.val < j.val)).card

private theorem laterCount_add_one_le (S : Finset (Fin s)) (h : Fin s)
    (included : gates.filter (fun j => h.val < j.val) ⊆ S) (member : h ∈ S) :
    laterCount gates h + 1 ≤ S.card := by
  let later := gates.filter (fun j => h.val < j.val)
  have absent : h ∉ later := by simp [later]
  have cap := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨member, included⟩)
  rw [Finset.card_insert_of_notMem absent] at cap
  exact cap

private theorem laterCount_step {h g : ↥gates} (later : h.val.val < g.val.val) :
    laterCount gates g.val + 1 ≤ laterCount gates h.val := by
  apply laterCount_add_one_le
  · intro j hj
    obtain ⟨member, ordered⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨member, later.trans ordered⟩
  · exact Finset.mem_filter.mpr ⟨g.property, later⟩

private theorem Diagram.pathProducts_pow_later (D : Diagram V gates) (M : ℝ) (b : ℕ)
    (positive : 0 < M) (weights : D.PowerDependencies M b)
    (h : ↥gates) {p : ℝ} (hp : p ∈ D.pathProducts h) :
    ∃ k : ℤ, k.natAbs ≤ (laterCount gates h.val + 1) * b ∧ p = M ^ k := by
  rcases (D.mem_pathProducts h p).mp hp with ⟨weight, same⟩ | ⟨g, later, path⟩
  · obtain ⟨k, kCap, kEq⟩ := weights.output h weight
    have cap : b ≤ (laterCount gates h.val + 1) * b := by
      simpa only [one_mul] using Nat.mul_le_mul_right b (show 1 ≤ laterCount gates h.val + 1 by omega)
    exact ⟨k, kCap.trans cap, same.trans kEq⟩
  · have combine {u q : ℝ} (edge : ∃ i : ℤ, i.natAbs ≤ b ∧ u = M ^ i)
        (tail : ∃ j : ℤ, j.natAbs ≤ (laterCount gates g.val + 1) * b ∧ q = M ^ j) :
        ∃ k : ℤ, k.natAbs ≤ (laterCount gates h.val + 1) * b ∧ u * q = M ^ k := by
      obtain ⟨i, iCap, iEq⟩ := edge
      obtain ⟨j, jCap, jEq⟩ := tail
      refine ⟨i + j, ?_, ?_⟩
      · calc
          (i + j).natAbs ≤ i.natAbs + j.natAbs := Int.natAbs_add_le i j
          _ ≤ b + (laterCount gates g.val + 1) * b := Nat.add_le_add iCap jCap
          _ = (laterCount gates g.val + 1 + 1) * b := by
            simpa only [Nat.add_mul, one_mul] using Nat.add_comm b ((laterCount gates g.val + 1) * b)
          _ ≤ (laterCount gates h.val + 1) * b :=
            Nat.mul_le_mul_right b (Nat.add_le_add_right (laterCount_step later) 1)
      · rw [iEq, jEq, zpow_add₀ positive.ne']
    rcases path with ⟨weight, q, member, rfl⟩ | ⟨weight, q, member, rfl⟩
    · exact combine (weights.left g h weight) (D.pathProducts_pow_later M b positive weights g member)
    · exact combine (weights.right g h weight) (D.pathProducts_pow_later M b positive weights g member)
termination_by s - h.val.val
decreasing_by all_goals
  have := g.val.isLt
  omega

theorem Diagram.pathProducts_pow_of_mem (D : Diagram V gates) (M : ℝ) (b : ℕ)
    (positive : 0 < M) (weights : D.PowerDependencies M b)
    (h : ↥gates) {p : ℝ} (hp : p ∈ D.pathProducts h) :
    ∃ k : ℤ, k.natAbs ≤ gates.card * b ∧ p = M ^ k := by
  obtain ⟨k, bound, same⟩ := D.pathProducts_pow_later M b positive weights h hp
  have count : laterCount gates h.val + 1 ≤ gates.card :=
    laterCount_add_one_le gates h.val (Finset.filter_subset _ _) h.property
  exact ⟨k, bound.trans (Nat.mul_le_mul_right b count), same⟩

theorem Diagram.pathProducts_card_le (D : Diagram V gates) (M : ℝ) (b : ℕ)
    (positive : 0 < M) (weights : D.PowerDependencies M b) (h : ↥gates) :
    (D.pathProducts h).card ≤ 2 * gates.card * b + 1 := by
  classical
  let N : ℕ := gates.card * b
  let exponents : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have subset : D.pathProducts h ⊆ exponents.image (fun k : ℤ => M ^ k) := by
    intro p hp
    obtain ⟨k, bound, same⟩ := D.pathProducts_pow_of_mem M b positive weights h hp
    have boundZ : (k.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast bound
    rw [Int.natCast_natAbs] at boundZ
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr (abs_le.mp boundZ), same.symm⟩
  calc
    _ ≤ (exponents.image (fun k : ℤ => M ^ k)).card := Finset.card_le_card subset
    _ ≤ exponents.card := Finset.card_image_le
    _ = 2 * N + 1 := by
      dsimp only [exponents]
      rw [Int.card_Icc]
      omega
    _ = _ := by simp [N, Nat.mul_assoc]

theorem Diagram.sum_pathProducts_card_le (D : Diagram V gates) (M : ℝ) (b : ℕ)
    (positive : 0 < M) (weights : D.PowerDependencies M b) :
    (∑ h : ↥gates, (D.pathProducts h).card) ≤ gates.card * (2 * gates.card * b + 1) := by
  calc
    _ ≤ ∑ _ : ↥gates, (2 * gates.card * b + 1) :=
      Finset.sum_le_sum fun h _ => D.pathProducts_card_le M b positive weights h
    _ = _ := by simp

end PEqualNP.ResolutionCover.PathScale
