import DistanceCode

namespace PEqualNP.PaddedClique.DistanceCode

open scoped BigOperators

/-- Every complete block of copies cycles through all 256 views. -/
def rotatedWord {m r : ℕ} (view : Fin 256 → Fin m → Bool) (j : Fin 256)
    (i : Fin m × (Fin r × Bool)) : Bool :=
  view (j + ⟨i.2.1.val % 256, Nat.mod_lt _ (by decide)⟩) i.1

private def blockCopy {r : ℕ} (k : Fin (r/256) × Fin 256) : Fin r :=
  ⟨256*k.1.val+k.2.val, by
    have block := k.1.isLt
    have slot := k.2.isLt
    omega⟩

private theorem blockCopy_mod {r : ℕ} (k : Fin (r/256) × Fin 256) :
    (blockCopy k).val % 256 = k.2.val := by
  change (256*k.1.val+k.2.val) % 256 = k.2.val
  have slot := k.2.isLt
  omega

private theorem blockCopy_injective (r : ℕ) : Function.Injective (@blockCopy r) := by
  intro a b same
  have residues : a.2.val = b.2.val := by
    simpa only [blockCopy_mod] using congrArg (fun i : Fin r => i.val%256) same
  have values := congrArg Fin.val same
  change 256*a.1.val+a.2.val = 256*b.1.val+b.2.val at values
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext residues)

private theorem sum_distance_lower {m : ℕ} (view : Fin 256 → Fin m → Bool)
    (injective : Function.Injective view) (target : Fin m → Bool)
    (far : ∀ k, view k≠target → m≤4*distance (view k) target) :
    255*m ≤ 4*(∑ k, distance (view k) target) := by
  classical
  have exceptional : ∃ k₀ : Fin 256, ∀ k, k≠k₀ → view k≠target := by
    by_cases hits : ∃ k, view k=target
    · obtain ⟨k₀,equal⟩ := hits
      exact ⟨k₀, fun _ different hit => different (injective (hit.trans equal.symm))⟩
    · exact ⟨0, fun k _ hit => hits ⟨k,hit⟩⟩
  obtain ⟨k₀,apart⟩ := exceptional
  let rest : Finset (Fin 256) := Finset.univ.erase k₀
  have count : rest.card = 255 := by
    change (Finset.univ.erase k₀).card = 255
    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
  calc
    _ = ∑ _k ∈ rest, m := by simp [count]
    _ ≤ ∑ k ∈ rest, 4*distance (view k) target :=
      Finset.sum_le_sum fun k hk => far k (apart k (Finset.mem_erase.mp hk).1)
    _ = 4*(∑ k ∈ rest, distance (view k) target) := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

/-- An injective set of views can agree exactly with the target at most once
in each complete block. The incomplete block is charged in full. -/
theorem rotated_agreement_lt {m r : ℕ} (view : Fin 256 → Fin m → Bool)
    (injective : Function.Injective view) (j : Fin 256) (target : Fin m → Bool)
    (large : 65536 ≤ r) (positive : 0 < m)
    (far : ∀ k, view k≠target → m≤4*distance (view k) target) :
    512*(Finset.univ.filter (fun i : Fin m × (Fin r × Bool) =>
      target i.1 = rotatedWord view j i)).card < 385*Fintype.card (Fin m × (Fin r × Bool)) := by
  classical
  let rows := Fin m × (Fin r × Bool)
  let agree : Finset rows := Finset.univ.filter (fun i => target i.1 = rotatedWord view j i)
  let disagree : Finset rows := Finset.univ.filter (fun i => target i.1 ≠ rotatedWord view j i)
  let different (k : Fin 256) : Finset (Fin m) := Finset.univ.filter (fun i => view k i ≠ target i)
  let cells := (Σ k : Fin 256, ↥(different k))
  let place : cells × (Fin (r/256) × Bool) → ↥disagree := fun z => by
    refine ⟨(z.1.2.val, blockCopy (z.2.1,z.1.1-j), z.2.2), ?_⟩
    have apart : view z.1.1 z.1.2.val ≠ target z.1.2.val :=
      (Finset.mem_filter.mp z.1.2.property).2
    have residue : (⟨(blockCopy (r:=r) (z.2.1,z.1.1-j)).val % 256,
        Nat.mod_lt _ (by decide)⟩ : Fin 256) = z.1.1-j :=
      Fin.ext (blockCopy_mod _)
    have translate : j+(z.1.1-j)=z.1.1 := by rw [add_comm, sub_add_cancel]
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change target z.1.2.val ≠ view (j+⟨(blockCopy (r:=r) (z.2.1,z.1.1-j)).val%256,
      Nat.mod_lt _ (by decide)⟩) z.1.2.val
    rw [residue, translate]
    exact apart.symm
  have inject_place : Function.Injective place := by
    rintro ⟨⟨u,a⟩, p, b⟩ ⟨⟨v,c⟩, q, d⟩ equal
    have same : ((a.val,blockCopy (p,u-j),b) : rows) = (c.val,blockCopy (q,v-j),d) :=
      congrArg Subtype.val equal
    have copies : (p,u-j) = (q,v-j) :=
      blockCopy_injective r (congrArg (fun i : rows => i.2.1) same)
    have views : u=v := by
      simpa only [sub_add_cancel] using
        congrArg (fun i : Fin (r/256) × Fin 256 => i.2+j) copies
    subst v
    have coordinates : a=c := Subtype.ext (congrArg (fun i : rows => i.1) same)
    have blocks : p=q := congrArg Prod.fst copies
    have sides : b=d := congrArg (fun i : rows => i.2.2) same
    subst c
    subst q
    subst d
    rfl
  have count_cells : Fintype.card cells = ∑ k, distance (view k) target := by
    change Fintype.card (Σ k : Fin 256, ↥(different k)) = ∑ k, (different k).card
    simp only [Fintype.card_sigma, Fintype.card_coe]
  have complete : Fintype.card cells * ((r/256)*2) ≤ disagree.card := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] using
      Fintype.card_le_of_injective place inject_place
  have core : 255*m≤4*Fintype.card cells := by
    rw [count_cells]
    exact sum_distance_lower view injective target far
  have scaled : (255*m)*((r/256)*2) ≤ 4*disagree.card := calc
    _ ≤ (4*Fintype.card cells)*((r/256)*2) := Nat.mul_le_mul_right _ core
    _ = 4*(Fintype.card cells*((r/256)*2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 complete
  have blocks : 32640*(r/256)>127*r := by omega
  have gap : 127*Fintype.card rows < 512*disagree.card := calc
    _ = (127*r)*(2*m) := by
      simp only [rows, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring
    _ < (32640*(r/256))*(2*m) := Nat.mul_lt_mul_of_pos_right blocks (by omega)
    _ = 128*((255*m)*((r/256)*2)) := by ring
    _ ≤ 128*(4*disagree.card) := Nat.mul_le_mul_left 128 scaled
    _ = _ := by ring
  have partition : agree.card+disagree.card = Fintype.card rows := by
    simpa only [agree, disagree, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset rows))
        (fun i => target i.1 = rotatedWord view j i)
  change 512*agree.card < 385*Fintype.card rows
  omega

end PEqualNP.PaddedClique.DistanceCode
