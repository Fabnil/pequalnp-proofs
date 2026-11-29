import GirthBase
import FlagCircuit

namespace PEqualNP.SparseGirth

open PEqualNP.Outside.L_meta_61145
open PEqualNP.SparseDegree (pick pick_true)

variable {n m g s : Nat} {E : Fin m → Fin 3 → Fin n}

noncomputable def lifted (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (mode : Mode E) : Finset Triple :=
  (taggedMix S R mode).map (encodeEmb hs S)

theorem lifted_subset_board (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (mode : Mode E) : lifted hs S R mode ⊆ boardOf (encodeEmb (E := E) hs S) :=
  Finset.map_subset_map.mpr (Finset.subset_univ _)

theorem mem_lifted_tag (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (mode : Mode E) (tag : EncTag E S) :
    encodeEmb hs S tag ∈ lifted hs S R mode ↔ tag ∈ taggedMix S R mode := by
  unfold lifted
  constructor
  · intro h
    obtain ⟨a, ha, eq⟩ := Finset.mem_map.mp h
    exact (encodeEmb hs S).injective eq ▸ ha
  · intro h
    exact Finset.mem_map.mpr ⟨tag, h, rfl⟩

theorem mem_lifted_diag (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (mode : Mode E) (r : Fin m) : diagonal n r ∈ lifted hs S R mode ↔ r ∈ R := by
  classical
  exact (mem_lifted_tag hs S R mode (.inr r)).trans (by simp [taggedMix])

theorem mem_lifted_piece (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (mode : Mode E) (K : Gadget E) (t : LocalTriple S) :
    piece hs S K t ∈ lifted hs S R mode ↔ t.val ∈ chosen S (mode K) := by
  classical
  exact (mem_lifted_tag hs S R mode (.inl (K,t))).trans (by simp [taggedMix])

noncomputable def switchPhase (S : Switch g s) (t : LocalTriple S) : Bool :=
  @decide (t.val ∈ S.active) (Classical.propDecidable _)

theorem switchPhase_true (S : Switch g s) (t : LocalTriple S) :
    switchPhase S t = true ↔ t.val ∈ S.active :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

theorem mem_chosen_iff (S : Switch g s) (t : LocalTriple S) (b : Bool) :
    t.val ∈ chosen S b ↔ switchPhase S t = b := by
  classical
  cases b with
  | true => exact (switchPhase_true S t).symm
  | false =>
    have hpass : t.val ∈ S.passive ↔ ¬ t.val ∈ S.active := by
      constructor
      · exact fun hp ha => Finset.disjoint_left.mp S.disjoint hp ha
      · intro hn
        have hu : t.val ∈ S.passive ∪ S.active := S.partition.symm ▸ t.property
        exact (Finset.mem_union.mp hu).resolve_right hn
    change t.val ∈ S.passive ↔ switchPhase S t = false
    cases h : switchPhase S t with
    | false =>
      have hn : ¬ t.val ∈ S.active := fun ha => by
        have z := (switchPhase_true S t).mpr ha
        simp [h] at z
      exact iff_of_true (hpass.mpr hn) rfl
    | true =>
      have ha := (switchPhase_true S t).mp h
      exact iff_of_false (fun hp => hpass.mp hp ha) (by decide)

theorem flag_lifted_diag {v : Nat} (hs : 0 < s) (S : Switch g s)
    (R : (Fin v → Bool) → Finset (Fin m)) (mode : (Fin v → Bool) → Mode E) (r : Fin m) :
    pick (fun X => lifted hs S (R X) (mode X)) (diagonal n r) = pick R r := by
  funext X
  exact Bool.eq_iff_iff.mpr ((pick_true _ _ _).trans
    ((mem_lifted_diag hs S (R X) (mode X) r).trans (pick_true _ _ _).symm))

theorem flag_lifted_piece {v : Nat} (hs : 0 < s) (S : Switch g s)
    (R : (Fin v → Bool) → Finset (Fin m)) (mode : (Fin v → Bool) → Mode E)
    (K : Gadget E) (t : LocalTriple S) :
    pick (fun X => lifted hs S (R X) (mode X)) (piece hs S K t) =
      (if switchPhase S t then (fun X => mode X K) else (fun X => !(mode X K))) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [pick_true, mem_lifted_piece, mem_chosen_iff]
  cases switchPhase S t <;> cases z : mode X K <;> simp [z]

theorem flag_lifted_outside {v : Nat} (hs : 0 < s) (S : Switch g s)
    (R : (Fin v → Bool) → Finset (Fin m)) (mode : (Fin v → Bool) → Mode E)
    (t : Triple) (ht : t ∉ boardOf (encodeEmb (E := E) hs S)) :
    pick (fun X => lifted hs S (R X) (mode X)) t = (fun _ => false) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [pick_true]
  exact iff_of_false (fun h => ht (lifted_subset_board hs S (R X) (mode X) h)) (by decide)

end PEqualNP.SparseGirth
