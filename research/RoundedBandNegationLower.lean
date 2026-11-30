import HammingBandInterpolation
import PEqualNP.Outside.L_lib_1196

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_1196

private def active {n : ℕ} (X : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => X i = true

@[simp] private theorem mem_active {n : ℕ} {X : Fin n → Bool} {i : Fin n} :
    i ∈ active X ↔ X i = true := by simp [active]

private theorem active_subset {n : ℕ} {X Y : Fin n → Bool} (ordered : X ≤ Y) :
    active X ⊆ active Y := fun i selected =>
  mem_active.mpr ((Bool.le_iff_imp.mp (ordered i)) (mem_active.mp selected))

/-- Any preserved coordinates that turn on must contribute to the weight
increase when all output coordinates are nondecreasing. -/
private theorem weight_increase_of_preserved {m n : ℕ} (e : Fin m ↪ Fin n)
    {X Y : Fin m → Bool} {A B : Fin n → Bool} (left : ∀ i, A (e i) = X i)
    (right : ∀ i, B (e i) = Y i) (ordered : A ≤ B) :
    hammingWeight Y-hammingWeight X ≤ hammingWeight B-hammingWeight A := by
  have rawOrder (i : Fin m) : X i ≤ Y i := by
    rw [← left i, ← right i]
    exact ordered (e i)
  have maps : (active Y \ active X).map e ⊆ active B \ active A := by
    intro j here
    obtain ⟨i,new,rfl⟩ := Finset.mem_map.mp here
    simpa only [Finset.mem_sdiff,mem_active,left,right] using new
  have count := Finset.card_le_card maps
  rw [Finset.card_map, Finset.card_sdiff_of_subset (active_subset rawOrder),
    Finset.card_sdiff_of_subset (active_subset ordered)] at count
  exact count

private def prefixWord (m r : ℕ) (i : Fin m) : Bool := decide (i.val < r)

private theorem prefixWord_mono (m : ℕ) {r s : ℕ} (ordered : r ≤ s) :
    prefixWord m r ≤ prefixWord m s := by
  intro i
  apply Bool.le_iff_imp.mpr
  simp only [prefixWord,decide_eq_true_eq]
  exact fun yes => yes.trans_le ordered

private theorem prefixWord_weight {m r : ℕ} (within : r ≤ m) :
    hammingWeight (prefixWord m r) = r := by
  simp only [hammingWeight,prefixWord,decide_eq_true_eq,Fin.card_filter_val_lt,min_eq_right within]

private theorem input_below {m : ℕ} {X Y : Fin m → Bool} (ordered : X ≤ Y) :
    AltChain1196.below (input X) (input Y) := by
  intro j
  change (List.ofFn X ++ [false,true]).getD j false ≤ (List.ofFn Y ++ [false,true]).getD j false
  by_cases before : j < m
  · have vx : j < (List.ofFn X).length := by simpa using before
    have vy : j < (List.ofFn Y).length := by simpa using before
    rw [List.getD_append _ _ _ _ vx, List.getD_append _ _ _ _ vy,
      List.getD_eq_getElem _ _ vx, List.getD_eq_getElem _ _ vy,
      List.getElem_ofFn, List.getElem_ofFn]
    exact ordered ⟨j,before⟩
  · have tail := Nat.le_of_not_gt before
    rw [List.getD_append_right _ _ _ _ (by simpa using tail),
      List.getD_append_right _ _ _ _ (by simpa using tail), List.length_ofFn, List.length_ofFn]

/-- Retaining all raw bits while padding into a band of width k−1
forces a negation budget of at least log₂(⌊m/k⌋+1), rounded up. -/
theorem band_padding_negation_lower {m k N q : ℕ} (positive : 0 < k) (C : Circuit)
    (fan : FanInTwo C) (tap : Fin N → ℕ) (raw : Fin m ↪ Fin N)
    (preserves : ∀ X i, (C.wires (input X)).getD (tap (raw i)) false = X i)
    (fit : ∀ X : Fin m → Bool,
      OnHammingBand q (k-1) (fun j => (C.wires (input X)).getD (tap j) false)) :
    m/k < 2^PEqualNP.NotBracket.notCount C := by
  let b := m/k
  let out (X : Fin m → Bool) (j : Fin N) := (C.wires (input X)).getD (tap j) false
  let x (t : Fin (2*b+1)) := prefixWord m ((t.val/2)*k)
  refine AltChain1196.circuit_multioutput_markov b (m+2) C (fun t => input (x t)) fan
    (fun t => by simp [input]) ?_ ?_
  · intro a c ordered
    apply input_below
    exact prefixWord_mono m (Nat.mul_le_mul_right k (Nat.div_le_div_right ordered))
  · intro i
    let a : Fin (2*b+1) := ⟨2*i.val+1,by omega⟩
    let c : Fin (2*b+1) := ⟨2*i.val+2,by omega⟩
    change ∃ w : ℕ, (C.wires (input (x a))).getD w false = true ∧
      (C.wires (input (x c))).getD w false = false
    by_contra noFall
    have ordered (j : Fin N) : out (x a) j ≤ out (x c) j := by
      apply Bool.le_iff_imp.mpr
      intro old
      cases new : out (x c) j with
      | false => exact False.elim (noFall ⟨tap j,old,new⟩)
      | true => rfl
    have belowAll := Nat.div_mul_le_self m k
    have wtA : hammingWeight (x a) = i.val*k := by
      have ordinal : a.val/2 = i.val := by dsimp [a]; omega
      change hammingWeight (prefixWord m ((a.val/2)*k)) = i.val*k
      rw [ordinal]
      exact prefixWord_weight ((Nat.mul_le_mul_right k i.isLt.le).trans belowAll)
    have wtC : hammingWeight (x c) = (i.val+1)*k := by
      have ordinal : c.val/2 = i.val+1 := by dsimp [c]; omega
      change hammingWeight (prefixWord m ((c.val/2)*k)) = (i.val+1)*k
      rw [ordinal]
      exact prefixWord_weight ((Nat.mul_le_mul_right k i.isLt).trans belowAll)
    have grow := weight_increase_of_preserved raw (preserves (x a)) (preserves (x c)) ordered
    have widthA : q ≤ hammingWeight (out (x a)) := (fit (x a)).1
    have widthC : hammingWeight (out (x c)) ≤ q+(k-1) := (fit (x c)).2
    rw [wtA,wtC,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel_left] at grow
    omega

end PEqualNP.ResolutionCover.SliceComparator
