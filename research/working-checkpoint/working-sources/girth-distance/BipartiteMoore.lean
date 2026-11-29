import MooreBound
import Mathlib.Tactic.NormNum

namespace PEqualNP.GirthDistance

open SimpleGraph
open scoped ENat

variable {V : Type*} [Fintype V]

private noncomputable def parityLayers (G : SimpleGraph V) (u : V) (r : Nat) : Finset V :=
  match r with
  | 0 => layer G u 0
  | 1 => layer G u 1
  | r+2 => by classical exact parityLayers G u r ∪ layer G u (r+2)

private theorem parity_mem {G : SimpleGraph V} {u v : V} (r : Nat) :
    v ∈ parityLayers G u r → ∃ i ≤ r, i%2=r%2 ∧ v ∈ layer G u i := by
  classical
  induction r using Nat.twoStepInduction with
  | zero => exact fun h => ⟨0,le_rfl,rfl,h⟩
  | one => exact fun h => ⟨1,le_rfl,rfl,h⟩
  | more d ih _ =>
    intro h
    rcases Finset.mem_union.mp h with earlier | last
    · obtain ⟨i,le,parity,mem⟩ := ih earlier
      exact ⟨i,by omega,by omega,mem⟩
    · exact ⟨d+2,le_rfl,rfl,last⟩

private theorem parity_disjoint (G : SimpleGraph V) (u : V) (r : Nat) :
    Disjoint (parityLayers G u r) (layer G u (r+2)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨i,bi,_,hi⟩ := parity_mem r hv
  have value : i = r+2 := ENat.natCast_inj.mp ((mem_layer.mp hi).symm.trans (mem_layer.mp hw))
  omega

private theorem parity_lower (G : SimpleGraph V)
    (cubic : ∀ v, (G.neighborSet v).ncard=3) (u : V) (r : Nat)
    (girth : ((2*r : Nat) : ℕ∞) < G.egirth) :
    ∀ d ≤ r, 2^(d+1) ≤ (parityLayers G u d).card+1 := by
  classical
  intro d
  induction d using Nat.twoStepInduction with
  | zero =>
    intro _
    have eq : layer G u 0 = {u} := by
      classical
      ext v
      rw [mem_layer]
      simp
    simp [parityLayers,eq]
  | one =>
    intro within
    have small := layer_lower G cubic u girth 0 within
    change 4 ≤ (layer G u 1).card+1
    norm_num at small
    omega
  | more d ih _ =>
    intro within
    have smaller := ih (by omega)
    have shell : 3*2^(d+1) ≤ (layer G u (d+2)).card :=
      layer_lower G cubic u girth (d+1) within
    rw [parityLayers,Finset.card_union_of_disjoint (parity_disjoint G u d)]
    rw [show d+2+1=(d+1)+2 by omega,pow_add]
    norm_num
    omega

omit [Fintype V] in
private theorem walk_color {G : SimpleGraph V} (color : V → Bool)
    (other : ∀ {a b}, G.Adj a b → color a ≠ color b)
    {u v : V} (p : G.Walk u v) :
    color v = if p.length%2=0 then color u else !(color u) := by
  induction p with
  | nil => simp
  | @cons a b c adj tail ih =>
    have flip : color b = !(color a) := by
      have different := other adj
      cases ca : color a <;> cases cb : color b <;> simp_all
    rw [Walk.length_cons,ih,flip]
    by_cases even : tail.length % 2 = 0
    · have odd : (tail.length+1)%2 ≠ 0 := by omega
      simp [even,odd]
    · have after : (tail.length+1)%2 = 0 := by omega
      simp [even,after]

private theorem parity_color {G : SimpleGraph V} (color : V → Bool)
    (other : ∀ {a b}, G.Adj a b → color a ≠ color b) (u : V) (r : Nat) :
    ∀ v ∈ parityLayers G u r, color v = if r%2=0 then color u else !(color u) := by
  intro v hv
  obtain ⟨i,_,parity,hi⟩ := parity_mem r hv
  have dist : G.edist u v = (i : ℕ∞) := (SimpleGraph.edist_comm (G := G)).trans (mem_layer.mp hi)
  obtain ⟨p,length⟩ := SimpleGraph.exists_walk_of_edist_eq_coe dist
  simpa only [length,parity] using walk_color color other p

private theorem twice_shore (color : V → Bool)
    (balanced : (Finset.univ.filter (fun v => color v=false)).card =
      (Finset.univ.filter (fun v => color v=true)).card) (b : Bool) :
    2*(Finset.univ.filter (fun v => color v=b)).card = Fintype.card V := by
  classical
  let A := Finset.univ.filter (fun v => color v=false)
  let B := Finset.univ.filter (fun v => color v=true)
  have disjoint : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v va vb
    have left := (Finset.mem_filter.mp va).2
    have right := (Finset.mem_filter.mp vb).2
    rw [left] at right
    contradiction
  have full : A ∪ B = Finset.univ := by
    ext v
    simp [A,B]
  have sum : A.card+B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint disjoint, full, Finset.card_univ]
  change A.card = B.card at balanced
  cases b
  · change 2*A.card = Fintype.card V
    omega
  · change 2*B.card = Fintype.card V
    omega

/-- The two equal shores give the bipartite Moore bound. -/
theorem bipartite_moore_bound [Nonempty V] (G : SimpleGraph V)
    (cubic : ∀ v, (G.neighborSet v).ncard=3) (color : V → Bool)
    (other : ∀ {a b}, G.Adj a b → color a ≠ color b)
    (balanced : (Finset.univ.filter (fun v => color v=false)).card =
      (Finset.univ.filter (fun v => color v=true)).card)
    (r : Nat) (girth : ((2*r : Nat) : ℕ∞) < G.egirth) :
    2^(r+2) ≤ Fintype.card V+2 := by
  classical
  let u : V := Classical.choice inferInstance
  let shade := if r%2=0 then color u else !(color u)
  have subset : parityLayers G u r ⊆ Finset.univ.filter (fun v => color v=shade) := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,parity_color color other u r v hv⟩
  have lower := parity_lower G cubic u r girth r le_rfl
  have fits := Finset.card_le_card subset
  have half := twice_shore color balanced shade
  rw [show r+2=(r+1)+1 by omega,pow_succ]
  omega

end PEqualNP.GirthDistance
