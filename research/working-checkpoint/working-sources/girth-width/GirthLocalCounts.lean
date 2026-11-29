import GirthLocalLift

namespace PEqualNP.ResolutionCover.HighGirth

open PEqualNP.Outside.L_meta_61145
open scoped BigOperators

variable {n m h s : Nat} {E : Fin m → Fin 3 → Fin n}

private theorem phase_balance (R : Finset (Fin m)) (i : Fin 3) (a : Fin n) (wanted : Bool)
    (total : (∑ u, Chain.bit (mark E i a R u)) = Chain.bit wanted) :
    Chain.Balance (mark E i a R) wanted (flowOf E (phase E R) i a) := by
  obtain ⟨flow,valid,_⟩ := (Chain.balance_iff_total (mark E i a R) wanted).mpr total
  have same : flowOf E (phase E R) i a = flow := by
    funext u
    refine Fin.lastCases ?_ (fun b => ?_) u
    · rw [flow_last,valid.2.1]
    · rw [flow_cast]
      change decide (0 < Chain.Tail (mark E i a R) b.castSucc) = flow b.castSucc
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,← Chain.flow_tail valid b.castSucc]
      cases flow b.castSucc <;> simp
  rw [same]
  exact valid

-- The two port counts from L-meta-61145 applied to any mixed selection.
private theorem mix_port_counts (S : Switch h s) (R : Finset (Fin m)) (mode : Mode E)
    (K : Gadget E) :
    partCount S (taggedMix S R mode) K 0 0 = Chain.bit (!(mode K)) ∧
      partCount S (taggedMix S R mode) K 0 1 = Chain.bit (mode K) := by
  unfold partCount
  rw [mix_part]
  cases mode K
  · refine ⟨?_,?_⟩
    · have count := (S.port_counts 0).1
      rw [ite_eq_left (show (0 : Fin 2).val = 0 from rfl)] at count
      exact count
    · have count := (S.port_counts 1).1
      rw [ite_eq_right (show (1 : Fin 2).val ≠ 0 by decide)] at count
      exact count
  · refine ⟨?_,?_⟩
    · have count := (S.port_counts 0).2
      rw [ite_eq_right (show (0 : Fin 2).val ≠ 1 by decide)] at count
      exact count
    · have count := (S.port_counts 1).2
      rw [ite_eq_left (show (1 : Fin 2).val = 1 from rfl)] at count
      exact count

/-- A lifted exact-cover demand is justified by one raw fiber, even for invalid raw selections. -/
theorem lift_vertex_exact (hs : 0 < s) (S : Switch h s) (x : Menu n) (R : Finset (Fin m))
    (i : Fin 3) (j : Nat)
    (low : ∀ a : Fin n, j = a.val →
      (R.filter (fun u => E u i = a)).card = if a ∈ x i then 1 else 0)
    (middle : ∀ r : Fin m, j = n+r.val → (R.filter (fun u => E u i = E r i)).card ≤ 1) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((girthLift (E := E) hs S R).filter (fun t => t i = j)).card =
      if IsActive (3*s*m) x i j then 1 else 0 := by
  classical
  let mode := phase E R
  let A := taggedMix S R mode
  let emb := encodeEmb (E := E) hs S
  let M := concreteCover (E := E) hs S
  have port0 (K : Gadget E) : partCount S A K 0 0 = Chain.bit (!(mode K)) :=
    (mix_port_counts S R mode K).1
  have port1 (K : Gadget E) : partCount S A K 0 1 = Chain.bit (mode K) :=
    (mix_port_counts S R mode K).2
  have read : taggedRead S A = R := mix_read S R mode
  change (@Finset.filter _ (fun t => t i = j) (fun _ => Classical.propDecidable _) (A.map emb)).card = _
  rw [map_tagCount]
  by_cases before : j < n
  · let a : Fin n := ⟨j,before⟩
    let wanted : Bool := decide (a ∈ x i)
    have total : (∑ u, Chain.bit (mark E i a R u)) = Chain.bit wanted := by
      rw [mark_count,low a rfl]
      by_cases yes : a ∈ x i <;> simp [wanted,Chain.bit,yes]
    have localFlow := phase_balance R i a wanted total
    have expected : @ite Nat (IsActive (3*s*m) x i a.val) (Classical.propDecidable _) 1 0 =
        Chain.bit wanted := by
      by_cases yes : a ∈ x i <;> simp [wanted,Chain.bit,active_old,yes]
    have balance : flowOf E mode i a 0 = wanted := localFlow.1
    change tagCount emb A i a.val = _
    rw [M.old_count,expected]
    simp only [port1,root_ports,balance]
  by_cases publicSlot : j < n+m
  · let r : Fin m := ⟨j-n,by omega⟩
    let q : Position E i := (positions E i).symm r
    have row_eq : rowAt E i q = r := (positions E i).apply_symm_apply r
    have label : j = n+r.val := by dsimp [r]; omega
    have own_eq : ownPort E i q = j := by rw [ownPort,row_eq,←label]
    have same : E r i = q.1 := by simpa only [row_eq] using rowAt_label E i q
    have cap : (R.filter (fun u => E u i = q.1)).card ≤ 1 := by
      simpa only [←same] using middle r label
    have total : (∑ u, Chain.bit (mark E i q.1 R u)) =
        Chain.bit (decide ((R.filter (fun u => E u i = q.1)).card = 1)) := by
      rw [mark_count]
      exact (Chain.bit_decide cap).symm
    have localFlow := phase_balance R i q.1 _ total
    have annex : m ≤ 3*s*m := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right m (show 1 ≤ 3*s by omega)
    have active : IsActive (3*s*m) x i j :=
      Or.inr ⟨by omega,publicSlot.trans_le (Nat.add_le_add_left annex n)⟩
    rw [ite_eq_left active,←own_eq,M.own_count]
    simp only [port0,port1,own_ports,next_ports,read]
    have hb := localFlow.2.2 q.2
    rw [flow_cast] at hb
    exact Chain.bit_balance_iff_node.mp hb
  by_cases privateSlot : j < n+3*s*m
  · obtain ⟨K,b,v,inside,notPort,count⟩ := M.private_every i j (by omega) privateSlot
    have active : IsActive (3*s*m) x i j := Or.inr ⟨by omega,privateSlot⟩
    rw [count A,ite_eq_left active]
    unfold partCount
    rw [mix_part]
    exact chosen_exact S _ b v inside notPort
  · have inactive : ¬ IsActive (3*s*m) x i j := by
      rintro (⟨a,_,eq⟩ | ⟨_,bad⟩)
      · exact before (eq ▸ a.isLt)
      · exact privateSlot bad
    rw [ite_eq_right inactive,tagCount]
    have empty : A.filter (fun t => emb t i = j) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro t _ eq
      exact privateSlot (eq ▸ M.bounded t i)
    rw [empty,Finset.card_empty]

end PEqualNP.ResolutionCover.HighGirth
