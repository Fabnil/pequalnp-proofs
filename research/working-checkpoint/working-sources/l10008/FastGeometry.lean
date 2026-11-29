namespace RectangleJointInput

open Finset

private abbrev rowMask (p : Fin 31) := RectangleReadPairs.rows.getD p.val 0

private def colMask (p : Fin 31) : ℕ :=
  ([184551458, 369102916, 738205832, 1476411664, 805339681, 1610679362, 1073875077, 266507, 533014, 1066028, 2132056, 4264112, 8528224, 17056448, 34112896, 68225792, 136451584, 272903168, 545806336, 1091612672, 35741697, 71483394, 142966788, 285933576, 571867152, 1143734304, 139984961, 279969922, 559939844, 1119879688, 92275729] : List ℕ).getD p.val 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem transposed : ∀ p l : Fin 31, (colMask l).testBit p.val = (rowMask p).testBit l.val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem rowPair : ∀ p q : Fin 31, p ≠ q →
    (rowMask p &&& rowMask q) = 2^(rowMask p &&& rowMask q).log2 ∧
    (rowMask p &&& rowMask q).log2 < 31 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem colPair : ∀ p q : Fin 31, p ≠ q →
    (colMask p &&& colMask q) = 2^(colMask p &&& colMask q).log2 ∧
    (colMask p &&& colMask q).log2 < 31 := by
  decide +kernel

private theorem pair_count (f : Fin 31 → ℕ)
    (valid : ∀ p q, p ≠ q → (f p &&& f q) = 2^(f p &&& f q).log2 ∧ (f p &&& f q).log2 < 31)
    (p q : Fin 31) (ne : p ≠ q) :
    (univ.filter (fun l : Fin 31 => (f p).testBit l.val = true ∧ (f q).testBit l.val = true)).card = 1 := by
  obtain ⟨pow,within⟩ := valid p q ne
  let single : Fin 31 := ⟨(f p &&& f q).log2,within⟩
  apply card_eq_one.mpr
  refine ⟨single,Finset.ext fun l => ?_⟩
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  have hit : ((f p &&& f q).testBit l.val = true) ↔ l = single := by
    rw [pow,Nat.testBit_two_pow,decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩
  rw [Nat.testBit_land,Bool.and_eq_true] at hit
  exact hit

theorem rowJoin (p q : Fin 31) (ne : p ≠ q) :
    (univ.filter (fun l => RectangleReadPairs.incident p l ∧ RectangleReadPairs.incident q l)).card = 1 :=
  pair_count rowMask rowPair p q ne

theorem colJoin (p q : Fin 31) (ne : p ≠ q) :
    (univ.filter (fun l => RectangleReadPairs.incident l p ∧ RectangleReadPairs.incident l q)).card = 1 := by
  have eq : (univ.filter (fun l => RectangleReadPairs.incident l p ∧ RectangleReadPairs.incident l q)) =
      (univ.filter (fun l : Fin 31 => (colMask p).testBit l.val = true ∧
        (colMask q).testBit l.val = true)) := by
    apply Finset.ext
    intro l
    constructor
    · intro h
      obtain ⟨_,hp,hq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,(transposed l p).trans hp,(transposed l q).trans hq⟩
    · intro h
      obtain ⟨_,hp,hq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,(transposed l p).symm.trans hp,(transposed l q).symm.trans hq⟩
  rw [eq]
  exact pair_count colMask colPair p q ne

end RectangleJointInput
