import Weighting

namespace PEqualNP.WeightedMatching

open PEqualNP.Outside.L_meta_61145
open scoped BigOperators

variable {n p h s : Nat} {E : Fin p → Fin 3 → Fin n}

noncomputable def validCovers (B : Finset Triple) (q : Nat) (x : Menu n) :
    Finset (Finset Triple) := by
  classical
  exact B.powerset.filter (BoardValid q x)

theorem mem_validCovers {B : Finset Triple} {q : Nat} {x : Menu n} {W : Finset Triple} :
    W ∈ validCovers B q x ↔ W ⊆ B ∧ BoardValid q x W := by
  classical
  simp [validCovers]

noncomputable def oldCovers (E : Fin p → Fin 3 → Fin n) (x : Menu n) :
    Finset (Finset (Fin p)) := by
  classical
  exact Finset.univ.filter (Old E x)

theorem mem_oldCovers {x : Menu n} {R : Finset (Fin p)} :
    R ∈ oldCovers E x ↔ Old E x R := by
  classical
  simp [oldCovers]

noncomputable def highGirthBoard (hs : 0 < s) (K : Switch h s)
    (E : Fin p → Fin 3 → Fin n) : Finset Triple :=
  boardOf (encodeEmb (E := E) hs K)

def diagonalMark (n p : Nat) : Fin p ↪ Triple :=
  ⟨diagonal n,diag_inj n⟩

theorem diagonal_board_mem (hs : 0 < s) (K : Switch h s) (E : Fin p → Fin 3 → Fin n)
    (r : Fin p) : diagonalMark n p r ∈ highGirthBoard hs K E :=
  Finset.mem_map.mpr ⟨Sum.inr r,Finset.mem_univ _,rfl⟩

theorem marked_diagonal (W : Finset Triple) :
    markedIn (diagonalMark n p) W = readBoard n p W := by
  classical
  ext r
  rw [mem_markedIn]
  simp [readBoard,diagonalMark]
  rfl

/-- Reading the marked diagonal rows is a bijection of entire cover families. -/
noncomputable def highGirthCoverEquiv (hs : 0 < s) (K : Switch h s)
    (E : Fin p → Fin 3 → Fin n) (x : Menu n) :
    ↥(validCovers (highGirthBoard hs K E) (3*s*p) x) ≃ ↥(oldCovers E x) := by
  classical
  let B := highGirthBoard hs K E
  have correctness := all_covers (concreteCover (E := E) hs K) hs (fun _ => rfl) x
  let read (W : ↥(validCovers B (3*s*p) x)) : ↥(oldCovers E x) :=
    ⟨readBoard n p W.val,mem_oldCovers.mpr
      ((correctness.2 W.val (mem_validCovers.mp W.property).1
        (mem_validCovers.mp W.property).2).1)⟩
  refine Equiv.ofBijective read ⟨?_,?_⟩
  · intro W Z eq
    have eqRead : readBoard n p W.val = readBoard n p Z.val := congrArg Subtype.val eq
    obtain ⟨W₀,_,one⟩ := correctness.1 _
      (mem_oldCovers.mp (read W).property)
    have wt := mem_validCovers.mp W.property
    have zt := mem_validCovers.mp Z.property
    exact Subtype.ext ((one W.val ⟨wt.1,wt.2,rfl⟩).trans
      (one Z.val ⟨zt.1,zt.2,eqRead.symm⟩).symm)
  · intro R
    obtain ⟨W,hw,_⟩ := correctness.1 R.val (mem_oldCovers.mp R.property)
    exact ⟨⟨W,mem_validCovers.mpr ⟨hw.1,hw.2.1⟩⟩,Subtype.ext hw.2.2⟩

@[simp] theorem highGirthCoverEquiv_read (hs : 0 < s) (K : Switch h s)
    (E : Fin p → Fin 3 → Fin n) (x : Menu n)
    (W : ↥(validCovers (highGirthBoard hs K E) (3*s*p) x)) :
    (highGirthCoverEquiv hs K E x W).val = readBoard n p W.val := rfl

noncomputable def weightSum {A : Type*} [CommSemiring A]
    (B : Finset Triple) (q : Nat) (x : Menu n) (w : Triple → A) : A :=
  ∑ W ∈ validCovers B q x, ∏ t ∈ W, w t

/-- Setting unmarked weights to one retains every original cover monomial exactly once. -/
theorem high_girth_weight_sum {A : Type*} [CommSemiring A]
    (hs : 0 < s) (K : Switch h s) (E : Fin p → Fin 3 → Fin n)
    (x : Menu n) (w : Fin p → A) :
    weightSum (highGirthBoard hs K E) (3*s*p) x (extendWeight (diagonalMark n p) w) =
      ∑ S ∈ oldCovers E x, ∏ r ∈ S, w r := by
  classical
  unfold weightSum
  rw [← Finset.sum_attach (validCovers _ _ _),← Finset.sum_attach (oldCovers E x),
    ← Finset.univ_eq_attach,← Finset.univ_eq_attach]
  apply Fintype.sum_equiv (highGirthCoverEquiv hs K E x)
  intro W
  rw [prod_extendWeight,marked_diagonal,highGirthCoverEquiv_read]

noncomputable def boardWeight {A : Type*} [One A] (B : Finset Triple) (w : ↥B → A)
    (t : Triple) : A := by
  classical
  exact if ht : t ∈ B then w ⟨t,ht⟩ else 1

noncomputable def coverPolynomial (R : Type*) [CommSemiring R]
    (B : Finset Triple) (q : Nat) (x : Menu n) : MvPolynomial ↥B R :=
  weightSum B q x (boardWeight B MvPolynomial.X)

theorem coverPolynomial_subst {R α : Type*} [CommSemiring R]
    (B : Finset Triple) (q : Nat) (x : Menu n) (w : ↥B → MvPolynomial α R) :
    MvPolynomial.bind₁ w (coverPolynomial R B q x) = weightSum B q x (boardWeight B w) := by
  classical
  have atTriple (t : Triple) :
      MvPolynomial.bind₁ w (boardWeight B MvPolynomial.X t) = boardWeight B w t := by
    by_cases member : t ∈ B <;> simp [boardWeight,member,MvPolynomial.bind₁_X_right]
  simp only [coverPolynomial,weightSum,map_sum,map_prod,atTriple]

theorem weightSum_eq_on_board {A : Type*} [CommSemiring A]
    (B : Finset Triple) (q : Nat) (x : Menu n) {w w' : Triple → A}
    (agree : ∀ t ∈ B, w t = w' t) :
    weightSum B q x w = weightSum B q x w' := by
  apply Finset.sum_congr rfl
  intro W cover
  apply Finset.prod_congr rfl
  intro t ht
  exact agree t ((mem_validCovers.mp cover).1 ht)

theorem coverPolynomial_marked_subst {R α : Type*} [CommSemiring R]
    (B : Finset Triple) (q : Nat) (x : Menu n) (mark : α ↪ Triple) :
    MvPolynomial.bind₁ (fun t : ↥B => extendWeight mark (MvPolynomial.X (R := R)) t.val)
        (coverPolynomial R B q x) =
      weightSum B q x (extendWeight mark (MvPolynomial.X (R := R))) := by
  rw [coverPolynomial_subst]
  apply weightSum_eq_on_board
  intro t ht
  rw [boardWeight,dite_eq_left ht]

/-- The polynomial projection preserves coefficients for any fixed old menu. -/
theorem high_girth_polynomial_projection (R : Type*) [CommSemiring R]
    (hs : 0 < s) (K : Switch h s) (E : Fin p → Fin 3 → Fin n) (x : Menu n) :
    let B := highGirthBoard hs K E
    MvPolynomial.bind₁ (fun t : ↥B => extendWeight (diagonalMark n p)
        (MvPolynomial.X (R := R)) t.val)
      (coverPolynomial R B (3*s*p) x) =
      ∑ W ∈ oldCovers E x, ∏ r ∈ W, MvPolynomial.X r :=
  (coverPolynomial_marked_subst _ _ x _).trans (high_girth_weight_sum hs K E x MvPolynomial.X)


end PEqualNP.WeightedMatching
