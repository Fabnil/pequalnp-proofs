import Mathlib

-- The PPZ coding and affine charge inequalities are from uwe-schwarz’s verified Desk 506458722970 certificate.
-- The uniform-restriction charge and tradeoff are the new assertions.

namespace PPZ

open Finset

/-- A falsifying input forces the sign of each literal, so there can be no
repeated coordinate with opposite signs. -/
private theorem clauseImage {n : ℕ} {B : Finset (Fin n × Bool)} (x : Fin n → Bool)
    (hx : ¬ ∃ l ∈ B, x l.1 = l.2) : (B.image Prod.fst).card = B.card := by
  have sign (l : Fin n × Bool) (hl : l ∈ B) : l.2 = !(x l.1) :=
    Bool.eq_not_of_ne fun h => hx ⟨l, hl, h.symm⟩
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  exact Prod.ext he ((sign a ha).trans ((congrArg (fun j => !(x j)) he).trans (sign b hb).symm))

private def neighbor {n : ℕ} (z : (Fin n → Bool) × Fin n) : Fin n → Bool :=
  Function.update z.1 z.2 (!(z.1 z.2))

end PPZ

namespace PPZ
open Finset
namespace MeanAux

variable {n : ℕ}

/-- Exchanging the two positions sends orders in which j is last on D to
orders in which i is last. Every order has a last coordinate on D. -/
private theorem lastCount (D : Finset (Fin n)) (i : Fin n) (hi : i ∈ D) :
    let P := (univ : Finset (Equiv.Perm (Fin n)))
    P.card ≤ D.card * (P.filter fun σ => ∀ j ∈ D, σ j ≤ σ i).card := by
  intro P
  let E := fun j : Fin n => P.filter (fun σ => ∀ l ∈ D, σ l ≤ σ j)
  calc
    P.card ≤ (D.biUnion E).card := by
      apply card_le_card
      intro σ hσ
      obtain ⟨j,hj,hm⟩ := exists_max_image D σ ⟨i,hi⟩
      exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hσ,hm⟩⟩
    _ ≤ D.card * (E i).card := by
      apply card_biUnion_le_card_mul
      intro j hj
      apply card_le_card_of_injOn (fun σ => (Equiv.swap i j).trans σ)
      · intro σ hσ
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        intro l hl
        have hl' : Equiv.swap i j l ∈ D := by
          rw [Equiv.swap_apply_def]
          split_ifs <;> assumption
        simpa using (mem_filter.mp hσ).2 (Equiv.swap i j l) hl'
      · intro σ _ τ _ he
        apply Equiv.ext
        intro l
        have hh := congrArg (fun ρ : Equiv.Perm (Fin n) => ρ (Equiv.swap i j l)) he
        simpa using hh

/-- The tangent at an integral exponent written without subtraction. -/
private theorem tangent (a q : ℕ) : 2^q + 2^q * a ≤ 2^a + 2^q * q := by
  by_cases h : q ≤ a
  · have hl : a-q+1 ≤ 2^(a-q) := Nat.lt_two_pow_self
    have hm := Nat.mul_le_mul_left (2^q) hl
    rw [← pow_add, Nat.add_sub_of_le h] at hm
    have ha : 2^q * a = 2^q * (a-q) + 2^q * q := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h]
    calc
      _ = 2^q * (a-q+1) + 2^q * q := by
        rw [ha, Nat.mul_add, Nat.mul_one]
        ac_rfl
      _ ≤ _ := Nat.add_le_add_right hm _
  · have hm := Nat.mul_le_mul_left (2^q) (show a + 1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm] at hm
    exact hm.trans (Nat.le_add_left _ _)


/-- Averaging the discrete tangent turns the mean number of forced bits
into a lower bound on the mean size of the free subcube. -/
private theorem expMean {α : Type} (P : Finset α) (f : α → ℕ) (q : ℕ)
    (h : q * P.card ≤ ∑ σ ∈ P, f σ) :
    P.card * 2^q ≤ ∑ σ ∈ P, 2^(f σ) := by
  have hh := sum_le_sum (s := P) fun σ _ => tangent (f σ) q
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at hh
  simp only [sum_const, nsmul_eq_mul] at hh
  have hm : P.card * (2^q * q) ≤ 2^q * ∑ σ ∈ P, f σ := by
    rw [Nat.mul_left_comm, Nat.mul_comm P.card q]
    exact Nat.mul_le_mul_left _ h
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hm _).trans hh)

/-- Coordinates whose certificate lies at or before them in the order. -/
private def forced (I : Finset (Fin n)) (D : Fin n → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  I.filter fun i => ∀ j ∈ D i, σ j ≤ σ i

/-- All assignments obtained by freely setting the coordinates F. -/
private def cube (x : Fin n → Bool) (F : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Fintype.piFinset (fun i => if i ∈ F then univ else {x i})

private theorem cubeCard (x : Fin n → Bool) (F : Finset (Fin n)) :
    (cube x F).card = 2^F.card := by
  rw [cube, Fintype.card_piFinset]
  calc
    _ = ∏ i : Fin n, if i ∈ F then 2 else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ F <;> simp [h]
    _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]

private theorem fixedBit {x z : Fin n → Bool} {F : Finset (Fin n)}
    (hz : z ∈ cube x F) {i : Fin n} (hi : i ∉ F) : z i = x i := by
  simpa [hi] using (Fintype.mem_piFinset.mp hz i)

/-- In a fixed order, the first place where two words differ cannot be
forced for either. Their free subcubes are therefore disjoint. -/
private theorem fixedOrder (S : Finset (Fin n → Bool))
    (I : (Fin n → Bool) → Finset (Fin n))
    (D : (Fin n → Bool) → Fin n → Finset (Fin n))
    (hd : ∀ x ∈ S, ∀ i ∈ I x, ∀ y ∈ S,
      (∀ j ∈ D x i, j ≠ i → x j = y j) → x i = y i)
    (σ : Equiv.Perm (Fin n)) :
    (∑ x ∈ S, 2^(forced (I x) (D x) σ).card) ≤ 2^n := by
  let F := fun x => forced (I x) (D x) σ
  let C := fun x => cube x (F x)
  have notForced (x y : Fin n → Bool) (hx : x ∈ S) (hy : y ∈ S) (i : Fin n)
      (hxy : x i ≠ y i) (he : ∀ j, σ j < σ i → x j = y j) : i ∉ F x := by
    intro hi
    obtain ⟨hi, hlast⟩ := mem_filter.mp hi
    apply hxy
    apply hd x hx i hi y hy
    intro j hj hji
    apply he
    exact lt_of_le_of_ne (hlast j hj) (fun h => hji (σ.injective h))
  have disj : (S : Set (Fin n → Bool)).PairwiseDisjoint C := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro z hz hz'
    have hn : (univ.filter (fun i => x i ≠ y i)).Nonempty := by
      obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, x i = y i from fun h => hxy (funext h))
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image _ σ hn
    have hne := (mem_filter.mp hi).2
    have he (j : Fin n) (hj : σ j < σ i) : x j = y j := by
      by_contra h
      exact (not_lt_of_ge (hmin j (mem_filter.mpr ⟨mem_univ _,h⟩))) hj
    have hxi := notForced x y hx hy i hne he
    have hyi := notForced y x hy hx i (Ne.symm hne) (fun j h => (he j h).symm)
    exact hne ((fixedBit hz hxi).symm.trans (fixedBit hz' hyi))
  calc
    _ = (S.biUnion C).card := by
      rw [card_biUnion disj]
      exact sum_congr rfl fun x _ => (cubeCard x (F x)).symm
    _ ≤ Fintype.card (Fin n → Bool) := card_le_univ _
    _ = 2^n := by rw [Fintype.card_pi_const, Fintype.card_bool]

/-- Integer reciprocal estimate. If a width-w event occurs c times in P
orders, w*c ≥ P gives a linear lower bound in w with slope at k. -/
private theorem reciprocal (k : ℕ) {P w c : ℕ} (h : P ≤ w*c) :
    2 * (k * P) ≤ k^2 * c + w * P := by
  apply two_mul_le_add_of_sq_le_mul (Nat.zero_le _) (Nat.zero_le _)
  calc
    (k * P)^2 = k^2 * (P * P) := by rw [mul_pow, pow_two P]
    _ ≤ k^2 * ((w*c) * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = k^2 * c * (w * P) := by ac_rfl

private theorem rowMass (k : ℕ) (D : Fin n → Finset (Fin n)) (hd : ∀ i, i ∈ D i) :
    let P := (univ : Finset (Equiv.Perm (Fin n)))
    n * (2 * (k * P.card)) ≤
      k^2 * (∑ σ ∈ P, (forced univ D σ).card) + (∑ i, (D i).card) * P.card := by
  intro P
  have h := sum_le_sum (s := univ) fun i _ => reciprocal k (lastCount (D i) i (hd i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at h
  have he : (∑ i, (P.filter fun σ => ∀ j ∈ D i, σ j ≤ σ i).card) =
      ∑ σ ∈ P, (forced univ D σ).card := by
    simp only [forced, card_filter]
    rw [sum_comm]
  rw [← he]
  exact h

private theorem totalMass {k q : ℕ} (S : Finset (Fin n → Bool))
    (D : (Fin n → Bool) → Fin n → Finset (Fin n))
    (hk : 0 < k) (hq : k*q ≤ n)
    (hw : (∑ x ∈ S, ∑ i, (D x i).card) ≤ S.card*n*k)
    (hd : ∀ x ∈ S, ∀ i, i ∈ D x i) :
    let P := (univ : Finset (Equiv.Perm (Fin n)))
    q * (S.card * P.card) ≤ ∑ x ∈ S, ∑ σ ∈ P, (forced univ (D x) σ).card := by
  intro P
  have h := sum_le_sum (s := S) (fun x hx => rowMass k (D x) (hd x hx))
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  let W := S.card * n * k * P.card
  let Z := k^2 * (∑ x ∈ S, ∑ σ ∈ P, (forced univ (D x) σ).card)
  have hb : W + W ≤ Z + W := by
    calc
      _ = S.card * (n * (2 * (k * P.card))) := by
        rw [← two_mul]
        unfold W
        ac_rfl
      _ ≤ Z + (∑ x ∈ S, ∑ i, (D x i).card) * P.card := h
      _ ≤ Z + W := Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k^2 from Nat.pow_pos hk)
  calc
    _ = S.card * (k*q) * k * P.card := by rw [pow_two]; ac_rfl
    _ ≤ W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq))
    _ ≤ Z := Nat.le_of_add_le_add_right hb

private theorem fiberOrder {α : Type} [DecidableEq α] (S : Finset (Fin n → Bool))
    (G : (Fin n → Bool) → α) (D : (Fin n → Bool) → Fin n → Finset (Fin n))
    (hD : ∀ x ∈ S, ∀ i, i ∈ D x i ∧ ∀ y ∈ S, G y = G x →
      (∀ j ∈ D x i, j ≠ i → x j = y j) → x i = y i)
    (σ : Equiv.Perm (Fin n)) :
    (∑ x ∈ S, 2^(forced univ (D x) σ).card) ≤ (S.image G).card * 2^n := by
  calc
    _ = ∑ g ∈ S.image G, ∑ x ∈ S with G x = g, 2^(forced univ (D x) σ).card := by
      symm
      apply sum_fiberwise_of_maps_to
      exact fun x hx => mem_image_of_mem G hx
    _ ≤ ∑ _g ∈ S.image G, 2^n := by
      apply sum_le_sum
      intro g _
      refine fixedOrder (S.filter fun x => G x = g) (fun _ => univ) D ?_ σ
      intro x hx i _ y hy
      obtain ⟨hx,hxg⟩ := mem_filter.mp hx
      obtain ⟨hy,hyg⟩ := mem_filter.mp hy
      exact (hD x hx i).2 y hy (hyg.trans hxg.symm)
    _ = _ := by simp

end MeanAux

/-- A mean width bound suffices even when the determining coordinates
only determine a bit among words with the same value of G. -/
theorem meanForcing {n k q : ℕ} {α : Type} [DecidableEq α] (S : Finset (Fin n → Bool))
    (G : (Fin n → Bool) → α) (D : (Fin n → Bool) → Fin n → Finset (Fin n))
    (hk : 0 < k) (hq : k*q ≤ n)
    (hw : (∑ x ∈ S, ∑ i, (D x i).card) ≤ S.card*n*k)
    (hD : ∀ x ∈ S, ∀ i, i ∈ D x i ∧ ∀ y ∈ S, G y = G x →
      (∀ j ∈ D x i, j ≠ i → x j = y j) → x i = y i) :
    S.card * 2^q ≤ (S.image G).card * 2^n := by
  let P := (univ : Finset (Equiv.Perm (Fin n)))
  let f := fun z : (Fin n → Bool) × Equiv.Perm (Fin n) =>
    (MeanAux.forced univ (D z.1) z.2).card
  have hp : 0 < P.card := card_pos.mpr ⟨Equiv.refl _, mem_univ _⟩
  have hmass : q * (S ×ˢ P).card ≤ ∑ z ∈ S ×ˢ P, f z := by
    rw [card_product, sum_product]
    exact MeanAux.totalMass S D hk hq hw (fun x hx i => (hD x hx i).1)
  have he := MeanAux.expMean (S ×ˢ P) f q hmass
  rw [card_product, sum_product] at he
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = (S.card * P.card) * 2^q := by ac_rfl
    _ ≤ ∑ x ∈ S, ∑ σ ∈ P, 2^(f (x,σ)) := he
    _ = ∑ σ ∈ P, ∑ x ∈ S, 2^(f (x,σ)) := sum_comm
    _ ≤ ∑ _σ ∈ P, (S.image G).card * 2^n :=
      sum_le_sum fun σ _ => MeanAux.fiberOrder S G D hD σ
    _ = _ := by simp [Nat.mul_comm P.card]

end PPZ

namespace PPZ

open Finset

/-- A truncated affine lower bound, normalized at width k. For smaller
distances the extra factor w accounts for the choice of the flipped bit. -/
private theorem tangent (d k w : ℕ) (hk : 3 ≤ k) :
    (if 3 ≤ d then 1 else w) * ((w+2-k) * 2^k) ≤
      2 * (if 3 ≤ d then 1 else k) * 2^w := by
  rcases lt_or_ge w k with hw | hw
  · by_cases he : k = w+1
    · subst k
      rw [show w+2-(w+1) = 1 by omega, pow_succ, one_mul]
      by_cases hd : 3 ≤ d
      · simp only [ite_eq_left hd]
        exact le_of_eq (by ring)
      · simp only [ite_eq_right hd]
        nlinarith only [Nat.zero_le (2^w)]
    · rw [show w+2-k = 0 by omega, zero_mul, mul_zero]
      exact Nat.zero_le _
  induction w, hw using Nat.le_induction with
  | base =>
    rw [show k+2-k = 2 by omega]
    exact le_of_eq (by ring)
  | succ w hw ih =>
    have step : (if 3 ≤ d then 1 else w+1) * (w+1+2-k) ≤
        2 * (if 3 ≤ d then 1 else w) * (w+2-k) := by
      by_cases hd : 3 ≤ d
      · simp only [ite_eq_left hd]
        omega
      · simp only [ite_eq_right hd]
        by_cases he : w = k
        · subst w
          rw [show k+1+2-k = 3 by omega, show k+2-k = 2 by omega]
          omega
        · have h₁ : 3*(w+1) ≤ 4*w := by omega
          have h₂ : 3*(w+1+2-k) ≤ 4*(w+2-k) := by omega
          nlinarith only [Nat.mul_le_mul h₁ h₂, Nat.zero_le (w*(w+2-k))]
    rw [pow_succ]
    nlinarith only [ih, Nat.mul_le_mul_right (2^k) step]

private theorem chargeLower {α : Type} (T : Finset α) (w : α → ℕ) (k : ℕ)
    (hw : T.card*k ≤ ∑ z ∈ T, w z) :
    T.card * 2 * 2^k ≤ ∑ z ∈ T, (w z + 2 - k) * 2^k := by
  have e := sum_le_sum (s := T) (fun z _ =>
    (show w z + 2 ≤ (w z + 2 - k) + k by omega))
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at e
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem clauseWidth {n : ℕ} (A : Finset (Fin n × Bool)) (x : Fin n → Bool)
    (hx : ¬ ∃ l ∈ A, x l.1 = l.2) : A.card ≤ n := by
  have sign (l : Fin n × Bool) (hl : l ∈ A) : l.2 = !(x l.1) :=
    Bool.eq_not_of_ne fun h => hx ⟨l, hl, h.symm⟩
  refine le_trans (b := (univ : Finset (Fin n)).card) ?_ (by simp)
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
  intro a ha b hb he
  exact Prod.ext he ((sign a ha).trans ((congrArg (fun j => !(x j)) he).trans (sign b hb).symm))

end PPZ

namespace PPZ

open Finset

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Clause (n : ℕ) := Finset (Fin n × Bool)
abbrev Circuit (n : ℕ) := Finset (Finset (Clause n))

/-- Every restriction to at most t coordinates has at most its uniform share. -/
def UniformRestrictions {n : ℕ} (S : Finset (Word n)) (t : ℕ) : Prop :=
  ∀ (J : Finset (Fin n)) (p : Word n), J.card ≤ t →
    (S.filter fun x => ∀ i ∈ J, x i = p i).card * 2^J.card ≤ S.card

def criticalPairs {n : ℕ} (S : Finset (Word n)) (A : Clause n) :
    Finset (Word n × Fin n) :=
  (S ×ˢ (univ : Finset (Fin n))).filter fun z =>
    (∃ l ∈ A, z.1 l.1 = l.2) ∧ ¬ ∃ l ∈ A, neighbor z l.1 = l.2

theorem pattern_pair_bound {n R : ℕ} {S : Finset (Word n)} (A : Clause n)
    (cap : ∀ p : Word n, (S.filter fun x => ∀ i ∈ A.image Prod.fst, x i = p i).card * R ≤ S.card) :
    (criticalPairs S A).card * R ≤ A.card * S.card := by
  classical
  let G := criticalPairs S A
  let J := A.image Prod.fst
  change G.card * _ ≤ _
  by_cases empty : G = ∅
  · simp [empty]
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr empty
  have falseAt (p : Word n × Fin n) (hp : p ∈ G) :
      ¬ ∃ l ∈ A, neighbor p l.1 = l.2 := (mem_filter.mp hp).2.2
  have hJ : J.card = A.card := clauseImage (neighbor z) (falseAt z hz)
  let P := fun i : Fin n => S.filter (fun x =>
    ∀ j ∈ J, x j = neighbor (neighbor z, i) j)
  let Q := fun i : Fin n => (P i).image (fun x => (x,i))
  have sub : G ⊆ J.biUnion Q := by
    intro p hp
    obtain ⟨l, hl, he⟩ := (mem_filter.mp hp).2.1
    have eq : l.1 = p.2 := by
      by_contra! h
      exact falseAt p hp ⟨l,hl,(Function.update_of_ne h _ _).trans he⟩
    have pi : p.2 ∈ J := mem_image.mpr ⟨l,hl,eq⟩
    refine mem_biUnion.mpr ⟨p.2, pi, mem_image.mpr ⟨p.1, ?_, rfl⟩⟩
    refine mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, ?_⟩
    intro j hj
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
    have fixed (q : Word n × Fin n) (hq : q ∈ G) : neighbor q m.1 = !m.2 :=
      Bool.eq_not_of_ne fun hm' => falseAt q hq ⟨m,hm,hm'⟩
    have both : neighbor p m.1 = neighbor z m.1 := (fixed p hp).trans (fixed z hz).symm
    by_cases hh : m.1 = p.2
    · simp only [neighbor, hh, Function.update_self] at both ⊢
      simpa using both
    · simpa [neighbor, Function.update_of_ne hh] using both
  have hc (i : Fin n) : (Q i).card * R ≤ S.card := by
    have hp : (Q i).card ≤ (P i).card := card_image_le
    exact (Nat.mul_le_mul_right _ hp).trans (cap (neighbor (neighbor z,i)))
  calc
    G.card*R ≤ (J.biUnion Q).card*R := Nat.mul_le_mul_right _ (card_le_card sub)
    _ ≤ (∑ i ∈ J, (Q i).card)*R := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ i ∈ J, (Q i).card*R := by rw [Finset.sum_mul]
    _ ≤ ∑ _i ∈ J, S.card := sum_le_sum (fun i _ => hc i)
    _ = A.card*S.card := by simp [hJ]

theorem uniform_pair_bound {n t : ℕ} {S : Finset (Word n)} (u : UniformRestrictions S t)
    (A : Clause n) :
    (criticalPairs S A).card * 2^(min A.card t) ≤ A.card * S.card := by
  classical
  by_cases empty : criticalPairs S A = ∅
  · simp [empty]
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr empty
  let J := A.image Prod.fst
  have hJ : J.card = A.card := clauseImage (neighbor z) (mem_filter.mp hz).2.2
  let w := min A.card t
  obtain ⟨I, hIJ, hI⟩ := exists_subset_card_eq (show w ≤ J.card by
    rw [hJ]; exact min_le_left _ _)
  apply pattern_pair_bound
  intro p
  have hu := u I p (show I.card ≤ t by rw [hI]; exact min_le_right _ _)
  rw [hI] at hu
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans hu
  intro x hx
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, fun i hi => hx.2 i (hIJ hi)⟩

theorem uniform_charge_bound {n t k : ℕ} {S : Finset (Word n)}
    (u : UniformRestrictions S t) (hk : 3 ≤ k)
    (hwide : n*(n+2)*2^k ≤ 2*k*2^t) (A : Clause n) :
    (criticalPairs S A).card*((A.card+2-k)*2^k) ≤ 2*k*S.card := by
  classical
  by_cases empty : criticalPairs S A = ∅
  · simp [empty]
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr empty
  have hw := clauseWidth A (neighbor z) (mem_filter.mp hz).2.2
  let w := A.card
  let a := min w t
  let c := (w+2-k)*2^k
  have hcharge : w*c ≤ 2*k*2^a := by
    rcases le_or_gt w t with ht | ht
    · have ht' := tangent 2 k w hk
      simpa [a, min_eq_left ht, c] using ht'
    · have hm : w*(w+2-k) ≤ n*(n+2) := Nat.mul_le_mul hw (by omega)
      have hn := Nat.mul_le_mul_right (2^k) hm
      simpa [a, min_eq_right (le_of_lt ht), c, ← Nat.mul_assoc] using hn.trans hwide
  change (criticalPairs S A).card*c ≤ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos a)
  calc
    (criticalPairs S A).card*c*2^a = ((criticalPairs S A).card*2^a)*c := by ac_rfl
    _ ≤ (w*S.card)*c := Nat.mul_le_mul_right _ (uniform_pair_bound u A)
    _ = (w*c)*S.card := by ac_rfl
    _ ≤ (2*k*2^a)*S.card := Nat.mul_le_mul_right _ hcharge
    _ = (2*k*S.card)*2^a := by ac_rfl

theorem mean_charge {n k c : ℕ} {S : Finset (Word n)}
    (B : Word n → Fin n → Clause n) (W : Finset (Clause n))
    (hs : 0 < S.card)
    (bound : ∀ A : Clause n, (criticalPairs S A).card*((A.card+2-k)*2^k) ≤ 2*c*S.card)
    (hb : ∀ x ∈ S, ∀ i, B x i ∈ W ∧ (x,i) ∈ criticalPairs S (B x i))
    (hw : S.card*n*k ≤ ∑ x ∈ S, ∑ i, (B x i).card) :
    n*2^k ≤ c*W.card := by
  classical
  let T := S ×ˢ (univ : Finset (Fin n))
  let f := fun z : Word n × Fin n => B z.1 z.2
  let cost := fun A : Clause n => (A.card+2-k)*2^k
  have ht : T.card = S.card*n := by simp [T]
  have hmean : T.card*k ≤ ∑ z ∈ T, (f z).card := by
    rw [ht]
    simpa only [T, sum_product, f] using hw
  have hlo : T.card*2*2^k ≤ ∑ z ∈ T, cost (f z) :=
    chargeLower T (fun z => (f z).card) k hmean
  have hmap (z) (hz : z ∈ T) : f z ∈ W :=
    (hb z.1 (mem_product.mp hz).1 z.2).1
  have hhi : (∑ z ∈ T, cost (f z)) ≤ W.card * (2*c*S.card) := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmap cost]
    calc
      _ ≤ ∑ _A ∈ W, 2*c*S.card := by
        refine sum_le_sum (fun A _ => ?_)
        rw [sum_const, smul_eq_mul]
        refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans
          (bound A)
        intro z hz
        obtain ⟨htz, e⟩ := mem_filter.mp hz
        rw [← e]
        exact (hb z.1 (mem_product.mp htz).1 z.2).2
      _ = _ := by simp
  rw [ht] at hlo
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*S.card by omega)
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hlo.trans hhi

theorem tradeoff_from_charge {n k q c : ℕ} (S : Finset (Word n)) (C : Circuit n)
    (hs : 0 < S.card) (hk : 3 ≤ k) (hq : k*q ≤ n)
    (bound : ∀ A : Clause n, (criticalPairs S A).card*((A.card+2-k)*2^k) ≤ 2*c*S.card)
    (isolated : ∀ x ∈ S, ∀ i, neighbor (x,i) ∉ S)
    (rep : ∀ x, (∃ A ∈ C, ∀ B ∈ A, ∃ l ∈ B, x l.1 = l.2) ↔ x ∈ S) :
    S.card*2^q ≤ C.card*2^n ∨ n*2^k ≤ c*(C.biUnion id).card := by
  classical
  have hg (x : Word n) (hx : x ∈ S) := (rep x).mpr hx
  choose! G hg sat using hg
  have witness (x : Word n) (hx : x ∈ S) (i : Fin n) :
      ∃ B ∈ G x, ¬ ∃ l ∈ B, neighbor (x,i) l.1 = l.2 := by
    by_contra! h
    exact isolated x hx i ((rep (neighbor (x,i))).mp ⟨G x,hg x hx,h⟩)
  choose! B hb bad using witness
  rcases le_total (∑ x ∈ S, ∑ i, (B x i).card) (S.card*n*k) with small | large
  · left
    let D := fun x i => (B x i).image Prod.fst
    have hw : (∑ x ∈ S, ∑ i, (D x i).card) ≤ S.card*n*k :=
      le_trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_image_le) small
    have hsub : S.image G ⊆ C := by
      intro A hA
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
      exact hg x hx
    refine le_trans (meanForcing S G D (by omega) hq hw ?_)
      (Nat.mul_le_mul_right _ (card_le_card hsub))
    intro x hx i
    have cbad := bad x hx i
    constructor
    · obtain ⟨⟨j,b⟩,hj,he⟩ := sat x hx (B x i) (hb x hx i)
      refine mem_image.mpr ⟨(j,b),hj,?_⟩
      change j = i
      by_contra hji
      exact cbad ⟨(j,b),hj,(Function.update_of_ne hji _ _).trans he⟩
    · intro y hy hG hagree
      obtain ⟨⟨j,b⟩,hj,he⟩ := sat y hy (B x i) (by rw [hG]; exact hb x hx i)
      change y j = b at he
      by_contra hne
      refine cbad ⟨(j,b),hj,?_⟩
      change Function.update x i (!(x i)) j = b
      by_cases hji : j = i
      · subst j
        have hflip : (!(x i)) = y i := (Bool.eq_not_of_ne (Ne.symm hne)).symm
        rw [Function.update_self, hflip, he]
      · have hm : j ∈ D x i := mem_image.mpr ⟨(j,b),hj,rfl⟩
        rw [Function.update_of_ne hji, hagree j hm hji, he]
  · right
    refine mean_charge B (C.biUnion id) hs bound ?_ large
    intro x hx i
    exact ⟨mem_biUnion.mpr ⟨G x,hg x hx,hb x hx i⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_univ _⟩,sat x hx _ (hb x hx i),bad x hx i⟩⟩

theorem uniform_tradeoff {n k q t : ℕ} (S : Finset (Word n)) (C : Circuit n)
    (hs : 0 < S.card) (hk : 3 ≤ k) (hq : k*q ≤ n)
    (u : UniformRestrictions S t) (hwide : n*(n+2)*2^k ≤ 2*k*2^t)
    (isolated : ∀ x ∈ S, ∀ i, Function.update x i (!(x i)) ∉ S)
    (rep : ∀ x, (∃ A ∈ C, ∀ B ∈ A, ∃ l ∈ B, x l.1 = l.2) ↔ x ∈ S) :
    S.card*2^q ≤ C.card*2^n ∨ n*2^k ≤ k*(C.biUnion id).card :=
  tradeoff_from_charge S C hs hk hq (uniform_charge_bound u hk hwide) isolated rep

theorem tradeoff_from_pattern_bound {n k q c : ℕ}
    (S : Finset (Word n)) (C : Circuit n) (R : ℕ → ℕ)
    (hs : 0 < S.card) (hk : 3 ≤ k) (hq : k*q ≤ n)
    (cap : ∀ (J : Finset (Fin n)) (p : Word n),
      (S.filter fun x => ∀ i ∈ J, x i = p i).card * R J.card ≤ S.card)
    (scalar : ∀ w ≤ n, 0 < R w ∧ w*((w+2-k)*2^k) ≤ 2*c*R w)
    (isolated : ∀ x ∈ S, ∀ i, Function.update x i (!(x i)) ∉ S)
    (rep : ∀ x, (∃ A ∈ C, ∀ B ∈ A, ∃ l ∈ B, x l.1 = l.2) ↔ x ∈ S) :
    S.card*2^q ≤ C.card*2^n ∨ n*2^k ≤ c*(C.biUnion id).card := by
  classical
  refine tradeoff_from_charge S C hs hk hq (fun A => ?_) isolated rep
  by_cases empty : criticalPairs S A = ∅
  · simp [empty]
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr empty
  have hf : ¬ ∃ l ∈ A, neighbor z l.1 = l.2 := (mem_filter.mp hz).2.2
  have hJ := clauseImage (neighbor z) hf
  obtain ⟨hr, hw⟩ := scalar A.card (clauseWidth A (neighbor z) hf)
  have bound : (criticalPairs S A).card * R A.card ≤ A.card * S.card := by
    refine pattern_pair_bound A (fun p => ?_)
    simpa only [hJ] using cap (A.image Prod.fst) p
  let cost := (A.card+2-k)*2^k
  apply Nat.le_of_mul_le_mul_right _ hr
  calc
    (criticalPairs S A).card*cost*R A.card = ((criticalPairs S A).card*R A.card)*cost := by ac_rfl
    _ ≤ (A.card*S.card)*cost := Nat.mul_le_mul_right _ bound
    _ = (A.card*cost)*S.card := by ac_rfl
    _ ≤ (2*c*R A.card)*S.card := Nat.mul_le_mul_right _ hw
    _ = (2*c*S.card)*R A.card := by ac_rfl

end PPZ
