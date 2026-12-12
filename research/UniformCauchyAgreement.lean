import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

namespace CauchyAgreement.RealizationAux

private theorem avoid {α : Type} [Finite α] (f : α → ℚ) : ∃ q : ℚ, ∀ i, q ≠ f i := by
  obtain ⟨q,hq⟩ := (Set.finite_range f).exists_notMem
  exact ⟨q,fun i h => hq ⟨i,h.symm⟩⟩

end CauchyAgreement.RealizationAux

open CauchyAgreement.RealizationAux

theorem CauchyAgreement.rational_realization :
    ∀ (m n : ℕ) (a s : Fin m → ℚ) (x y : Fin n → ℚ),
      (∀ i j, i ≠ j → a i ≠ a j ∨ s i ≠ s j) →
      (∀ j k, j ≠ k → x j ≠ x k ∨ y j ≠ y k) →
      ∃ (p f : Fin m → ℚ) (q g : Fin n → ℚ),
        Function.Injective p ∧ Function.Injective q ∧ (∀ i j, p i ≠ q j) ∧
        ∀ i j, (1 / (p i - q j) = f i * g j ↔ y j = a i + s i * x j) := by
  intro m n a s x y lines points
  let F : Fin n ⊕ (Fin m × Fin m) → ℚ
    | .inl j => x j
    | .inr (i,k) => (a k - a i) / (s i - s k)
  obtain ⟨t,ht⟩ := avoid F
  let p (i : Fin m) := a i + s i * t
  have Hp : Function.Injective p := by
    intro i k hk
    by_contra hi
    have hh : a i + s i*t = a k + s k*t := hk
    have hs : s i ≠ s k := by
      intro same
      rw [same] at hh
      exact (lines i k hi).elim (fun h => h (add_right_cancel hh)) (fun h => h same)
    apply ht (.inr (i,k))
    change t = (a k - a i) / (s i - s k)
    apply (eq_div_iff (sub_ne_zero.mpr hs)).mpr
    linear_combination hh
  have xne (j : Fin n) : x j-t ≠ 0 := sub_ne_zero.mpr (Ne.symm (ht (.inl j)))
  let G : Fin m ⊕ ((Fin n × Fin n) ⊕ (Fin m × Fin n)) → ℚ
    | .inl i => -s i
    | .inr (.inl (j,k)) => (y k-y j)/(x j-x k)
    | .inr (.inr (i,j)) => (p i-y j)/(x j-t)
  obtain ⟨u,hu⟩ := avoid G
  let q (j : Fin n) := y j + u * (x j-t)
  have Hq : Function.Injective q := by
    intro j k hk
    by_contra hj
    have hh : y j + u*(x j-t) = y k + u*(x k-t) := hk
    have hx : x j ≠ x k := by
      intro same
      rw [same] at hh
      exact (points j k hj).elim (fun h => h same) (fun h => h (add_right_cancel hh))
    apply hu (.inr (.inl (j,k)))
    change u = (y k-y j)/(x j-x k)
    apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
    linear_combination hh
  have cross (i : Fin m) (j : Fin n) : p i ≠ q j := by
    intro he
    apply hu (.inr (.inr (i,j)))
    change u = (p i-y j)/(x j-t)
    apply (eq_div_iff (xne j)).mpr
    change p i = y j + u*(x j-t) at he
    linear_combination -he
  refine ⟨p,fun i => 1 / (-(s i+u)),q,fun j => 1 / (x j-t),Hp,Hq,cross,?_⟩
  intro i j
  rw [one_div_mul_one_div]
  constructor
  · intro h
    have h' : p i-q j = -(s i+u)*(x j-t) := by
      simpa [one_div] using congrArg (fun z : ℚ => z⁻¹) h
    dsimp [p,q] at h'
    linear_combination -h'
  · intro h
    have h' : p i-q j = -(s i+u)*(x j-t) := by
      dsimp [p,q]
      linear_combination -h
    rw [h']

namespace CauchyAgreement

private theorem cube_quotient (x s : ℕ) (hs : 0 < s) :
    s * (Nat.nthRoot 3 (x / s)) ^ 3 ≤ x ∧ x < s * (Nat.nthRoot 3 (x / s) + 1) ^ 3 := by
  constructor
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hs).mp (Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide)))
  · rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_pow_nthRoot_add_one (by decide) _)

private theorem cube_le_cube {a b : ℕ} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra! opposite
  exact (Nat.not_le_of_gt (Nat.pow_lt_pow_left opposite (by decide))) h

private theorem scale_cube (x s u : ℕ) (hu : 0 < u) (hlt : x < s * (u + 1) ^ 3) :
    x ≤ 8 * s * u ^ 3 := by
  apply hlt.le.trans
  calc
    s * (u + 1)^3 ≤ s * (2 * u)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    _ = _ := by ring

/-- Rectangular incidence grid with edge budget within a factor of sixteen of the real optimum. -/
theorem grid_parameters (m n : ℕ) (mp : 0 < m) (np : 0 < n)
    (hmn : m ≤ n ^ 2) (hnm : n ≤ m ^ 2) :
    ∃ w a b : ℕ, 0 < w ∧ 0 < a ∧ 0 < b ∧ w * (a * (w - 1) + b) ≤ n ∧
      a * b ≤ m ∧ (m * n) ^ 2 ≤ 4096 * (a * w * b) ^ 3 := by
  let W := Nat.nthRoot 3 (n ^ 2 / (8 * m))
  let w := max 1 W
  let a := Nat.nthRoot 3 (m ^ 2 / n)
  let b := Nat.nthRoot 3 (m * n)
  have wa : W ≤ w := le_max_right _ _
  have wp : 0 < w := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have ap : 0 < a := by
    apply (Nat.le_nthRoot_iff (by decide)).mpr
    exact (Nat.le_div_iff_mul_le np).mpr (by simpa using hnm)
  have bp : 0 < b := by
    apply (Nat.le_nthRoot_iff (by decide)).mpr
    simpa using (Nat.succ_le_of_lt (Nat.mul_pos mp np))
  obtain ⟨wlo, whi⟩ := cube_quotient (n ^ 2) (8 * m) (by omega)
  obtain ⟨alo, ahi⟩ := cube_quotient (m ^ 2) n np
  obtain ⟨_, bhi'⟩ := cube_quotient (m * n) 1 Nat.zero_lt_one
  have blo : b ^ 3 ≤ m * n := by simp [b]
  have bhi : m * n < (b + 1)^3 := by simpa [b] using bhi'
  change 8 * m * W^3 ≤ n^2 at wlo
  change n^2 < 8*m*(W+1)^3 at whi
  change n * a^3 ≤ m^2 at alo
  change m^2 < n * (a+1)^3 at ahi
  have whi' : n^2 < 8*m*(w+1)^3 := whi.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right wa 1) 3))
  have mw : m*w^3 ≤ n^2 := by
    by_cases same : w = 1
    · simpa [same] using hmn
    · have wEq : w = W := by dsimp [w] at same ⊢; omega
      rw [wEq]
      calc
        m * W^3 ≤ 8*m*W^3 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := wlo
  have wab : w*a ≤ b := by
    apply (Nat.le_nthRoot_iff (by decide)).mpr
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos mp np)
    calc
      (w*a)^3*(m*n) = (m*w^3)*(n*a^3) := by ring
      _ ≤ n^2*m^2 := Nat.mul_le_mul mw alo
      _ = (m*n)*(m*n) := by ring
  have fitLines : a*b ≤ m := cube_le_cube (by
    apply Nat.le_of_mul_le_mul_right _ np
    calc
      (a*b)^3*n = (n*a^3)*b^3 := by ring
      _ ≤ m^2*(m*n) := Nat.mul_le_mul alo blo
      _ = m^3*n := by ring)
  have fitPoints : w*(a*(w-1)+b) ≤ n := by
    by_cases same : w = 1
    · simpa [same] using (show b ≤ n from cube_le_cube (blo.trans (by
        calc
          m*n ≤ n^2*n := Nat.mul_le_mul_right _ hmn
          _ = n^3 := by ring)))
    · have wEq : w = W := by dsimp [w] at same ⊢; omega
      have xs : 2*w*b ≤ n := cube_le_cube (by
        calc
          (2*w*b)^3 = (8*m*w^3)*b^3 / m := by
            rw [show 8*m*w^3*b^3 = (2*w*b)^3*m by ring, Nat.mul_div_cancel _ mp]
          _ ≤ (n^2*(m*n)) / m := Nat.div_le_div_right (Nat.mul_le_mul (wEq ▸ wlo) blo)
          _ = n^3 := by rw [show n^2*(m*n) = n^3*m by ring, Nat.mul_div_cancel _ mp])
      have inner : a*(w-1) ≤ b := by
        rw [mul_comm]
        exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans wab
      calc
        w*(a*(w-1)+b) ≤ w*(b+b) := Nat.mul_le_mul_left _ (Nat.add_le_add_right inner b)
        _ = 2*w*b := by ring
        _ ≤ n := xs
  have grid : (m*n)^2 ≤ 4096*(a*w*b)^3 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos mp np)
    calc
      (m*n)^2*(m*n) = (n^2)*(m^2)*(m*n) := by ring
      _ ≤ (64*m*w^3)*(8*n*a^3)*(8*b^3) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul _ _) _
        · simpa only [← Nat.mul_assoc, show 8 * 8 = 64 by decide] using scale_cube _ _ w wp whi'
        · exact scale_cube _ _ a ap ahi
        · simpa using scale_cube _ 1 b bp (by simpa using bhi)
      _ = (4096*(a*w*b)^3)*(m*n) := by ring
  exact ⟨w,a,b,wp,ap,bp,fitPoints,fitLines,grid⟩

end CauchyAgreement

namespace CauchyAgreement

private theorem pad_rectangle (r s N : ℕ) (fit : r * s ≤ N) :
    ∃ (embed : Fin r × Fin s ↪ Fin N) (place : Fin N → ℚ × ℚ),
      Function.Injective place ∧ ∀ u, place (embed u) = (↑u.1.val, ↑u.2.val) := by
  classical
  let embed : Fin r × Fin s ↪ Fin N := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb fit)
  let place (i : Fin N) : ℚ × ℚ :=
    if hasPreimage : ∃ p, embed p = i then
      (↑(Classical.choose hasPreimage).1.val, ↑(Classical.choose hasPreimage).2.val)
    else
      (↑(r + i.val : ℕ), 0)
  have base (u : Fin r × Fin s) : place (embed u) = (↑u.1.val, ↑u.2.val) := by
    unfold place
    split
    next found =>
      rw [embed.injective (Classical.choose_spec found)]
    next absent => exact (absent ⟨u, rfl⟩).elim
  have outside {i : Fin N} (absent : ¬ ∃ p, embed p = i) :
      place i = (↑(r + i.val : ℕ), 0) := dite_eq_right absent
  have baseNeOutside (u : Fin r × Fin s) (j : Fin N) (hj : ¬ ∃ p, embed p = j) :
      place (embed u) ≠ place j := by
    intro same
    rw [base, outside hj] at same
    have x : (u.1.val : ℚ) = ↑(r + j.val : ℕ) := congrArg Prod.fst same
    have x' : u.1.val = r + j.val := by exact_mod_cast x
    have bound := u.1.isLt
    omega
  refine ⟨embed, place, ?_, base⟩
  intro i j equal
  by_cases hi : ∃ p, embed p = i
  · obtain ⟨u, rfl⟩ := hi
    by_cases hj : ∃ p, embed p = j
    · obtain ⟨v, rfl⟩ := hj
      rw [base, base] at equal
      have x : (u.1.val : ℚ) = v.1.val := congrArg Prod.fst equal
      have y : (u.2.val : ℚ) = v.2.val := congrArg Prod.snd equal
      apply congrArg embed
      exact Prod.ext (Fin.ext (by exact_mod_cast x)) (Fin.ext (by exact_mod_cast y))
    · exact (baseNeOutside u j hj equal).elim
  · by_cases hj : ∃ p, embed p = j
    · obtain ⟨v, rfl⟩ := hj
      exact (baseNeOutside v i hi equal.symm).elim
    · rw [outside hi, outside hj] at equal
      have x : ((r + i.val : ℕ) : ℚ) = ↑(r + j.val : ℕ) := congrArg Prod.fst equal
      have x' : r + i.val = r + j.val := by exact_mod_cast x
      exact Fin.ext (Nat.add_left_cancel x')

private theorem grid_agreements (m n w a b : ℕ)
    (linesFit : a * b ≤ m) (pointsFit : w * (a * (w - 1) + b) ≤ n) :
    ∃ (p f : Fin m → ℚ) (q g : Fin n → ℚ), Function.Injective p ∧ Function.Injective q ∧
      (∀ i j, p i ≠ q j) ∧ a * w * b ≤
        ((Finset.univ : Finset (Fin m × Fin n)).filter
          (fun ij => f ij.1 * g ij.2 = 1 / (p ij.1 - q ij.2))).card := by
  classical
  obtain ⟨L, lines, linesInj, lineBase⟩ := pad_rectangle b a m (by simpa [mul_comm] using linesFit)
  obtain ⟨P, points, pointsInj, pointBase⟩ := pad_rectangle w (a * (w - 1) + b) n pointsFit
  have distinctLines : ∀ i j, i ≠ j → (lines i).1 ≠ (lines j).1 ∨ (lines i).2 ≠ (lines j).2 := by
    intro i j hi
    by_contra! same
    exact hi (linesInj (Prod.ext same.1 same.2))
  have distinctPoints : ∀ i j, i ≠ j → (points i).1 ≠ (points j).1 ∨ (points i).2 ≠ (points j).2 := by
    intro i j hi
    by_contra! same
    exact hi (pointsInj (Prod.ext same.1 same.2))
  obtain ⟨p, f, q, g, pInj, qInj, cross, agrees⟩ := CauchyAgreement.rational_realization
    m n (fun i => (lines i).1) (fun i => (lines i).2)
      (fun j => (points j).1) (fun j => (points j).2) distinctLines distinctPoints
  let hitSet := (Finset.univ : Finset (Fin m × Fin n)).filter
    (fun ij => f ij.1 * g ij.2 = 1 / (p ij.1 - q ij.2))
  have height (slope : Fin a) (abscissa : Fin w) (intercept : Fin b) :
      intercept.val + slope.val * abscissa.val < a * (w - 1) + b := by
    have smallx : abscissa.val ≤ w - 1 := Nat.le_sub_one_of_lt abscissa.isLt
    have smally : slope.val * abscissa.val ≤ a * (w - 1) :=
      Nat.mul_le_mul slope.isLt.le smallx
    have bound := intercept.isLt
    omega
  let point (u : Fin a × Fin w × Fin b) : Fin w × Fin (a * (w - 1) + b) :=
    (u.2.1, ⟨u.2.2.val + u.1.val * u.2.1.val, height u.1 u.2.1 u.2.2⟩)
  let hit (u : Fin a × Fin w × Fin b) : Fin m × Fin n := (L (u.2.2, u.1), P (point u))
  have hits (u : Fin a × Fin w × Fin b) : hit u ∈ hitSet := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (f (L (u.2.2, u.1)) * g (P (point u)) = 1 / (p (L (u.2.2, u.1)) - q (P (point u))))
    symm
    apply (agrees (L (u.2.2, u.1)) (P (point u))).mpr
    rw [lineBase, pointBase]
    simp only [point, Nat.cast_add, Nat.cast_mul]
  have embedHits : Function.Injective (fun u : Fin a × Fin w × Fin b => (⟨hit u, hits u⟩ : hitSet)) := by
    intro u v eq
    have hitEq := congrArg Subtype.val eq
    have lineEq : (u.2.2, u.1) = (v.2.2, v.1) := L.injective (congrArg Prod.fst hitEq)
    have pointEq : point u = point v := P.injective (congrArg Prod.snd hitEq)
    have abscissaEq : u.2.1 = v.2.1 := congrArg
      (fun pt : Fin w × Fin (a * (w - 1) + b) => pt.1) pointEq
    exact Prod.ext (congrArg Prod.snd lineEq)
      (Prod.ext abscissaEq (congrArg Prod.fst lineEq))
  have count := Fintype.card_le_of_injective _ embedHits
  exact ⟨p,f,q,g,pInj,qInj,cross, by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.mul_assoc] using count⟩

end CauchyAgreement

theorem CauchyAgreement.mid_aspect_agreement_witness :
    ∀ (m n : ℕ), 0 < m → 0 < n → m ≤ n^2 → n ≤ m^2 →
      ∃ (p f : Fin m → ℚ) (q g : Fin n → ℚ),
        Function.Injective p ∧ Function.Injective q ∧ (∀ i j, p i ≠ q j) ∧
        (m*n)^2 ≤ 4096*((Finset.univ : Finset (Fin m × Fin n)).filter
          (fun ij => f ij.1 * g ij.2 = 1 / (p ij.1 - q ij.2))).card^3 := by
  intro m n mp np hmn hnm
  obtain ⟨w,a,b,_,_,_,pts,ls,cube⟩ := CauchyAgreement.grid_parameters m n mp np hmn hnm
  obtain ⟨p,f,q,g,ip,iq,cross,count⟩ := CauchyAgreement.grid_agreements m n w a b ls pts
  exact ⟨p,f,q,g,ip,iq,cross, cube.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left count 3))⟩

namespace CauchyAgreement.AgreementArithmeticAux

private theorem le_of_cube_le_cube {a b : ℕ} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra! opposite
  exact (Nat.not_le_of_gt (Nat.pow_lt_pow_left opposite (by decide))) h

end CauchyAgreement.AgreementArithmeticAux

open CauchyAgreement.AgreementArithmeticAux

theorem CauchyAgreement.agreement_bound_arithmetic :
    ∀ (m n A : ℕ), 0 < m → 0 < n → max m n ≤ A →
      (m ≤ n ^ 2 → n ≤ m ^ 2 → (m * n) ^ 2 ≤ 4096 * A ^ 3) →
      ∀ t : ℕ, t ^ 3 ≤ (m * n) ^ 2 → (t + m + n) ^ 3 ≤ 5832 * A ^ 3 := by
  intro m n A _ _ star grid t ht
  have mA : m ≤ A := (le_max_left m n).trans star
  have nA : n ≤ A := (le_max_right m n).trans star
  have tA : t ≤ 16 * A := by
    by_cases hmn : m ≤ n ^ 2
    · by_cases hnm : n ≤ m ^ 2
      · apply le_of_cube_le_cube
        calc
          t ^ 3 ≤ 4096 * A ^ 3 := ht.trans (grid hmn hnm)
          _ = (16 * A) ^ 3 := by norm_num [mul_pow]
      · have bound : (m * n) ^ 2 ≤ n ^ 3 := by
          rw [mul_pow]
          calc
            m ^ 2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_not_ge hnm))
            _ = n ^ 3 := by rw [← pow_succ']
        have tn : t ≤ n := le_of_cube_le_cube (ht.trans bound)
        omega
    · have bound : (m * n) ^ 2 ≤ m ^ 3 := by
        rw [mul_pow]
        calc
          m ^ 2 * n ^ 2 ≤ m ^ 2 * m := Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_ge hmn))
          _ = m ^ 3 := by rw [← pow_succ]
      have tm : t ≤ m := le_of_cube_le_cube (ht.trans bound)
      omega
  calc
    (t + m + n) ^ 3 ≤ (18 * A) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 5832 * A ^ 3 := by norm_num [mul_pow]
namespace CauchyAgreement

private theorem star_agreement_witness (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ (p f : Fin m → ℚ) (q g : Fin n → ℚ), Function.Injective p ∧ Function.Injective q ∧
      (∀ i j, p i ≠ q j) ∧ max m n ≤
        ((Finset.univ : Finset (Fin m × Fin n)).filter
          (fun ij => f ij.1 * g ij.2 = 1 / (p ij.1 - q ij.2))).card := by
  classical
  let p (i : Fin m) : ℚ := i.val
  let q (j : Fin n) : ℚ := (m + j.val : ℕ)
  have injectP : Function.Injective p := by
    intro i j same
    change (i.val : ℚ) = j.val at same
    exact Fin.ext (by exact_mod_cast same)
  have injectQ : Function.Injective q := by
    intro i j same
    change ((m + i.val : ℕ) : ℚ) = (m + j.val : ℕ) at same
    have sumSame : m + i.val = m + j.val := by exact_mod_cast same
    exact Fin.ext (Nat.add_left_cancel sumSame)
  have cross (i : Fin m) (j : Fin n) : p i ≠ q j := by
    intro same
    change (i.val : ℚ) = (m + j.val : ℕ) at same
    have sumSame : i.val = m + j.val := by exact_mod_cast same
    have bound := i.isLt
    omega
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  let scale := p i₀ - q j₀
  let f (i : Fin m) := 1 / (p i - q j₀)
  let g (j : Fin n) := scale * (1 / (p i₀ - q j))
  let hitSet := (Finset.univ : Finset (Fin m × Fin n)).filter
    (fun ij => f ij.1 * g ij.2 = 1 / (p ij.1 - q ij.2))
  have scaleNe : scale ≠ 0 := sub_ne_zero.mpr (cross i₀ j₀)
  have leftCancel : (1 / scale) * scale = 1 := by simp [scaleNe]
  have rightCancel : scale * (1 / scale) = 1 := by simp [scaleNe]
  have rowHits (j : Fin n) : (i₀,j) ∈ hitSet := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (1/scale) * (scale * (1 / (p i₀ - q j))) = 1 / (p i₀ - q j)
    rw [← mul_assoc, leftCancel, one_mul]
  have colHits (i : Fin m) : (i,j₀) ∈ hitSet := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change f i * (scale * (1 / scale)) = f i
    rw [rightCancel, mul_one]
  have rowInj : Function.Injective (fun j : Fin n => (⟨(i₀,j), rowHits j⟩ : hitSet)) := by
    intro j k eq
    exact congrArg (fun ij : hitSet => ij.val.2) eq
  have colInj : Function.Injective (fun i : Fin m => (⟨(i,j₀), colHits i⟩ : hitSet)) := by
    intro i k eq
    exact congrArg (fun ij : hitSet => ij.val.1) eq
  refine ⟨p,f,q,g,injectP,injectQ,cross, max_le ?_ ?_⟩
  · simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective _ colInj
  · simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective _ rowInj

/-- The finite uniform lower bound, with explicit floor-free target phrased by cubes. -/
theorem uniform_rank_one_agreements (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ (p f : Fin m → ℚ) (q g : Fin n → ℚ), Function.Injective p ∧ Function.Injective q ∧
      (∀ i j, p i ≠ q j) ∧ ∀ t : ℕ, t^3 ≤ (m*n)^2 → (t+m+n)^3 ≤
        5832 * ((Finset.univ : Finset (Fin m × Fin n)).filter
          (fun ij => f ij.1 * g ij.2 = 1 / (p ij.1 - q ij.2))).card^3 := by
  classical
  let count (p f : Fin m → ℚ) (q g : Fin n → ℚ) :=
    ((Finset.univ : Finset (Fin m × Fin n)).filter
      (fun ij => f ij.1 * g ij.2 = 1 / (p ij.1 - q ij.2))).card
  obtain ⟨p₀,f₀,q₀,g₀,ip₀,iq₀,cross₀,star₀⟩ := star_agreement_witness m n hm hn
  change max m n ≤ count p₀ f₀ q₀ g₀ at star₀
  by_cases mid : m ≤ n^2 ∧ n ≤ m^2
  · obtain ⟨p,f,q,g,ip,iq,cross,grid⟩ := CauchyAgreement.mid_aspect_agreement_witness m n hm hn mid.1 mid.2
    change (m*n)^2 ≤ 4096 * (count p f q g)^3 at grid
    by_cases enough : max m n ≤ count p f q g
    · exact ⟨p,f,q,g,ip,iq,cross, agreement_bound_arithmetic m n _ hm hn enough (fun _ _ => grid)⟩
    · have le := (Nat.le_of_lt (Nat.lt_of_not_ge enough)).trans star₀
      have grid₀ := grid.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3))
      exact ⟨p₀,f₀,q₀,g₀,ip₀,iq₀,cross₀,agreement_bound_arithmetic m n _ hm hn star₀ (fun _ _ => grid₀)⟩
  · exact ⟨p₀,f₀,q₀,g₀,ip₀,iq₀,cross₀,agreement_bound_arithmetic m n _ hm hn star₀
      (fun h₁ h₂ => (mid ⟨h₁,h₂⟩).elim)⟩

end CauchyAgreement
