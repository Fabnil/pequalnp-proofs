import HighGirthWeights
import PermanentRows
import GirthValidity
import ArithmeticProjection

namespace PEqualNP.WeightedMatching

open PEqualNP.Outside.L_meta_61145
open PEqualNP.SparseGirth (girth_board_properties)
open PEqualNP.WeightedMatching.Arithmetic (SLP)
open scoped BigOperators

variable {h s : Nat}

noncomputable def permanentBoard (hs : 0 < s) (K : Switch h s) (n : Nat) : Finset Triple :=
  highGirthBoard hs K (permRows n)

def permanentMark (n : Nat) : Fin n × Fin n ↪ Triple :=
  (pairAt n).symm.toEmbedding.trans (diagonalMark n (n*n))

@[simp] theorem permanentMark_pairAt (n : Nat) (r : Fin (n*n)) :
    permanentMark n (pairAt n r) = diagonalMark n (n*n) r := by
  simp [permanentMark]

theorem permanentMark_mem (hs : 0 < s) (K : Switch h s) (n : Nat) (a : Fin n × Fin n) :
    permanentMark n a ∈ permanentBoard hs K n :=
  diagonal_board_mem hs K (permRows n) ((pairAt n).symm a)

private theorem extendWeight_pairAt {A : Type*} [One A] (n : Nat) (w : Fin n × Fin n → A)
    (t : Triple) :
    extendWeight (permanentMark n) w t =
      extendWeight (diagonalMark n (n*n)) (w ∘ pairAt n) t := by
  classical
  by_cases isOld : ∃ r, diagonalMark n (n*n) r = t
  · obtain ⟨r,rfl⟩ := isOld
    rw [← permanentMark_pairAt n r,extendWeight_mark,
      permanentMark_pairAt,extendWeight_mark]
    rfl
  · have miss : ¬ ∃ a, permanentMark n a = t := by
      rintro ⟨a,hit⟩
      exact isOld ⟨(pairAt n).symm a,hit⟩
    rw [extendWeight_other _ _ miss,extendWeight_other _ _ isOld]

theorem fullMenu_active {n q : Nat} (i : Fin 3) (j : Nat) :
    IsActive q (fullMenu n) i j ↔ j<n+q := by
  constructor
  · rintro (⟨a,_,rfl⟩ | ⟨_,high⟩)
    · exact a.isLt.trans_le (Nat.le_add_right _ _)
    · exact high
  · intro high
    by_cases old : j<n
    · exact Or.inl ⟨⟨j,old⟩,Finset.mem_univ _,rfl⟩
    · exact Or.inr ⟨Nat.le_of_not_lt old,high⟩

/-- It is an ordinary tripartite perfect matching problem, covering all labels below the cap. -/
theorem permanent_board_covers_iff {n q : Nat} (W : Finset Triple) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    BoardValid q (fullMenu n) W ↔
      ∀ i j, (W.filter (fun t => t i=j)).card = if j<n+q then 1 else 0 := by
  classical
  unfold BoardValid
  constructor <;> intro valid i j <;>
    by_cases active : j < n+q <;> simpa [fullMenu_active,active] using valid i j

theorem permanent_weight_sum {A : Type*} [CommSemiring A] {n : Nat}
    (hs : 0 < s) (K : Switch h s) (M : Matrix (Fin n) (Fin n) A) :
    weightSum (permanentBoard hs K n) (3*s*(n*n)) (fullMenu n)
      (extendWeight (permanentMark n) (fun a => M a.1 a.2)) = M.permanent := by
  classical
  let w : Fin n × Fin n → A := fun a => M a.1 a.2
  have weights : extendWeight (permanentMark n) w =
      extendWeight (diagonalMark n (n*n)) (w ∘ pairAt n) :=
    funext (extendWeight_pairAt n w)
  change weightSum (highGirthBoard hs K (permRows n)) (3*s*(n*n)) (fullMenu n)
    (extendWeight (permanentMark n) w) = _
  rw [weights,high_girth_weight_sum,← Finset.sum_attach (oldCovers _ _),← Finset.univ_eq_attach,
    ← Matrix.permanent_transpose M,Matrix.permanent]
  let e := (Equiv.subtypeEquivRight
    (fun _ : Finset (Fin (n*n)) => mem_oldCovers (E := permRows n) (x := fullMenu n))).trans
      (perm_row_equiv n)
  apply Fintype.sum_equiv e
  intro W
  exact perm_weight w W.val (mem_oldCovers.mp W.property)

noncomputable def permanentProjection {R : Type*} [One R]
    (hs : 0 < s) (K : Switch h s) (n : Nat) :
    ↥(permanentBoard hs K n) → (Fin n × Fin n) ⊕ R :=
  fun t => labelOrOne (permanentMark n) t.val

noncomputable def permanentPolynomial (R : Type*) [CommSemiring R] (n : Nat) :
    MvPolynomial (Fin n × Fin n) R :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) R).permanent

theorem permanent_polynomial_projection (R : Type*) [CommSemiring R]
    (hs : 0 < s) (K : Switch h s) (n : Nat) :
    MvPolynomial.bind₁
      (fun t => (permanentProjection hs K n t).elim MvPolynomial.X (MvPolynomial.C (R := R)))
      (coverPolynomial R (permanentBoard hs K n) (3*s*(n*n)) (fullMenu n)) =
        permanentPolynomial R n := by
  simp only [permanentProjection,labelOrOne_substitution]
  rw [coverPolynomial_marked_subst]
  exact permanent_weight_sum hs K (Matrix.mvPolynomialX (Fin n) (Fin n) R)


theorem permanent_circuit_transfer {R : Type*} [CommSemiring R] (hs : 0 < s) (K : Switch h s)
    (n : Nat) (C : SLP ↥(permanentBoard hs K n) R)
    (correct : C.polynomial =
      coverPolynomial R (permanentBoard hs K n) (3*s*(n*n)) (fullMenu n)) :
    ∃ D : SLP (Fin n × Fin n) R, D.size = C.size ∧ D.mulCount = C.mulCount ∧
      D.polynomial = permanentPolynomial R n := by
  refine ⟨C.rewire (permanentProjection hs K n),by simp,by simp,?_⟩
  rw [SLP.polynomial_rewire,correct]
  exact permanent_polynomial_projection R hs K n

theorem permanent_board_geometry (hs : 0 < s) (K : Switch h s) (n : Nat) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (permanentBoard hs K n).card = (6*s+1)*(n*n) ∧
    NoShort h (permanentBoard hs K n) ∧
    (∀ t ∈ permanentBoard hs K n, ∀ i, t i<n+3*s*(n*n)) ∧
    ∀ i j, ((permanentBoard hs K n).filter (fun t => t i=j)).card ≤ 3 := by
  classical
  obtain ⟨size,girth,bounded,d⟩ := girth_board_properties (E := permRows n) hs K
  refine ⟨size,girth,bounded,fun i j => ?_⟩
  have degree := d i j
  by_cases old : j<n
  · rw [ite_eq_left old] at degree
    exact degree.trans (by decide : 1 ≤ 3)
  · rwa [ite_eq_right old] at degree

/-- A universal board for all weight matrices, with cubic size and logarithmic incidence girth. -/
theorem permanent_logarithmic_girth (n : Nat) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let N := max 4 n
    ∃ (s : Nat) (hs : 0 < s) (K : Switch (Nat.log2 N) s),
      let B := permanentBoard hs K n
      B.card ≤ 49*N^3 ∧ NoShort (Nat.log2 N) B ∧
      (∀ t ∈ B, ∀ i, t i<n+3*s*(n*n)) ∧
      ∀ i j, (B.filter (fun t => t i=j)).card ≤ 3 := by
  classical
  let N := max 4 n
  have big : 4 ≤ N := le_max_left _ _
  have nz : N ≠ 0 := by omega
  have log : 2 ≤ Nat.log2 N := (Nat.le_log2 nz).mpr big
  obtain ⟨s,hs,cap,⟨K⟩⟩ := switch_exists (Nat.log2 N) log
  obtain ⟨size,girth,range,degree⟩ := permanent_board_geometry hs K n
  have sN : s ≤ 8*N := cap.trans (Nat.mul_le_mul_left _ (Nat.log2_self_le nz))
  have coeff : 6*s+1 ≤ 49*N := by omega
  have nN : n ≤ N := le_max_right _ _
  refine ⟨s,hs,K,?_,girth,range,degree⟩
  calc
    _ = (6*s+1)*(n*n) := size
    _ ≤ (49*N)*(N*N) := Nat.mul_le_mul coeff (Nat.mul_le_mul nN nN)
    _ = 49*N^3 := by ring

/-- The same fixed board specializes to the permanent over every commutative semiring. -/
theorem permanent_projection_board (n : Nat) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let N := max 4 n
    ∃ (B : Finset Triple) (q : Nat) (mark : Fin n × Fin n ↪ ↥B),
      B.card ≤ 49*N^3 ∧ NoShort (Nat.log2 N) B ∧
      (∀ t ∈ B, ∀ i, t i<n+q) ∧
      (∀ i j, (B.filter (fun t => t i=j)).card ≤ 3) ∧
      ∀ (R : Type*) [CommSemiring R], ∃ σ : ↥B → (Fin n × Fin n) ⊕ R,
        (∀ a, σ (mark a) = .inl a) ∧
        (∀ t, (¬ ∃ a, mark a = t) → σ t = .inr 1) ∧
        MvPolynomial.bind₁ (fun t => (σ t).elim MvPolynomial.X MvPolynomial.C)
          (coverPolynomial R B q (fullMenu n)) =
            permanentPolynomial R n := by
  classical
  obtain ⟨s,hs,K,size,girth,bounded,degree⟩ := permanent_logarithmic_girth n
  let B := permanentBoard hs K n
  let mark : Fin n × Fin n ↪ ↥B :=
    ⟨fun a => ⟨permanentMark n a,permanentMark_mem hs K n a⟩,
      fun _ _ eq => (permanentMark n).injective (congrArg Subtype.val eq)⟩
  refine ⟨B,3*s*(n*n),mark,size,girth,bounded,degree,?_⟩
  intro R _
  refine ⟨permanentProjection hs K n,fun a => labelOrOne_mark _ a,fun t miss => ?_,
    permanent_polynomial_projection R hs K n⟩
  have none : ¬ ∃ a, permanentMark n a = t.val :=
    fun ⟨a,eq⟩ => miss ⟨a,Subtype.ext eq⟩
  unfold permanentProjection labelOrOne
  rw [dite_eq_right none]


end PEqualNP.WeightedMatching
