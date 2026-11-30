import CorrelationBlockSlack
import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.Polytope

open CorrelationTrace (Pair)
open scoped BigOperators

private theorem linear_bound_of_vertices {n : ℕ}
    (L : (Pair n → ℝ) →ₗ[ℝ] ℝ) (upper : ℝ)
    (vertexBound : ∀ b : Fin n → Bool, L (correlationVertex b) ≤ upper)
    {y : Pair n → ℝ} (member : y ∈ correlationPolytope n) : L y ≤ upper := by
  have generators : Set.range (@correlationVertex n) ⊆ L ⁻¹' Set.Iic upper := by
    rintro _ ⟨b,rfl⟩
    exact vertexBound b
  exact convexHull_min generators ((convex_Iic upper).linear_preimage L) member

/-- Two consecutive correlations force a third one, with the middle diagonal
bounding the triangle expression. -/
theorem correlation_triangle {n : ℕ} (a b c : Fin n) {y : Pair n → ℝ}
    (member : y ∈ correlationPolytope n) :
    y (a,b)+y (b,c)-y (a,c) ≤ y (b,b) ∧ y (b,b) ≤ 1 := by
  let coord (i j : Fin n) : (Pair n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (i,j)
  let L := coord a b + coord b c - coord a c - coord b b
  constructor
  · have h : L y ≤ 0 := linear_bound_of_vertices L 0 (fun x => by
      change point x a*point x b+point x b*point x c-point x a*point x c-
        point x b*point x b ≤ 0
      cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
        norm_num [point,ha,hb,hc]) member
    exact sub_nonpos.mp h
  · exact linear_bound_of_vertices (coord b b) 1 (fun x => by
      change point x b*point x b ≤ 1
      cases hb : x b <;> norm_num [point,hb]) member

private def blockAt (m : ℕ) (j : Fin 3) (i : Fin m) : Fin (3*m) :=
  finProdFinEquiv (j,i)

private def blockPart (m : ℕ) (u : Fin (3*m)) : Fin 3 :=
  (finProdFinEquiv.symm u : Fin 3 × Fin m).1

@[simp] private theorem blockPart_at (m : ℕ) (j : Fin 3) (i : Fin m) :
    blockPart m (blockAt m j i) = j := by simp [blockPart,blockAt]

private def endpoints (a b : Fin 3) : Prop := (a=0 ∧ b=2) ∨ (a=2 ∧ b=0)

private theorem endpoints_symm (a b : Fin 3) : endpoints a b ↔ endpoints b a := by
  unfold endpoints
  tauto

private theorem endpoints_irrefl (a : Fin 3) : ¬ endpoints a a := by
  rintro (⟨zero,two⟩ | ⟨two,zero⟩) <;> exact (by decide : (0 : Fin 3) ≠ 2) (zero.symm.trans two)

/-- The three square blocks and both adjacent rectangles contain ones.
Only the two rectangles joining the outer blocks contain zeros. -/
noncomputable def threeBlockPoint (m : ℕ) : Pair (3*m) → ℝ := by
  classical
  exact fun p => if endpoints (blockPart m p.1) (blockPart m p.2) then 0 else 1

theorem threeBlockPoint_binary (m : ℕ) (p : Pair (3*m)) :
    threeBlockPoint m p=0 ∨ threeBlockPoint m p=1 := by
  unfold threeBlockPoint
  split <;> simp

theorem threeBlockPoint_symmetric (m : ℕ) (u v : Fin (3*m)) :
    threeBlockPoint m (u,v) = threeBlockPoint m (v,u) := by
  classical
  by_cases h : endpoints (blockPart m u) (blockPart m v)
  · simp [threeBlockPoint,h,(endpoints_symm _ _).mp h]
  · have h' : ¬endpoints (blockPart m v) (blockPart m u) := fun e => h ((endpoints_symm _ _).mpr e)
    simp [threeBlockPoint,h,h']

theorem threeBlockPoint_slack (m : ℕ) (a : Fin (3*m) → Bool) :
    -(2:ℝ) ≤ slack a (threeBlockPoint m) := by
  have nonneg (u v : Fin (3*m)) (_ : blockPart m u ≠ blockPart m v) :
      0 ≤ threeBlockPoint m (u,v) := by
    rcases threeBlockPoint_binary m (u,v) with h | h <;> simp [h]
  have localSlack (j : Fin 3) : 0 ≤ slack (blockMask (blockPart m) j a) (threeBlockPoint m) := by
    let all : Fin (3*m) → Bool := fun _ => true
    have agree (u v : Fin (3*m)) (hu : blockMask (blockPart m) j a u = true)
        (hv : blockMask (blockPart m) j a v = true) :
        threeBlockPoint m (u,v) = correlationVertex all (u,v) := by
      have vu : blockPart m u = j := (show a u=true ∧ blockPart m u=j by simpa [blockMask] using hu).2
      have vv : blockPart m v = j := (show a v=true ∧ blockPart m v=j by simpa [blockMask] using hv).2
      simp [threeBlockPoint,vu,vv,endpoints_irrefl,correlationVertex,point,all]
    rw [slack_congr_on_marked _ agree]
    exact slack_nonnegative _ _ (correlationVertex_mem all)
  have lower := slack_lower_of_blocks (blockPart m) a (threeBlockPoint m) nonneg localSlack
  have shift : -(((3:ℕ):ℝ)-1) = -(2:ℝ) := by norm_num
  rwa [shift] at lower

private def crossBlocks : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(1,2),(0,2)]

private theorem crossBlocks_injective : Function.Injective crossBlocks := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [crossBlocks]

private def crossPair (m : ℕ) : Fin 3 × (Fin m × Fin m) ↪ Pair (3*m) where
  toFun p :=
    (blockAt m (crossBlocks p.1).1 p.2.1, blockAt m (crossBlocks p.1).2 p.2.2)
  inj' := by
    intro a b eq
    have left : ((crossBlocks a.1).1,a.2.1) = ((crossBlocks b.1).1,b.2.1) :=
      finProdFinEquiv.injective (congrArg Prod.fst eq)
    have right : ((crossBlocks a.1).2,a.2.2) = ((crossBlocks b.1).2,b.2.2) :=
      finProdFinEquiv.injective (congrArg Prod.snd eq)
    have banks : crossBlocks a.1 = crossBlocks b.1 := Prod.ext
      (congrArg (fun p : Fin 3 × Fin m => p.1) left)
      (congrArg (fun p : Fin 3 × Fin m => p.1) right)
    have indices : a.2 = b.2 := Prod.ext
      (congrArg (fun p : Fin 3 × Fin m => p.2) left)
      (congrArg (fun p : Fin 3 × Fin m => p.2) right)
    exact Prod.ext (crossBlocks_injective banks) indices

private theorem crossPair_apply (m : ℕ) (j : Fin 3) (a b : Fin m) :
    crossPair m (j,a,b) =
      (blockAt m (crossBlocks j).1 a, blockAt m (crossBlocks j).2 b) := rfl

private theorem sum_unused_index {m : ℕ} (f : Fin m → Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ _k : Fin m, f i j) = (m:ℝ)*(∑ i, ∑ j, f i j) := by
  simp [← Finset.mul_sum, nsmul_eq_mul]

/-- The three-block point stays at quadratic distance from the correlation
polytope even though all correlation slacks are at least `-2`. -/
theorem threeBlockPoint_l1_separation {m : ℕ} {y : Pair (3*m) → ℝ}
    (member : y ∈ correlationPolytope (3*m)) :
    (m:ℝ)^2 ≤ l1Distance (threeBlockPoint m) y := by
  classical
  by_cases hzero : m=0
  · subst m
    simp [l1Distance]
  have positive : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  let difference (p : Pair (3*m)) := |threeBlockPoint m p-y p|
  let loss (b c : Fin 3) (i j : Fin m) := difference (blockAt m b i,blockAt m c j)
  let total (b c : Fin 3) := ∑ i : Fin m, ∑ j : Fin m, loss b c i j
  have unit (i j k : Fin m) : 1 ≤ loss 0 1 i j + loss 1 2 j k + loss 0 2 i k := by
    let a := blockAt m 0 i
    let b := blockAt m 1 j
    let c := blockAt m 2 k
    have ab : threeBlockPoint m (a,b) = 1 := by simp [threeBlockPoint,a,b,endpoints]
    have bc : threeBlockPoint m (b,c) = 1 := by simp [threeBlockPoint,b,c,endpoints]
    have ac : threeBlockPoint m (a,c) = 0 := by simp [threeBlockPoint,a,c,endpoints]
    change 1 ≤ |threeBlockPoint m (a,b)-y (a,b)| + |threeBlockPoint m (b,c)-y (b,c)| +
      |threeBlockPoint m (a,c)-y (a,c)|
    rw [ab,bc,ac,zero_sub,abs_neg]
    obtain ⟨triangle, upper⟩ := correlation_triangle a b c member
    linarith only [triangle,upper,le_abs_self (1-y (a,b)),le_abs_self (1-y (b,c)),le_abs_self (y (a,c))]
  have covering : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (1:ℝ)) ≤
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (loss 0 1 i j + loss 1 2 j k + loss 0 2 i k) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => unit i j k
  have cubes : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (1:ℝ)) = (m:ℝ)*(m:ℝ)^2 := by
    simp [nsmul_eq_mul,pow_two]
  have first : (∑ i : Fin m, ∑ j : Fin m, ∑ _k : Fin m, loss 0 1 i j) =
      (m:ℝ)*total 0 1 := sum_unused_index _
  have second : (∑ _i : Fin m, ∑ j : Fin m, ∑ k : Fin m, loss 1 2 j k) =
      (m:ℝ)*total 1 2 := by simp [total,nsmul_eq_mul]
  have third : (∑ i : Fin m, ∑ _j : Fin m, ∑ k : Fin m, loss 0 2 i k) =
      (m:ℝ)*total 0 2 := by
    calc
      _ = ∑ i : Fin m, ∑ k : Fin m, ∑ _j : Fin m, loss 0 2 i k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := sum_unused_index _
  have tripleBound : (m:ℝ)^2 ≤ total 0 1 + total 1 2 + total 0 2 := by
    apply le_of_mul_le_mul_left _ positive
    rw [cubes] at covering
    simp only [Finset.sum_add_distrib] at covering
    rw [first,second,third] at covering
    simpa only [mul_add] using covering
  have coordinateBound : (∑ p : Fin 3 × (Fin m × Fin m), difference (crossPair m p)) ≤
      l1Distance (threeBlockPoint m) y := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun p _ _ => abs_nonneg _)
  apply tripleBound.trans
  have ab : crossBlocks 0 = (0,1) := by decide
  have bc : crossBlocks 1 = (1,2) := by decide
  have ac : crossBlocks 2 = (0,2) := by decide
  simpa only [Fintype.sum_prod_type, Fin.sum_univ_three, crossPair_apply,
    ab, bc, ac, total, loss] using coordinateBound

end PEqualNP.ResolutionCover.Polytope
