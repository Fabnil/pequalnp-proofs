import SparseBandInterpolation
import SparseBandHash
import MonotoneFiniteConjunction
import MonotoneFiniteDisjunction

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit GateOp)
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Outside.L_meta_9022_aux.DualB (dualRail)
open MinPlus (MonotoneDecides monotone_decides_exists monotone_decides_forall
  monotone_decides_substitute monotone_decides_substitute_budget monotone_decides_count_ge)
open scoped BigOperators

variable {n K q d a b g : ℕ}

private theorem same {p r : (Fin n → Bool) → Prop} (h : MonotoneDecides a p)
    (equal : ∀ X, p X ↔ r X) : MonotoneDecides a r := by
  obtain ⟨C,fit,mono,value⟩ := h
  exact ⟨C,fit,mono,fun X => (value X).trans (equal X)⟩

private theorem larger {p : (Fin n → Bool) → Prop} (h : MonotoneDecides a p)
    (cap : a ≤ b) : MonotoneDecides b p := by
  obtain ⟨C,fit,mono,value⟩ := h
  exact ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans cap⟩,mono,value⟩

private theorem raw (s : Bool ⊕ Fin n) :
    MonotoneDecides 0 (fun X => s.elim id X = true) := by
  let source (_ : Fin 1) : Bool ⊕ (Fin n ⊕ Fin 0) := s.map id Sum.inl
  let empty (j : Fin 0) : (Fin n → Bool) → Bool := j.elim0
  let wire : Circuit := ⟨[],0⟩
  have built := monotone_decides_substitute (a:=0) empty (fun j => j.elim0)
    source wire (by simp [wire,Monotone2])
  apply same (by simpa only [Nat.zero_mul,Nat.zero_add,wire,Circuit.size,List.length_nil] using built)
  intro X
  cases s <;> simp [source,Circuit.eval,Circuit.wires,List.ofFn_succ]

private theorem bit_when (p : Prop) (i : Fin n) :
    MonotoneDecides 0 (fun X => p ∧ X i = true) := by
  classical
  by_cases allowed : p
  · exact same (raw (.inr i)) (fun X => by simp [allowed])
  · exact same (raw (.inl false)) (fun X => by simp [allowed])

private theorem binary_test (useOr : Bool) {p r : (Fin n → Bool) → Prop}
    (left : MonotoneDecides a p) (right : MonotoneDecides b r) :
    MonotoneDecides (a+b+1) (fun X => if useOr then p X ∨ r X else p X ∧ r X) := by
  classical
  let tests (j : Fin 2) (X : Fin n → Bool) := if j = 0 then decide (p X) else decide (r X)
  let costs : Fin 2 → ℕ := ![a,b]
  have fits (j : Fin 2) : MonotoneDecides (costs j) (fun X => tests j X = true) := by
    fin_cases j
    · exact same left (fun X => by simp [tests])
    · exact same right (fun X => by simp [tests])
  let source (j : Fin 2) : Bool ⊕ (Fin n ⊕ Fin 2) := .inr (.inr j)
  let op : GateOp := if useOr then .or else .and
  let gate : Circuit := ⟨[⟨op,[0,1]⟩],2⟩
  have mono : Monotone2 gate := by
    intro g member
    have eq : g = ⟨op,[0,1]⟩ := by simpa [gate] using member
    subst g
    cases useOr <;> simp [op]
  have built := monotone_decides_substitute_budget tests costs fits source gate mono
  have eq : (∑ j, costs j)+gate.size = a+b+1 := by
    simp [Fin.sum_univ_two,costs,gate,Circuit.size]
  rw [eq] at built
  refine same built (fun X => ?_)
  change gate.eval (List.ofFn fun j => tests j X) = true ↔ _
  have ports : List.ofFn (fun j => tests j X) = [decide (p X),decide (r X)] := by
    simp [tests,List.ofFn_succ]
  rw [ports]
  cases useOr <;> by_cases hp : p X <;> by_cases hr : r X <;>
    simp [gate,op,hp,hr,Circuit.eval,Circuit.wires,GateOp.eval]

private theorem collision_fits (h : Fin n → Fin K) :
    MonotoneDecides (3*n*n) (colorCollision h) := by
  let test (ij : Fin n × Fin n) (X : Fin n → Bool) :=
    ij.1 ≠ ij.2 ∧ h ij.1 = h ij.2 ∧ X ij.1 = true ∧ X ij.2 = true
  have fits (ij : Fin n × Fin n) : MonotoneDecides 1 (test ij) := by
    apply same (binary_test false (bit_when (ij.1 ≠ ij.2 ∧ h ij.1 = h ij.2) ij.1)
      (raw (.inr ij.2)))
    intro X
    simp [test,and_assoc]
  have built := monotone_decides_exists test fits
  have size : Fintype.card (Fin n × Fin n)*(1+1) ≤ 3*n*n := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    calc
      n*n*(1+1) ≤ n*n*3 := Nat.mul_le_mul_left _ (by decide)
      _ = 3*n*n := by ring
  apply same (larger built size)
  intro X
  constructor
  · rintro ⟨⟨i,j⟩,hit⟩
    exact ⟨i,j,hit⟩
  · rintro ⟨i,j,hit⟩
    exact ⟨(i,j),hit⟩

private theorem occupied_fits (h : Fin n → Fin K) (I : Finset (Fin K)) :
    MonotoneDecides (K*(n+1)) (fun X => I ⊆ (sparseSupport X).image h) := by
  classical
  let test (c : Fin K) (X : Fin n → Bool) :=
    c ∈ I → ∃ i, h i = c ∧ X i = true
  have fits (c : Fin K) : MonotoneDecides n (test c) := by
    by_cases active : c ∈ I
    · have built := monotone_decides_exists (fun i X => h i = c ∧ X i = true)
        (fun i => bit_when (h i = c) i)
      have cap : Fintype.card (Fin n)*(0+1) = n := by simp
      rw [cap] at built
      exact same built (fun X => by simp [test,active])
    · exact same (larger (raw (.inl true)) (Nat.zero_le n)) (fun X => by simp [test,active])
  have built := monotone_decides_forall test fits
  rw [Fintype.card_fin] at built
  apply same built
  intro X
  simp only [test,Finset.subset_iff,Finset.mem_image,mem_sparseSupport]
  constructor
  · intro all c hc
    obtain ⟨i,color,active⟩ := all c hc
    exact ⟨i,active,color⟩
  · intro all c hc
    obtain ⟨i,active,color⟩ := all hc
    exact ⟨i,color,active⟩

private theorem neg_fits (h : Fin n → Fin K) (I : Finset (Fin K)) (i : Fin n) :
    MonotoneDecides n (fun X => colorNeg h I X i = true) := by
  classical
  by_cases active : h i ∈ I
  · have built := monotone_decides_exists (fun j X => (j ≠ i ∧ h j = h i) ∧ X j = true)
      (fun j => bit_when (j ≠ i ∧ h j = h i) j)
    have cap : Fintype.card (Fin n)*(0+1) = n := by simp
    rw [cap] at built
    exact same built (fun X => by simp [colorNeg,active,and_assoc])
  · exact same (larger (raw (.inl true)) (Nat.zero_le n))
      (fun X => by simp [colorNeg,active])

private theorem sim_fits {C : Circuit} (mono : Monotone2 C) (h : Fin n → Fin K)
    (I : Finset (Fin K)) :
    MonotoneDecides (n*n+C.size) (fun X =>
      C.eval (literalWord (colorMask h I X) (colorNeg h I X)) = true) := by
  let source : Fin (n+n) → Bool ⊕ (Fin n ⊕ Fin n) :=
    Fin.addCases (fun i => if h i ∈ I then .inr (.inl i) else .inl false)
      (fun i => .inr (.inr i))
  have built := monotone_decides_substitute (fun i X => colorNeg h I X i)
    (neg_fits h I) source C mono
  apply same built
  intro X
  suffices eq : (List.ofFn fun j => (source j).elim id (Sum.elim X (colorNeg h I X))) =
      literalWord (colorMask h I X) (colorNeg h I X) by simp only [eq]
  apply congrArg List.ofFn
  funext i
  refine Fin.addCases (motive := fun j =>
    (source j).elim id (Sum.elim X (colorNeg h I X)) =
      Fin.addCases (colorMask h I X) (colorNeg h I X) j) ?_ ?_ i
  · intro j
    by_cases active : h j ∈ I <;> simp [source,colorMask,active]
  · intro j
    simp only [source,Fin.addCases_right,Sum.elim_inr]

private def colorTestBudget (n K g : ℕ) : ℕ := K*(n+1)+n*n+2*(g+1)+1

private theorem color_test_fits {C : Circuit} (mono : Monotone2 C) (small : C.size ≤ 2*(g+1))
    (h : Fin n → Fin K) (I : Finset (Fin K)) :
    MonotoneDecides (colorTestBudget n K g) (colorTest C q d h I) := by
  classical
  by_cases enough : q ≤ I.card ∧ I.card ≤ q+d
  · have built := binary_test false (occupied_fits h I) (sim_fits mono h I)
    refine same (larger built ?_) (fun X => by simp [colorTest,enough.1,enough.2])
    simp only [colorTestBudget]
    omega
  · refine same (larger (raw (.inl false)) (Nat.zero_le (colorTestBudget n K g))) (fun X => ?_)
    change false = true ↔ colorTest C q d h I X
    constructor
    · intro wrong
      cases wrong
    · intro all
      exact (enough ⟨all.1,all.2.1⟩).elim

private def hashTestBudget (n K g : ℕ) : ℕ :=
  3*n*n+2^K*(colorTestBudget n K g+1)+1

/-- Explicit budget for the sparse-band compiler, including every hash and
every subset of its colors. -/
def sparseBandBudget (n D g : ℕ) : ℕ :=
  3^D*(n+1)*(hashTestBudget n (max 1 D) g+1)

private theorem hash_test_fits {C : Circuit} (mono : Monotone2 C) (small : C.size ≤ 2*(g+1))
    (h : Fin n → Fin K) :
    MonotoneDecides (hashTestBudget n K g) (fun X =>
      colorCollision h X ∨ ∃ I, colorTest C q d h I X) := by
  have chooseColors := monotone_decides_exists (colorTest C q d h) (color_test_fits mono small h)
  rw [Fintype.card_finset,Fintype.card_fin] at chooseColors
  exact binary_test true (collision_fits h) chooseColors

private theorem exists_sparse_evaluation {f : (Fin n → Bool) → Bool}
    (compiled : Cb (Fin n) g f) :
    ∃ P : (Fin n → Bool) → Prop, MonotoneDecides (sparseBandBudget n (q+d) g) P ∧
      ∀ X, OnHammingBand q d X →
        (∀ Y, OnHammingBand q d Y → Y ≤ X → f Y = true → f X = true) →
        (P X ↔ f X = true) := by
  classical
  obtain ⟨C,monotone,size,sound⟩ := dualRail n (g+1) f (hasCircuitSize_of_cb compiled)
  obtain ⟨H,card,hits⟩ := exists_sparse_perfect_hash_family n (q+d)
  let test (h : ↥H) (X : Fin n → Bool) := colorCollision h.val X ∨ ∃ I, colorTest C q d h.val I X
  let P (X : Fin n → Bool) := ∀ h : ↥H, test h X
  have each (h : ↥H) : MonotoneDecides (hashTestBudget n (max 1 (q+d)) g) (test h) :=
    hash_test_fits monotone size h.val
  have built := monotone_decides_forall test each
  rw [Fintype.card_coe] at built
  refine ⟨P,larger built (Nat.mul_le_mul_right _ card),fun X inside upward => ?_⟩
  apply sparse_hash_interpolation (C:=C) _ H hits X inside upward
  intro Y
  rw [literalWord_eq_append]
  exact sound Y

/-- A function with an ordinary circuit and monotone on a band of inputs
of weight at most D=q+d agrees there with a size 6^D poly(n,g)
monotone circuit. -/
theorem monotone_decides_sparse_band {f : (Fin n → Bool) → Bool}
    (compiled : Cb (Fin n) g f) (mono : HammingBandMonotone q d f) :
    ∃ P : (Fin n → Bool) → Prop, MonotoneDecides (sparseBandBudget n (q+d) g) P ∧
      ∀ X, OnHammingBand q d X → (P X ↔ f X = true) := by
  obtain ⟨P,fit,meaning⟩ := exists_sparse_evaluation (q:=q) (d:=d) compiled
  refine ⟨P,fit,fun X inside => meaning X inside fun Y inY le yes => ?_⟩
  have ordered := mono inY inside le
  rw [yes] at ordered
  cases out : f X
  · exact ((by decide : ¬ ((true : Bool) ≤ false)) (out ▸ ordered)).elim
  · rfl

/-- A Boolean membership test suffices to use the sparse compiler on an
arbitrary promise of bounded weight. Monotonicity is only required for
comparable members of the promise. -/
theorem monotone_decides_sparse_promise {D c : ℕ} {live f : (Fin n → Bool) → Bool}
    (member : Cb (Fin n) c live) (compiled : Cb (Fin n) g f)
    (mono : ∀ ⦃X Y⦄, hammingWeight X ≤ D → hammingWeight Y ≤ D →
      live X = true → live Y = true → X ≤ Y → f X ≤ f Y) :
    ∃ P : (Fin n → Bool) → Prop, MonotoneDecides (sparseBandBudget n D (g+c+1)) P ∧
      ∀ X, hammingWeight X ≤ D → live X = true → (P X ↔ f X = true) := by
  obtain ⟨P,fit,meaning⟩ := exists_sparse_evaluation (q:=0) (d:=D) (Cb.and compiled member)
  refine ⟨P,by simpa only [Nat.zero_add] using fit,fun X weight inX => ?_⟩
  have inside : OnHammingBand 0 D X := ⟨Nat.zero_le _,by simpa only [Nat.zero_add] using weight⟩
  have upward (Y : Fin n → Bool) (inY : OnHammingBand 0 D Y) (le : Y ≤ X)
      (yes : (f Y && live Y) = true) : (f X && live X) = true := by
    have both : f Y = true ∧ live Y = true := by simpa only [Bool.and_eq_true] using yes
    obtain ⟨answer,inPromise⟩ := both
    have ordered := mono (by simpa only [Nat.zero_add] using inY.2) weight inPromise inX le
    rw [answer] at ordered
    have trueX : f X = true := by
      cases out : f X
      · exact ((by decide : ¬ ((true : Bool) ≤ false)) (out ▸ ordered)).elim
      · rfl
    simp [trueX,inX]
  simpa only [inX,Bool.and_true] using meaning X inside upward

private theorem rank_fits (t : ℕ) :
    MonotoneDecides (n*(n-1)) (fun X : Fin n → Bool => t ≤ hammingWeight X) := by
  have built := monotone_decides_count_ge (fun i (X : Fin n → Bool) => X i)
    (fun i => raw (.inr i)) t
  simpa only [hammingWeight,Nat.mul_zero,Nat.zero_add] using built

/-- The sparse compiler can also fix both outside values of the band. -/
theorem monotone_compiles_sparse_band {f : (Fin n → Bool) → Bool}
    (compiled : Cb (Fin n) g f) (mono : HammingBandMonotone q d f) :
    MonotoneComputes (sparseBandBudget n (q+d) g+2*(n*(n-1))+2) (bandExtension q d f) := by
  obtain ⟨P,fit,meaning⟩ := monotone_decides_sparse_band compiled mono
  have guarded := binary_test false (rank_fits (n:=n) q) fit
  have built := binary_test true (rank_fits (n:=n) (q+d+1)) guarded
  have eq : n*(n-1)+(n*(n-1)+sparseBandBudget n (q+d) g+1)+1 =
      sparseBandBudget n (q+d) g+2*(n*(n-1))+2 := by omega
  rw [eq] at built
  refine same built (fun X => ?_)
  change q+d+1 ≤ hammingWeight X ∨ q ≤ hammingWeight X ∧ P X ↔
    bandExtension q d f X = true
  by_cases low : hammingWeight X < q
  · have upper : ¬ q+d+1 ≤ hammingWeight X := by omega
    simp [bandExtension_eq_of_below low,upper,not_le_of_gt low]
  · by_cases high : q+d < hammingWeight X
    · have upper : q+d+1 ≤ hammingWeight X := by omega
      simp [upper,bandExtension_eq_of_above high]
    · have inside : OnHammingBand q d X := ⟨Nat.le_of_not_gt low,Nat.le_of_not_gt high⟩
      have upper : ¬ q+d+1 ≤ hammingWeight X := by omega
      simp [upper,inside.1,bandExtension_eq_of_inside inside,meaning X inside]

/-- Separating the exponential term displays the dependence on the upper
weight D of the promise. -/
theorem sparseBandBudget_le_exp (n D g : ℕ) (room : D ≤ n) :
    sparseBandBudget n D g ≤ 6^D*(n+1)*(8*(n+1)^2+4*(g+3)) := by
  let K := max 1 D
  have colors : K ≤ n+1 := max_le (by omega) (room.trans (Nat.le_succ n))
  have bin : K*(n+1) ≤ (n+1)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right (n+1) colors
  have square : n*n ≤ (n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  have test : colorTestBudget n K g+1 ≤ 2*(n+1)^2+2*(g+2) := by
    simp only [colorTestBudget]
    omega
  have colorPower : 2^K ≤ 2*2^D := calc
    _ ≤ 2^(D+1) := Nat.pow_le_pow_right (by decide) (max_le (by omega) (by omega))
    _ = _ := by rw [pow_succ, Nat.mul_comm]
  have collision : 3*n*n+2 ≤ 3*(n+1)^2+2 := by
    rw [Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ square) _
  have one : 1 ≤ (2 : ℕ)^D := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have withFactor : 3*(n+1)^2+2 ≤ 2^D*(3*(n+1)^2+2) := by
    simpa only [one_mul] using (Nat.mul_le_mul_right (3*(n+1)^2+2) one)
  have branch : hashTestBudget n K g+1 ≤ 2^D*(8*(n+1)^2+4*(g+3)) := calc
    hashTestBudget n K g+1 = (3*n*n+2)+2^K*(colorTestBudget n K g+1) := by unfold hashTestBudget; ring
    _ ≤ (3*(n+1)^2+2)+(2*2^D)*(2*(n+1)^2+2*(g+2)) :=
      Nat.add_le_add collision (Nat.mul_le_mul colorPower test)
    _ ≤ 2^D*(3*(n+1)^2+2)+(2*2^D)*(2*(n+1)^2+2*(g+2)) :=
      Nat.add_le_add_right withFactor _
    _ = 2^D*(7*(n+1)^2+4*(g+2)+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  calc
    sparseBandBudget n D g ≤ 3^D*(n+1)*(2^D*(8*(n+1)^2+4*(g+3))) :=
      Nat.mul_le_mul_left _ branch
    _ = _ := by rw [show (6 : ℕ) = 3*2 by decide,mul_pow]; ring

/-- At a logarithmic upper weight the sparse-band budget is polynomial. -/
theorem sparseBandBudget_le_polynomial (n D g k : ℕ) (room : D ≤ n)
    (weight : 2^D ≤ (n+1)^k) :
    sparseBandBudget n D g ≤ (n+1)^(3*k+1)*(8*(n+1)^2+4*(g+3)) := by
  have power : (6 : ℕ)^D ≤ (n+1)^(3*k) := calc
    _ ≤ 8^D := Nat.pow_le_pow_left (by decide) _
    _ = ((2 : ℕ)^D)^3 := by rw [show (8 : ℕ) = 2^3 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm 3 D]
    _ ≤ ((n+1)^k)^3 := Nat.pow_le_pow_left weight _
    _ = _ := by rw [← pow_mul,Nat.mul_comm k 3]
  have bound := Nat.mul_le_mul_right ((n+1)*(8*(n+1)^2+4*(g+3))) power
  rw [pow_succ]
  exact (sparseBandBudget_le_exp n D g room).trans (by simpa only [Nat.mul_assoc] using bound)

end PEqualNP.ResolutionCover.SliceComparator
