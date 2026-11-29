import GirthBase
import Suffix

namespace PEqualNP.SparseGirth

open PEqualNP.Outside.L_meta_61145
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.SparseDegree
open PEqualNP.SparseTriples (finSets_varCost)

variable {v n m : Nat}

private noncomputable def rowSignal (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    (i : Fin 3) (j : Fin n) (a : Fin (degree E i j)) : Sig v :=
  p (rowAt E i ⟨j,a⟩)

noncomputable def modeSignal (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    (K : Gadget E) : Sig v :=
  suffixSignal (fun _ : Fin (degree E K.1 K.2.1) => ())
    (rowSignal E p K.1 K.2.1) K.2.2

theorem mode_true (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    (i : Fin 3) (j : Fin n) (a : Fin (degree E i j)) (X : Fin v → Bool) :
    modeSignal E p ⟨i,⟨j,a⟩⟩ X = true ↔
      ∃ b : Fin (degree E i j), a ≤ b ∧ p (rowAt E i ⟨j,b⟩) X = true := by
  simp only [modeSignal, suffix_true, rowSignal, true_and]

private noncomputable def localStock (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    (i : Fin 3) (j : Fin n) : Set (Sig v) :=
  Set.range (fun a : Fin (degree E i j) => modeSignal E p ⟨i,⟨j,a⟩⟩) ∪
    Set.range (fun a : Fin (degree E i j) => bnt (modeSignal E p ⟨i,⟨j,a⟩⟩))

private theorem sum_degrees (E : Fin m → Fin 3 → Fin n) (i : Fin 3) :
    (∑ j : Fin n, degree E i j) = m := by
  calc
    _ = Fintype.card (Position E i) := by simp [Position, Fintype.card_sigma]
    _ = m := by simpa only [Fintype.card_fin] using Fintype.card_congr (positions E i)

private theorem axis_plan (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    {A : Set (Sig v)} (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) (i : Fin 3) :
    Build A (⋃ j : Fin n, localStock E p i j) (2*m) := by
  have plan := finSets_varCost (localStock E p i) (fun j => 2 * degree E i j) (fun j =>
    suffixes_with_negations (fun _ : Fin (degree E i j) => ()) (rowSignal E p i j)
      (fun a => hp (rowAt E i ⟨j,a⟩)) hfalse)
  rw [← Finset.mul_sum, sum_degrees E i] at plan
  exact plan

theorem mode_plan (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A (Set.range (modeSignal E p) ∪ Set.range (fun K => bnt (modeSignal E p K))) (6*m) := by
  have plan := finSets (fun i : Fin 3 => ⋃ j : Fin n, localStock E p i j) (2*m)
    (axis_plan E p hp hfalse)
  refine relax plan le_rfl ?_ (by omega)
  rintro _ (⟨⟨i,⟨j,a⟩⟩, rfl⟩ | ⟨⟨i,⟨j,a⟩⟩, rfl⟩)
  · exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Or.inl ⟨a,rfl⟩⟩⟩
  · exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Or.inr ⟨a,rfl⟩⟩⟩

private theorem tail_positive {d : Nat} (p : Fin d → Bool) (a : Fin d) :
    0 < Chain.Tail p a.castSucc ↔ ∃ b : Fin d, a ≤ b ∧ p b = true := by
  classical
  constructor
  · intro positive
    by_contra miss
    have zero : Chain.Tail p a.castSucc = 0 := by
      unfold Chain.Tail
      apply Finset.sum_eq_zero
      intro b hb
      have before : a ≤ b := (Finset.mem_filter.mp hb).2
      cases mk : p b
      · simp
      · exact (miss ⟨b,before,mk⟩).elim
    omega
  · rintro ⟨b,before,mark⟩
    have atTail : b ∈ (Finset.univ : Finset (Fin d)).filter (fun r => a.castSucc.val ≤ r.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,before⟩
    have lower : Chain.bit (p b) ≤ ∑ r ∈ (Finset.univ : Finset (Fin d)).filter
        (fun r => a.castSucc.val ≤ r.val), Chain.bit (p r) :=
      Finset.single_le_sum (fun r _ => Nat.zero_le (Chain.bit (p r))) atTail
    rw [mark, Chain.bit_true] at lower
    exact Nat.lt_of_succ_le lower

theorem modeSignal_eq_of_route (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    {x : Menu n} {S : Finset (Fin m)} {mode : Mode E} (route : RouteValid E x S mode)
    (X : Fin v → Bool) (rows : ∀ r, p r X = true ↔ r ∈ S) (K : Gadget E) :
    modeSignal E p K X = mode K := by
  obtain ⟨i,⟨j,a⟩⟩ := K
  have value := Chain.flow_tail (route i j) a.castSucc
  rw [flow_cast] at value
  have positive : mode ⟨i,⟨j,a⟩⟩ = true ↔ 0 < Chain.Tail (mark E i j S) a.castSucc := by
    rw [← value]
    cases b : mode ⟨i,⟨j,a⟩⟩ <;> simp
  apply Bool.eq_iff_iff.mpr
  rw [mode_true, positive, tail_positive]
  simp only [rows, mark, decide_eq_true_eq]

theorem mode_valid (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    (x : Menu n) (S : Finset (Fin m)) (old : Old E x S)
    (X : Fin v → Bool) (rows : ∀ r, p r X = true ↔ r ∈ S) :
    RouteValid E x S (fun K => modeSignal E p K X) := by
  obtain ⟨mode,route,_⟩ := route_existsUnique E old
  have same : (fun K => modeSignal E p K X) = mode := funext (modeSignal_eq_of_route E p route X rows)
  rw [same]
  exact route

end PEqualNP.SparseGirth
