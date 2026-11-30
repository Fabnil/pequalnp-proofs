import SparseBandMonotoneCompiler
import PEqualNP.MetaComplexity.Helpers.LadderDual

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.MetaComplexity.Ladder (ld_dual ld_dual_spec)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb Cmp cnt cnt_compl)
open MinPlus (MonotoneDecides monotone_decides_substitute)

variable {n q d a g : ℕ}

def complementWord (X : Fin n → Bool) : Fin n → Bool := fun i => !X i

def deMorganDual (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Bool :=
  !(f (complementWord X))

@[simp] theorem complementWord_twice (X : Fin n → Bool) :
    complementWord (complementWord X) = X := by
  funext i
  simp [complementWord]

private theorem not_le_not_bit {b c : Bool} (ordered : b ≤ c) : (!c) ≤ (!b) := by
  cases b <;> cases c <;> simp_all

theorem complementWord_antitone : Antitone (complementWord (n := n)) :=
  fun _ _ ordered i => not_le_not_bit (ordered i)

theorem hammingWeight_complementWord (X : Fin n → Bool) :
    hammingWeight (complementWord X) = n-hammingWeight X := by
  simpa [complementWord, hammingWeight, cnt, Fin.isLt] using cnt_compl X

theorem onHammingBand_complementWord (room : q+d ≤ n) (X : Fin n → Bool) :
    OnHammingBand (n-(q+d)) d (complementWord X) ↔ OnHammingBand q d X := by
  have cap : hammingWeight X ≤ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  simp only [OnHammingBand, hammingWeight_complementWord]
  omega

theorem deMorganDual_bandMonotone {f : (Fin n → Bool) → Bool} (room : q+d ≤ n)
    (mono : HammingBandMonotone q d f) : HammingBandMonotone (n-(q+d)) d (deMorganDual f) := by
  intro X Y low high ordered
  have onX : OnHammingBand q d (complementWord X) :=
    (onHammingBand_complementWord room (complementWord X)).mp (by simpa only [complementWord_twice] using low)
  have onY : OnHammingBand q d (complementWord Y) :=
    (onHammingBand_complementWord room (complementWord Y)).mp (by simpa only [complementWord_twice] using high)
  exact not_le_not_bit (mono onY onX (complementWord_antitone ordered))

theorem deMorganDual_cb {f : (Fin n → Bool) → Bool} (compiled : Cb (Fin n) g f) :
    Cb (Fin n) (g+n+1) (deMorganDual f) := by
  have bits (i : Fin n) : Cb (Fin n) 1 (fun X => !X i) := Cb.not (Cb.var i)
  have complement : Cmp (Fin n) (Fin n) n complementWord := by
    simpa only [Fintype.card_fin, Nat.mul_one] using (Cmp.ofBits (F := complementWord) bits)
  have dual := Cb.not (Cb.comp complement compiled)
  exact Cb.mono dual (by omega)

private theorem not_eval_iff {b : Bool} {P : Prop} (correct : b = true ↔ P) :
    (!b) = true ↔ ¬ P := by
  cases b <;> simp_all

/-- Dualizing an AND/OR circuit preserves its gate budget. The standard
true and false input wires exchange roles in the dual. -/
theorem monotone_decides_deMorganDual {P : (Fin n → Bool) → Prop}
    (compiled : MonotoneDecides a P) : MonotoneDecides a (fun X => ¬ P (complementWord X)) := by
  obtain ⟨C, fit, mono, correct⟩ := compiled
  have basis (h) (used : h ∈ C.gates) :
      (h.op = .and ∨ h.op = .or) ∧ h.inputs.length ≤ 2 :=
    ⟨by simpa using (mono h used).1, (mono h used).2⟩
  have spec := ld_dual_spec (n+2) C.gates basis
  let D : Circuit := ⟨ld_dual (n+2) C.gates, C.output⟩
  have dMono : Monotone2 D := by
    intro h used
    exact ⟨by simpa using (spec.2.1 h used).1, (spec.2.1 h used).2⟩
  have dSize : D.size = C.size := spec.1
  let constants (i : Fin 2) : Bool := decide (i.val = 0)
  let source : Fin (n+2) → Bool ⊕ (Fin n ⊕ Fin 0) :=
    Fin.addCases (fun i => .inr (.inl i)) (fun i => .inl (constants i))
  let empty (j : Fin 0) : (Fin n → Bool) → Bool := Fin.elim0 j
  obtain ⟨E, ready, eMono, meaning⟩ :=
    monotone_decides_substitute (a := 0) empty (fun j => Fin.elim0 j) source D dMono
  have budget : E.size ≤ a := ready.2.2.2.trans (by
    simpa only [Nat.mul_zero, Nat.zero_add, dSize] using fit.2.2.2)
  refine ⟨E, ⟨ready.1, ready.2.1, ready.2.2.1, budget⟩, eMono, fun X => (meaning X).trans ?_⟩
  let xs : Fin (n+2) → Bool := Fin.addCases X constants
  have values : (fun j => (source j).elim id (Sum.elim X (fun i => empty i X))) = xs := by
    funext j
    refine Fin.addCases (motive := fun k =>
      (source k).elim id (Sum.elim X (fun i => empty i X)) = xs k) ?_ ?_ j
    · intro i
      simp only [source, xs, Fin.addCases_left, Sum.elim_inr, Sum.elim_inl]
    · intro i
      simp only [source, xs, Fin.addCases_right, Sum.elim_inl, id_eq]
  have extended : List.ofFn xs = List.ofFn X ++ [true,false] := by
    rw [show xs = Fin.addCases X constants by rfl, ofFn_addCases]
    rfl
  have complemented : (List.ofFn fun i => !xs i) = input (complementWord X) := calc
    _ = (List.ofFn xs).map Bool.not := by simp only [List.map_ofFn, Function.comp_def]
    _ = _ := by rw [extended, input, List.map_append, List.map_ofFn]; rfl
  have eval : D.eval (List.ofFn xs) = !(C.eval (input (complementWord X))) := by
    have reading := spec.2.2 C.output fit.2.2.1 xs
    rw [complemented] at reading
    exact reading
  change D.eval (List.ofFn fun j => (source j).elim id (Sum.elim X (fun i => empty i X))) = true ↔ _
  rw [values, eval]
  exact not_eval_iff (correct (complementWord X))

/-- The sparse compiler has the same guarantee on the dual band, with the
number of zeros as its sparsity parameter. -/
theorem monotone_decides_dense_band {f : (Fin n → Bool) → Bool} (room : q+d ≤ n)
    (compiled : Cb (Fin n) g f) (mono : HammingBandMonotone q d f) :
    ∃ P : (Fin n → Bool) → Prop, MonotoneDecides (sparseBandBudget n (n-q) (g+n+1)) P ∧
      ∀ X, OnHammingBand q d X → (P X ↔ f X = true) := by
  obtain ⟨Q, built, correct⟩ :=
    monotone_decides_sparse_band (deMorganDual_cb compiled) (deMorganDual_bandMonotone room mono)
  have cap : n-(q+d)+d = n-q := by omega
  rw [cap] at built
  refine ⟨fun X => ¬ Q (complementWord X), monotone_decides_deMorganDual built, ?_⟩
  intro X legal
  have onX := correct (complementWord X) ((onHammingBand_complementWord room X).mpr legal)
  change (¬ Q (complementWord X)) ↔ f X = true
  rw [onX, deMorganDual, complementWord_twice]
  cases f X <;> simp

/-- Choose the smaller of the upper bound on ones and the upper bound on zeros. -/
theorem monotone_decides_band_by_extremes {f : (Fin n → Bool) → Bool} (room : q+d ≤ n)
    (compiled : Cb (Fin n) g f) (mono : HammingBandMonotone q d f) :
    ∃ P : (Fin n → Bool) → Prop,
      MonotoneDecides (sparseBandBudget n (min (q+d) (n-q)) (g+n+1)) P ∧
      ∀ X, OnHammingBand q d X → (P X ↔ f X = true) := by
  by_cases sparse : q+d ≤ n-q
  · rw [min_eq_left sparse]
    exact monotone_decides_sparse_band (Cb.mono compiled (by omega)) mono
  · rw [min_eq_right (le_of_not_ge sparse)]
    exact monotone_decides_dense_band room compiled mono

end PEqualNP.ResolutionCover.SliceComparator
