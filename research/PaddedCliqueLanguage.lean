import PolynomialCliqueTransfer
import PEqualNP.MetaComplexity.L019

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PEqualNP.MonotoneMatching (Edge IsClique)
open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.MetaComplexity (L019)
open BinaryWeights (cliqueDecision cliqueDecision_true)

abbrev CliquePorts (n : ℕ) := Edge n ⊕ Fin (n+1)

def oneHot {n : ℕ} (label : Fin (n+1) → Bool) (k : Fin (n+1)) : Bool :=
  (List.finRange (n+1)).all (fun i => label i == decide (i=k))

theorem oneHot_true {n : ℕ} (label : Fin (n+1) → Bool) (k : Fin (n+1)) :
    oneHot label k = true ↔ ∀ i, label i = decide (i=k) := by
  simp [oneHot, List.all_eq_true]

noncomputable def variableCliqueDecision (n : ℕ) (x : CliquePorts n → Bool) : Bool :=
  (List.finRange (n+1)).any
    (fun k => oneHot (fun i => x (.inr i)) k && cliqueDecision k (fun e => x (.inl e)))

theorem variableCliqueDecision_true {n : ℕ} (x : CliquePorts n → Bool) :
    variableCliqueDecision n x = true ↔
    ∃ k : Fin (n+1), (∀ i, x (.inr i) = decide (i=k)) ∧
      ∃ S, IsClique k (fun e => x (.inl e)) S := by
  simp [variableCliqueDecision, List.any_eq_true, oneHot_true, cliqueDecision_true]

private theorem cb_oneHot {n : ℕ} (k : Fin (n+1)) :
    Cb (CliquePorts n) ((n+1)*2+1) (fun x => oneHot (fun i => x (.inr i)) k) := by
  have read (i : Fin (n+1)) :
      Cb (CliquePorts n) 1 (fun x => x (.inr i) == decide (i=k)) := by
    by_cases same : i=k
    · simpa [same] using Cb.mono (Cb.var (ι:=CliquePorts n) (.inr i)) (by decide : 0≤1)
    · simpa [same] using Cb.not (Cb.var (ι:=CliquePorts n) (.inr i))
  simpa [oneHot] using fa_listAnd read (List.finRange (n+1))

theorem cb_variableCliqueDecision {n b : ℕ}
    (fixed : ∀ k : Fin (n+1), Cb (Edge n) b (cliqueDecision k)) :
    Cb (CliquePorts n) ((n+1)*((n+1)*2+b+3)+1) (variableCliqueDecision n) := by
  have test (k : Fin (n+1)) :
      Cb (CliquePorts n) ((n+1)*2+b+2)
        (fun x => oneHot (fun i => x (.inr i)) k && cliqueDecision k (fun e => x (.inl e))) := by
    have rewire : Cb (CliquePorts n) b (fun x => cliqueDecision k (fun e => x (.inl e))) :=
      Cmp.sel Sum.inl (fixed k)
    exact Cb.mono (Cb.and (cb_oneHot k) rewire) (by omega)
  have size : (n+1)*2+b+2+1 = (n+1)*2+b+3 := by omega
  unfold variableCliqueDecision
  simpa only [List.length_finRange, size] using
    fa_listOr test (List.finRange (n+1))

def paddedCliqueLength (n : ℕ) : ℕ := n*n+(n+1)

theorem paddedCliqueLength_strictMono : StrictMono paddedCliqueLength := by
  intro a b lt
  unfold paddedCliqueLength
  exact add_lt_add_of_le_of_lt (Nat.mul_le_mul lt.le lt.le) (by omega)

def cliqueAddress {n : ℕ} : CliquePorts n → Fin (paddedCliqueLength n)
  | .inl e =>
    ⟨e.val.1.val*n+e.val.2.val, by
      have row : (e.val.1.val+1)*n ≤ n*n := Nat.mul_le_mul_right n e.val.1.isLt
      rw [Nat.add_mul, Nat.one_mul] at row
      have col := Nat.add_lt_add_left e.val.2.isLt (e.val.1.val*n)
      unfold paddedCliqueLength
      omega⟩
  | .inr k =>
    ⟨n*n+k.val, by have := k.isLt; unfold paddedCliqueLength; omega⟩

noncomputable def paddedCliqueValue (n : ℕ) (x : Fin (paddedCliqueLength n) → Bool) : Bool :=
  variableCliqueDecision n (fun i => x (cliqueAddress i))

/-- Adjacency matrix followed by an exact one-hot cardinality field.
All other lengths and malformed cardinality fields are rejected. -/
def PaddedClique : Language Bool :=
  {word | ∃ (n : ℕ) (x : Fin (paddedCliqueLength n) → Bool),
    List.ofFn x = word ∧ paddedCliqueValue n x = true}

theorem paddedClique_mem_ofFn {n : ℕ} (x : Fin (paddedCliqueLength n) → Bool) :
    List.ofFn x ∈ PaddedClique ↔ paddedCliqueValue n x = true := by
  constructor
  · rintro ⟨m, y, same, accept⟩
    have lengths : paddedCliqueLength m = paddedCliqueLength n := by
      simpa using congrArg List.length same
    have equal := paddedCliqueLength_strictMono.injective lengths
    subst m
    rwa [List.ofFn_injective same] at accept
  · exact fun accept => ⟨n, x, rfl, accept⟩

theorem paddedClique_in_PPoly_of_slices {b : Polynomial ℕ}
    (fixed : ∀ n (k : Fin (n+1)), Cb (Edge n) (b.eval n) (cliqueDecision k)) :
    PaddedClique ∈ PPoly := by
  let P : Polynomial ℕ := (Polynomial.X+1)*((Polynomial.X+1)*2+b+3)+2
  refine ⟨P, (L019 P.eval PaddedClique).mpr ?_⟩
  have evaluate (m : ℕ) : P.eval m = (m+1)*((m+1)*2+b.eval m+3)+2 := by
    simp [P, Polynomial.eval_mul]
  intro m
  by_cases possible : ∃ n, paddedCliqueLength n=m
  · obtain ⟨n, rfl⟩ := possible
    refine ⟨paddedCliqueValue n, fun x => (paddedClique_mem_ofFn x).symm, ?_⟩
    have native := cb_variableCliqueDecision (fixed n)
    obtain ⟨c, legal, count, reads⟩ :=
      hasCircuitSize_of_bit_taps (@cliqueAddress n) native
    refine ⟨c, legal, count.trans ?_, reads⟩
    rw [evaluate]
    rw [Nat.add_assoc, show 1+1=2 by decide]
    have width : n ≤ paddedCliqueLength n := by unfold paddedCliqueLength; omega
    have polynomial : b.eval n ≤ b.eval (paddedCliqueLength n) := polynomial_eval_mono b width
    gcongr
  · refine ⟨fun _ => false, ?_, ?_⟩
    · intro x
      constructor
      · simp
      · rintro ⟨n, y, same, _⟩
        exact (possible ⟨n, by simpa using congrArg List.length same⟩).elim
    · obtain ⟨c, legal, count, reads⟩ := hasCircuitSize_of_bit_taps
        (ι:=Empty) (m:=m) Empty.elim (Cb.const (ι:=Empty) false)
      exact ⟨c, legal, count.trans (by rw [evaluate]; omega), reads⟩

/-- The same family of rational optimizers decides CLIQUE with the clique
size supplied as part of the input. -/
theorem paddedClique_in_PPoly_of_oneTwo_optimizers {p : Polynomial ℕ}
    (opt : OneTwoOptimizers p) : PaddedClique ∈ PPoly := by
  obtain ⟨b, fixed⟩ := clique_fixed_size_of_oneTwo_optimizers opt
  exact paddedClique_in_PPoly_of_slices fixed

end PEqualNP.ResolutionCover.RationalSimulation
