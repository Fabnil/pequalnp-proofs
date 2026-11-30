import UnambiguousSearch
import OrdinaryCircuitBridge
import PolynomialCliqueTransfer
import PEqualNP.Library.L045
import PEqualNP.CircuitLowerBounds.L006
import PEqualNP.Library.Universal.Prims

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (SIZE)
open PEqualNP.MetaComplexity (HasCircuitSize)
open PEqualNP.Library (NP P)
open PEqualNP.Library.Universal (pairB unpairB unpairB_pairB cpt_unpairB)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.ResolutionCover.RationalSimulation (polynomial_eval_mono)
open Polynomial (X)

private def witnessPrefix {B : ℕ} (k : Fin (B+1)) (w : Fin B → Bool) : Fin k.val → Bool :=
  fun j => w (j.castLE (Nat.le_of_lt_succ k.isLt))

private theorem exists_witnessPrefix {B : ℕ} (raw : List Bool) (bound : raw.length ≤ B) :
    ∃ (w : Fin B → Bool) (k : Fin (B+1)), List.ofFn (witnessPrefix k w) = raw := by
  let k : Fin (B+1) := ⟨raw.length, by omega⟩
  let w (j : Fin B) := raw.getD j.val false
  refine ⟨w,k,?_⟩
  change (List.ofFn fun j : Fin raw.length => raw.getD j.val false) = raw
  have same : (fun j : Fin raw.length => raw.getD j.val false) = raw.get := by
    funext j
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  rw [same,List.ofFn_get]

/-- Wires for the unary header followed by the input and the requested witness prefix. -/
private def pairInput {n k : ℕ} (x : Fin n → Bool) (w : Fin k → Bool) :
    Fin ((n+1)+(n+k)) → Bool :=
  Fin.addCases (fun j : Fin (n+1) => decide (j.val < n)) (Fin.addCases x w)

private theorem pairInput_ofFn {n k : ℕ} (x : Fin n → Bool) (w : Fin k → Bool) :
    List.ofFn (pairInput x w) = pairB (List.ofFn x) (List.ofFn w) := by
  have header : (List.ofFn fun j : Fin (n+1) => decide (j.val < n)) =
      List.replicate n true ++ [false] := by
    rw [List.ofFn_succ_last]
    simp [List.ofFn_const]
  unfold pairInput
  rw [ofFn_addCases,ofFn_addCases,header]
  simp [pairB,PEqualNP.Library.Universal.un,List.append_assoc]

private theorem cmp_pairInput {n B : ℕ} (k : Fin (B+1)) :
    Cmp (Fin n ⊕ Fin B) (Fin ((n+1)+(n+k.val))) 2 (fun w =>
      pairInput (w ∘ Sum.inl) (witnessPrefix k (w ∘ Sum.inr))) := by
  let Stock := (Fin n ⊕ Fin B) ⊕ Bool
  let payload : Fin (n+k.val) → Stock := Fin.addCases
    (fun j => .inl (.inl j)) (fun j => .inl (.inr (j.castLE (Nat.le_of_lt_succ k.isLt))))
  let address : Fin ((n+1)+(n+k.val)) → Stock :=
    Fin.addCases (fun j => .inr (decide (j.val < n))) payload
  have constants : Cmp (Fin n ⊕ Fin B) Bool 2 (fun _ => id) := by
    simpa only [Fintype.card_bool,Nat.mul_one] using
      (Cmp.ofBits (ι := Fin n ⊕ Fin B) (F := fun _ => id) (fun b : Bool => Cb.const b))
  apply Cmp.congr (Cmp.comp (Cmp.keep constants) (Cmp.wire address))
  intro w j
  refine Fin.addCases (motive := fun j => Sum.elim w id (address j) =
    pairInput (w ∘ Sum.inl) (witnessPrefix k (w ∘ Sum.inr)) j) ?_ ?_ j
  · intro i
    simp [address,pairInput]
  · intro t
    simp only [address,pairInput,Fin.addCases_right]
    refine Fin.addCases (motive := fun t => Sum.elim w id (payload t) =
      Fin.addCases (w ∘ Sum.inl) (witnessPrefix k (w ∘ Sum.inr)) t) ?_ ?_ t
    · intro i
      simp [payload]
    · intro i
      simp [payload,witnessPrefix]

private theorem cb_verifyPrefix {check : List Bool × List Bool → Bool} {d : Polynomial ℕ}
    (small : ({s | check (unpairB s) = true} : Language Bool) ∈ SIZE d.eval)
    (n B : ℕ) (k : Fin (B+1)) :
    Cb (Fin n ⊕ Fin B) (2*d.eval (2*n+B+1)+3) (fun w =>
      check (List.ofFn (w ∘ Sum.inl),List.ofFn (witnessPrefix k (w ∘ Sum.inr)))) := by
  let width := (n+1)+(n+k.val)
  obtain ⟨C,fan,bound,sound⟩ := small width
  have checked : HasCircuitSize width (fun w => check (unpairB (List.ofFn w))) (d.eval width) :=
    ⟨C,fan,bound,fun w => Bool.eq_iff_iff.mpr (sound (List.ofFn w) (by simp))⟩
  have lengthBound : width ≤ 2*n+B+1 := by
    have := k.isLt
    dsimp [width]
    omega
  have budget : d.eval width ≤ d.eval (2*n+B+1) := polynomial_eval_mono d lengthBound
  have allowance : 2+(2*d.eval width+1) ≤ 2*d.eval (2*n+B+1)+3 := by omega
  have built := Cb.comp (cmp_pairInput (n := n) k) (cb_of_hasCircuitSize checked)
  apply Cb.congr (built.mono allowance)
  intro w
  change check (unpairB (List.ofFn (pairInput (w ∘ Sum.inl) (witnessPrefix k (w ∘ Sum.inr))))) = _
  rw [pairInput_ofFn,unpairB_pairB]

/-- Every language in NP has a family of finite Boolean verifiers with a fixed
polynomial witness width, accepting witnesses of any length up to that width. -/
theorem exists_polynomial_witness_verifiers {L : Language Bool} (member : L ∈ NP) :
    ∃ (b g : Polynomial ℕ) (V : (n : ℕ) → (Fin n → Bool) → (Fin (b.eval n) → Bool) → Bool),
      (∀ n, ChecksWitness (g.eval n) (V n)) ∧
      ∀ n x, List.ofFn x ∈ L ↔ ∃ w,V n x w = true := by
  obtain ⟨R,b,⟨check,correct,computable⟩,bound,recognizes⟩ := PEqualNP.Library.L045 L member
  let language : Language Bool := {s | check (unpairB s) = true}
  have inP : language ∈ P := ⟨fun s => check (unpairB s),fun _ => Iff.rfl,
    PEqualNP.Library.Machines.cpt_comp cpt_unpairB computable⟩
  obtain ⟨d,small⟩ := PEqualNP.CircuitLowerBounds.L006 inP
  let g : Polynomial ℕ := (b+1)*(2*(d.comp (2*X+b+1))+4)+1
  let V (n : ℕ) (x : Fin n → Bool) (w : Fin (b.eval n) → Bool) : Bool :=
    decide (∃ k : Fin (b.eval n+1), check (List.ofFn x,List.ofFn (witnessPrefix k w)) = true)
  refine ⟨b,g,V,?_,?_⟩
  · intro n
    have joined := Cb.bigOr (fun k : Fin (b.eval n+1) => cb_verifyPrefix small n (b.eval n) k)
    rw [Fintype.card_fin] at joined
    have exactBudget : (b.eval n+1)*(2*d.eval (2*n+b.eval n+1)+3+1)+1 = g.eval n := by
      simp [g,Polynomial.eval_comp,Nat.add_assoc]
    rw [exactBudget] at joined
    apply Cb.congr joined
    intro w
    apply Bool.eq_iff_iff.mpr
    simp [V]
  · intro n x
    constructor
    · intro accepted
      obtain ⟨raw,rel⟩ := (recognizes (List.ofFn x)).mp accepted
      have lengthBound : raw.length ≤ b.eval n := by
        simpa using bound (List.ofFn x) raw rel
      obtain ⟨w,k,read⟩ := exists_witnessPrefix raw lengthBound
      refine ⟨w,decide_eq_true ?_⟩
      exact ⟨k,(correct _).mp (by simpa only [read] using rel)⟩
    · rintro ⟨w,accepted⟩
      have present : ∃ k : Fin (b.eval n+1),
          check (List.ofFn x,List.ofFn (witnessPrefix k w)) = true := decide_eq_true_eq.mp accepted
      obtain ⟨k,checked⟩ := present
      exact (recognizes _).mpr ⟨_,(correct _).mpr checked⟩

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
