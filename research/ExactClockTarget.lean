import ParityReachInterval
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.ExactClock

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open scoped BigOperators

variable {n L : ℕ}

abbrev Word (n L : ℕ) := Fin (n+L) → Bool

def data (X : Word n L) : Fin n → Bool := fun i => X (i.castAdd L)

def clock (X : Word n L) : Fin L → Bool := fun i => X (i.natAdd n)

def pack (x : Fin n → Bool) (y : Fin L → Bool) : Word n L := Fin.addCases x y

@[simp] theorem data_pack (x : Fin n → Bool) (y : Fin L → Bool) : data (pack x y) = x := by
  funext i
  simp [data,pack]

@[simp] theorem clock_pack (x : Fin n → Bool) (y : Fin L → Bool) : clock (pack x y) = y := by
  funext i
  simp [clock,pack]

theorem pack_order {x x' : Fin n → Bool} {y y' : Fin L → Bool}
    (lo : x ≤ x') (hi : y ≤ y') : pack x y ≤ pack x' y' := by
  intro i
  induction i using Fin.addCases with
  | left j => simpa [pack] using lo j
  | right j => simpa [pack] using hi j

@[simp] theorem pack_bottom : pack (fun _ : Fin n => false) (fun _ : Fin L => false) = fun _ => false := by
  funext i
  induction i using Fin.addCases <;> simp [pack]

def target (h : (Fin n → Bool) → Bool) (X : Word n L) : Bool :=
  xor (!(h (data X))) (decide (hammingWeight (clock X) % 2 = 1))

@[simp] theorem target_pack (h : (Fin n → Bool) → Bool) (x : Fin n → Bool) (y : Fin L → Bool) :
    target h (pack x y) = xor (!(h x)) (decide (hammingWeight y % 2 = 1)) := by
  simp [target]

private theorem weight_sum {w : ℕ} (X : Fin w → Bool) :
    hammingWeight X = ∑ i, (X i).toNat := by
  have bit (i) : (X i).toNat = if X i = true then 1 else 0 := by cases X i <;> rfl
  simp_rw [bit]
  rw [← Finset.sum_filter]
  simp [hammingWeight]

theorem weight_split (X : Word n L) :
    hammingWeight X = hammingWeight (data X) + hammingWeight (clock X) := by
  simp only [weight_sum]
  exact Fin.sum_univ_add (fun i => (X i).toNat)

theorem cb_target {g : ℕ} {h : (Fin n → Bool) → Bool} (source : Cb (Fin n) g h) :
    Cb (Fin (n+L)) (g+4*L+6) (target (L:=L) h) := by
  have dataGate : Cb (Fin (n+L)) g (fun X => h (data X)) :=
    Cmp.sel (fun i : Fin n => i.castAdd L) source
  have clockGate := Cb.bigXor (ι:=Fin (n+L)) (I:=Fin L) (s:=0)
    (φ:=fun j X => (clock X) j) (fun j => Cb.var (j.natAdd n))
  rw [Fintype.card_fin] at clockGate
  exact (dataGate.not.xor clockGate).mono (by omega)

end PEqualNP.ResolutionCover.SliceComparator.ExactClock
