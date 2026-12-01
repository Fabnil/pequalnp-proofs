import HammingBandMonotoneCompiler

namespace PEqualNP.ResolutionCover.SliceComparator.StateBandParameters

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open scoped BigOperators

abbrev Word (n : ℕ) := Fin n → Bool

variable {m h : ℕ}

/-- Positive and negative parameter ports come after the state ports. -/
def encode (x : Word m) (t : Word h) : Word (m + h + h) :=
  Fin.addCases (Fin.addCases x t) (fun i => !t i)

def statePart (w : Word (m + h + h)) : Word m :=
  fun i => w ((i.castAdd h).castAdd h)

def positivePart (w : Word (m + h + h)) : Word h :=
  fun i => w ((Fin.natAdd m i).castAdd h)

def negativePart (w : Word (m + h + h)) : Word h :=
  fun i => w (Fin.natAdd (m + h) i)

def combined (f : Word m → Word h → Bool) (w : Word (m + h)) : Bool :=
  f (fun i => w (i.castAdd h)) (fun i => w (Fin.natAdd m i))

/-- A pair with two true bits makes the extension true. In its absence,
every pair must supply a true bit before evaluating the source. -/
def extendRails (f : Word m → Word h → Bool) (w : Word (m + h + h)) : Bool :=
  decide (∃ i, positivePart w i = true ∧ negativePart w i = true) ||
    (decide (∀ i, positivePart w i = true ∨ negativePart w i = true) &&
      f (statePart w) (positivePart w))

@[simp] theorem statePart_encode (x : Word m) (t : Word h) :
    statePart (encode x t) = x := by
  funext i
  simp [statePart, encode]

@[simp] theorem positivePart_encode (x : Word m) (t : Word h) :
    positivePart (encode x t) = t := by
  funext i
  simp [positivePart, encode]

@[simp] theorem negativePart_encode (x : Word m) (t : Word h) :
    negativePart (encode x t) = fun i => !t i := by
  funext i
  simp [negativePart, encode]

@[simp] theorem encode_parts (w : Word (m + h + h)) :
    Fin.addCases (Fin.addCases (statePart w) (positivePart w)) (negativePart w) = w := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k
      simp [statePart]
    · intro k
      simp [positivePart]
  · intro j
    simp [negativePart]

private theorem weight_eq_sum {n : ℕ} (w : Word n) :
    hammingWeight w = ∑ i, (w i).toNat := by
  have bit (i : Fin n) : (w i).toNat = if w i = true then 1 else 0 := by
    cases w i <;> rfl
  simp_rw [bit]
  rw [← Finset.sum_filter]
  simp [hammingWeight]

@[simp] theorem weight_encode (x : Word m) (t : Word h) :
    hammingWeight (encode x t) = hammingWeight x + h := by
  have pairWeights :
      (∑ i : Fin h, (t i).toNat) + ∑ i : Fin h, (!t i).toNat = h := by
    rw [← Finset.sum_add_distrib]
    have perBit (i : Fin h) : (t i).toNat + (!t i).toNat = 1 := by
      cases t i <;> rfl
    simp [perBit]
  simp only [encode, weight_eq_sum, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  rw [Nat.add_assoc, pairWeights]

private theorem rails_coherent {p n : Word h}
    (complete : ∀ i, p i = true ∨ n i = true)
    (separate : ¬ ∃ i, p i = true ∧ n i = true) : n = fun i => !p i := by
  funext i
  cases hp : p i with
  | false =>
    rcases complete i with wrong | hit
    · simp [hp] at wrong
    · simpa only [hp, Bool.not_false] using hit
  | true =>
    cases hn : n i with
    | false => rfl
    | true => exact (separate ⟨i, hp, hn⟩).elim

@[simp] theorem extendRails_encode (f : Word m → Word h → Bool) (x : Word m) (t : Word h) :
    extendRails f (encode x t) = f x t := by
  simp [extendRails]

/-- Only the state coordinates determine membership in the original band. -/
def StateBandMonotone (q d : ℕ) (f : Word m → Word h → Bool) : Prop :=
  ∀ t, HammingBandMonotone q d (fun x => f x t)

theorem extendRails_bandMonotone {q d : ℕ} {f : Word m → Word h → Bool}
    (mono : StateBandMonotone q d f) :
    HammingBandMonotone (q + h) d (extendRails f) := by
  intro x y insideX insideY ordered
  apply Bool.le_iff_imp.mpr
  intro yes
  have orderedState : statePart x ≤ statePart y := fun i => ordered _
  have orderedPositive : positivePart x ≤ positivePart y := fun i => ordered _
  have orderedNegative : negativePart x ≤ negativePart y := fun i => ordered _
  by_cases inconsistent : ∃ i, positivePart y i = true ∧ negativePart y i = true
  · simp [extendRails, inconsistent]
  have separateX : ¬ ∃ i, positivePart x i = true ∧ negativePart x i = true := by
    rintro ⟨i, up, down⟩
    exact inconsistent ⟨i, Bool.le_iff_imp.mp (orderedPositive i) up,
      Bool.le_iff_imp.mp (orderedNegative i) down⟩
  have accepted : (∀ i, positivePart x i = true ∨ negativePart x i = true) ∧
      f (statePart x) (positivePart x) = true := by
    simpa [extendRails, separateX] using yes
  have completeY (i : Fin h) : positivePart y i = true ∨ negativePart y i = true :=
    (accepted.1 i).imp (Bool.le_iff_imp.mp (orderedPositive i)) (Bool.le_iff_imp.mp (orderedNegative i))
  have negX := rails_coherent accepted.1 separateX
  have negY := rails_coherent completeY inconsistent
  have same : positivePart x = positivePart y := by
    funext i
    match hx : positivePart x i, hy : positivePart y i with
    | false, false => rfl
    | true, true => rfl
    | false, true =>
      have le : true ≤ false := by
        simpa only [negX, negY, hx, hy, Bool.not_true, Bool.not_false] using orderedNegative i
      exact ((by decide : ¬ true ≤ false) le).elim
    | true, false =>
      have le : true ≤ false := by simpa only [hx, hy] using orderedPositive i
      exact ((by decide : ¬ true ≤ false) le).elim
  have packX : encode (statePart x) (positivePart x) = x := by
    unfold encode
    exact (congrArg (fun z : Word h =>
      (Fin.addCases (Fin.addCases (statePart x) (positivePart x)) z : Word (m + h + h))) negX).symm.trans
      (encode_parts x)
  have packY : encode (statePart y) (positivePart y) = y := by
    unfold encode
    exact (congrArg (fun z : Word h =>
      (Fin.addCases (Fin.addCases (statePart y) (positivePart y)) z : Word (m + h + h))) negY).symm.trans
      (encode_parts y)
  have bx : OnHammingBand q d (statePart x) := by
    rw [← packX] at insideX
    simp only [OnHammingBand, weight_encode] at insideX ⊢
    omega
  have by' : OnHammingBand q d (statePart y) := by
    rw [← packY] at insideY
    simp only [OnHammingBand, weight_encode] at insideY ⊢
    omega
  have target := Bool.le_iff_imp.mp (mono (positivePart x) bx by' orderedState) accepted.2
  rw [same] at target
  simp [extendRails, inconsistent, completeY, target]

/-- Checking the two parameter-rail conditions costs at most four gates per
parameter bit and four additional gates. No negation of a rail is used. -/
theorem cb_extendRails {g : ℕ} {f : Word m → Word h → Bool}
    (source : Cb (Fin (m + h)) g (combined f)) :
    Cb (Fin (m + h + h)) (g + 4 * h + 4) (extendRails f) := by
  have conflictPair (i : Fin h) :
      Cb (Fin (m + h + h)) 1 (fun w : Word (m + h + h) => positivePart w i && negativePart w i) :=
    (Cb.var ((Fin.natAdd m i).castAdd h)).and (Cb.var (Fin.natAdd (m + h) i))
  have completePair (i : Fin h) :
      Cb (Fin (m + h + h)) 1 (fun w : Word (m + h + h) => positivePart w i || negativePart w i) :=
    (Cb.var ((Fin.natAdd m i).castAdd h)).or (Cb.var (Fin.natAdd (m + h) i))
  have conflict :
      Cb (Fin (m + h + h)) (2 * h + 1)
        (fun w : Word (m + h + h) => decide (∃ i, positivePart w i = true ∧ negativePart w i = true)) := by
    simpa [Bool.and_eq_true, Nat.mul_comm h 2] using Cb.bigOr conflictPair
  have complete :
      Cb (Fin (m + h + h)) (2 * h + 1)
        (fun w : Word (m + h + h) => decide (∀ i, positivePart w i = true ∨ negativePart w i = true)) := by
    simpa [Bool.or_eq_true, Nat.mul_comm h 2] using Cb.bigAnd completePair
  have wired :
      Cb (Fin (m + h + h)) g (fun w : Word (m + h + h) => f (statePart w) (positivePart w)) := by
    have enlarged : Cb (Fin (m + h + h)) g
        (fun w => combined f fun i => w (i.castAdd h)) := by
      simpa only [Nat.zero_add] using Cb.comp (Cmp.wire (Fin.castAdd h)) source
    exact enlarged.congr fun _ => rfl
  exact (conflict.or (complete.and wired)).mono (by omega)

theorem bandExtension_encode (q d : ℕ) (f : Word m → Word h → Bool) (x : Word m) (t : Word h) :
    bandExtension (q + h) d (extendRails f) (encode x t) =
      bandExtension q d (fun y => f y t) x := by
  simp only [bandExtension, weight_encode, extendRails_encode]
  have lower : hammingWeight x + h < q + h ↔ hammingWeight x < q := by omega
  have upper : hammingWeight x + h ≤ q + h + d ↔ hammingWeight x ≤ q + d := by omega
  simp only [lower, upper]

/-- All gates of the resulting block circuit are AND/OR gates. Parameter
negations are supplied by independent input ports, to be shared across blocks. -/
theorem monotone_compiles_state_band {q d g : ℕ} {f : Word m → Word h → Bool}
    (room : q + d ≤ m) (source : Cb (Fin (m + h)) g (combined f))
    (mono : StateBandMonotone q d f) :
    ∃ sim : Word (m + h + h) → Bool,
      MonotoneComputes (bandGateBudget (m + h + h) d (g + 4 * h + 4)) sim ∧
        ∀ x t, sim (encode x t) = bandExtension q d (fun y => f y t) x := by
  exact ⟨bandExtension (q + h) d (extendRails f),
    monotone_compiles_hamming_band (by omega) (cb_extendRails source) (extendRails_bandMonotone mono),
    bandExtension_encode q d f⟩

end PEqualNP.ResolutionCover.SliceComparator.StateBandParameters
