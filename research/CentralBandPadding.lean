import HammingBandMonotoneCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open MinPlus (monotone_decides_substitute)
open scoped BigOperators

variable {m a g : ℕ}

private def padBits (r : ℕ) (i : Fin (2*r)) : Bool :=
  Fin.addCases (fun _ : Fin r => true) (fun _ : Fin r => false) (finCongr (Nat.two_mul r) i)

/-- Append r ones and r zeros to the freely varying input. -/
def centralBandInput (r : ℕ) (X : Fin m → Bool) : Fin (m+2*r) → Bool :=
  Fin.addCases X (padBits r)

/-- Ignore the last 2r coordinates. -/
def centralBandLift (r : ℕ) (f : (Fin m → Bool) → Bool) (Y : Fin (m+2*r) → Bool) : Bool :=
  f (fun i => Y (i.castAdd (2*r)))

@[simp] theorem centralBandLift_input (r : ℕ) (f : (Fin m → Bool) → Bool) (X : Fin m → Bool) :
    centralBandLift r f (centralBandInput r X) = f X := by
  simp [centralBandLift, centralBandInput]

theorem centralBandLift_monotone (r : ℕ) {f : (Fin m → Bool) → Bool} (mono : Monotone f) :
    Monotone (centralBandLift r f) := by
  intro Y Z ordered
  apply mono
  intro i
  exact ordered (i.castAdd (2*r))

theorem centralBandLift_cb (r : ℕ) {f : (Fin m → Bool) → Bool} (compiled : Cb (Fin m) g f) :
    Cb (Fin (m+2*r)) g (centralBandLift r f) := by
  change Cb (Fin (m+2*r)) g (fun Y => f (fun i => Y (i.castAdd (2*r))))
  exact Cmp.sel (fun i : Fin m => i.castAdd (2*r)) compiled

private theorem weight_eq_sum {n : ℕ} (X : Fin n → Bool) :
    hammingWeight X = ∑ i, (X i).toNat := by
  have bits (i : Fin n) : (X i).toNat = if X i = true then 1 else 0 := by
    cases X i <;> rfl
  simp_rw [bits]
  rw [← Finset.sum_filter]
  simp [hammingWeight]

private theorem weight_padBits (r : ℕ) : hammingWeight (padBits r) = r := by
  let word : Fin (r+r) → Bool := Fin.addCases (fun _ : Fin r => true) (fun _ : Fin r => false)
  rw [weight_eq_sum]
  calc
    _ = ∑ i : Fin (r+r), (word i).toNat :=
      Equiv.sum_comp (finCongr (Nat.two_mul r)) (fun i => (word i).toNat)
    _ = r := by
      rw [Fin.sum_univ_add]
      simp only [word, Fin.addCases_left, Fin.addCases_right]
      simp

theorem centralBandInput_weight (r : ℕ) (X : Fin m → Bool) :
    hammingWeight (centralBandInput r X) = r+hammingWeight X := by
  rw [weight_eq_sum (centralBandInput r X), Fin.sum_univ_add]
  simp only [centralBandInput, Fin.addCases_left, Fin.addCases_right]
  rw [← weight_eq_sum X, ← weight_eq_sum (padBits r), weight_padBits, Nat.add_comm]

theorem centralBandInput_inside (r : ℕ) (X : Fin m → Bool) :
    OnHammingBand r m (centralBandInput r X) := by
  have cap : hammingWeight X ≤ m :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  unfold OnHammingBand
  rw [centralBandInput_weight]
  omega

/-- Agreement on the central band already suffices to recover the original
function at the same monotone gate budget by a constant substitution. -/
theorem monotone_central_band_restrict (r : ℕ) {f : (Fin m → Bool) → Bool}
    {F : (Fin (m+2*r) → Bool) → Bool} (compiled : MonotoneComputes a F)
    (agrees : ∀ Y, OnHammingBand r m Y → F Y = centralBandLift r f Y) :
    MonotoneComputes a f := by
  obtain ⟨C, fit, mono, correct⟩ := compiled
  let smallSource : Fin (m+2*r) → Bool ⊕ (Fin m ⊕ Fin 0) :=
    Fin.addCases (fun i => .inr (.inl i)) (fun j => .inl (padBits r j))
  let constants (i : Fin 2) : Bool := decide (i.val=1)
  let source : Fin (m+2*r+2) → Bool ⊕ (Fin m ⊕ Fin 0) :=
    Fin.addCases smallSource (fun j => .inl (constants j))
  let empty (i : Fin 0) : (Fin m → Bool) → Bool := Fin.elim0 i
  obtain ⟨D, fits, monotone, meaning⟩ :=
    monotone_decides_substitute (a:=0) empty (fun j => Fin.elim0 j) source C mono
  have size : D.size ≤ a := fits.2.2.2.trans (by simpa only [Nat.mul_zero, Nat.zero_add] using fit.2.2.2)
  refine ⟨D, ⟨fits.1, fits.2.1, fits.2.2.1, size⟩, monotone, fun X => (meaning X).trans ?_⟩
  have inner (j : Fin (m+2*r)) :
      (smallSource j).elim id (Sum.elim X (fun i => empty i X)) = centralBandInput r X j := by
    refine Fin.addCases (motive := fun i =>
      (smallSource i).elim id (Sum.elim X (fun k => empty k X)) = centralBandInput r X i) ?_ ?_ j
    · intro i
      simp only [smallSource, centralBandInput, Fin.addCases_left, Sum.elim_inr, Sum.elim_inl]
    · intro i
      simp only [smallSource, centralBandInput, Fin.addCases_right, Sum.elim_inl, id_eq]
  have full : (fun j => (source j).elim id (Sum.elim X (fun i => empty i X))) =
      Fin.addCases (centralBandInput r X) constants := by
    funext j
    refine Fin.addCases (motive := fun i => (source i).elim id (Sum.elim X (fun k => empty k X)) =
      Fin.addCases (centralBandInput r X) constants i) ?_ ?_ j
    · intro i
      simpa only [source, Fin.addCases_left] using inner i
    · intro i
      simp only [source, Fin.addCases_right, Sum.elim_inl, id_eq]
  have inputs :
      (List.ofFn fun j => (source j).elim id (Sum.elim X (fun i => empty i X))) =
        input (centralBandInput r X) := by
    rw [full, ofFn_addCases, input]
    rfl
  change C.eval (List.ofFn fun j => (source j).elim id (Sum.elim X (fun i => empty i X))) = true ↔ f X = true
  rw [inputs, correct]
  change F (centralBandInput r X) = true ↔ f X = true
  rw [agrees _ (centralBandInput_inside r X), centralBandLift_input]

theorem monotone_central_band_extension_restrict (r : ℕ) {f : (Fin m → Bool) → Bool}
    (compiled : MonotoneComputes a (bandExtension r m (centralBandLift r f))) :
    MonotoneComputes a f :=
  monotone_central_band_restrict r compiled (fun _ legal => bandExtension_eq_of_inside legal)

end PEqualNP.ResolutionCover.SliceComparator
