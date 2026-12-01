import StateBandParameters

namespace PEqualNP.ResolutionCover.SliceComparator.StateBandParameters

open PEqualNP.Outside.L_lib_1196.DervishBuild1196 (Build)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196.Build (Read Ext)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb)
open MinPlus (attach_monotone shared_read_constant)
open scoped BigOperators

variable {n p k : ℕ}

private theorem input_length (X : Word n) : (input X).length = n + 2 := by
  simp [input]

/-- Supply a monotone block with already-computed state and parameter
rails, keeping the two constants and all preceding gates shared. -/
theorem append_projected_monotone (s : Build (n + 2)) (ports : Fin p → ℕ) (signals : Word n → Word p)
    (reads : ∀ j, Read input s (ports j) (fun X => signals X j)) {cost : ℕ} {f : Word p → Bool}
    (compiled : MonotoneComputes cost f) :
    ∃ (t : Build (n + 2)) (out : ℕ), Ext s t ∧ t.cost ≤ s.cost + cost ∧ t.nots = s.nots ∧
      Read input t out (fun X => f (signals X)) := by
  obtain ⟨C, fit, mono, sound⟩ := compiled
  let allPorts : Fin (p + 2) → ℕ := Fin.addCases ports (fun j => n + j.val)
  have live : ∀ j, allPorts j < s.size := by
    intro j
    refine Fin.addCases (motive := fun j => allPorts j < s.size) ?_ ?_ j
    · intro i
      simpa [allPorts] using (reads i).1
    · intro i
      have bound : n + i.val < n + 2 := by have := i.isLt; omega
      simpa [allPorts] using (Build.read_input input_length s (n+i.val) bound).1
  obtain ⟨t, out, extended, small, noNot, readOut⟩ := attach_monotone s allPorts live C mono
  refine ⟨t, out, extended, small.trans (Nat.add_le_add_left fit.2.2.2 _), noNot, readOut.1, ?_⟩
  intro X
  rw [readOut.2 X]
  have wireValues :
      List.ofFn (fun j => (s.circ.wires (input X)).getD (allPorts j) false) = input (signals X) := by
    let literal (j : Fin 2) : Bool := decide (j.val = 1)
    have both :
        (fun j => (s.circ.wires (input X)).getD (allPorts j) false) =
          Fin.addCases (signals X) literal := by
      funext j
      refine Fin.addCases (motive := fun j =>
        (s.circ.wires (input X)).getD (allPorts j) false = Fin.addCases (signals X) literal j) ?_ ?_ j
      · intro i
        simpa [allPorts] using (reads i).2 X
      · intro i
        simp only [allPorts, Fin.addCases_right]
        fin_cases i
        · simpa [literal] using (shared_read_constant s false).2 X
        · simpa [literal] using (shared_read_constant s true).2 X
    rw [both, ofFn_addCases, input]
    rfl
  change C.eval (List.ofFn (fun j => (s.circ.wires (input X)).getD (allPorts j) false)) = f (signals X)
  rw [wireValues]
  apply Bool.eq_iff_iff.mpr
  exact sound (signals X)

private theorem append_enabled_list (s : Build (n + 2)) (ports : Fin p → ℕ) (signals : Word n → Word p)
    (reads : ∀ j, Read input s (ports j) (fun X => signals X j))
    (enable : Fin k → ℕ) (enabled : Fin k → Word n → Bool)
    (enableReads : ∀ i, Read input s (enable i) (enabled i))
    (guards : Fin k → Word p → Bool) (cost : Fin k → ℕ)
    (compiled : ∀ i, MonotoneComputes (cost i) (guards i)) (indices : List (Fin k)) :
    ∃ (t : Build (n + 2)) (out : ℕ), Ext s t ∧
      t.cost ≤ s.cost + (indices.map (fun i => cost i + 2)).sum ∧ t.nots = s.nots ∧
      Read input t out (fun X => indices.any (fun i => guards i (signals X) && enabled i X)) := by
  induction indices with
  | nil =>
    exact ⟨s, n, List.prefix_rfl, by simp, rfl, shared_read_constant s false⟩
  | cons i remaining ih =>
    obtain ⟨t, prev, initial, bound, noNot, old⟩ := ih
    obtain ⟨u, guard, growGuard, guardCost, guardNots, readGuard⟩ :=
      append_projected_monotone t ports signals (fun j => Build.read_persist input_length initial (reads j))
        (compiled i)
    obtain ⟨v, enabledGuard, growAnd, readEnabledGuard, andCost, andNots⟩ :=
      Build.emitAnd input_length readGuard
        (Build.read_persist input_length (initial.trans growGuard) (enableReads i))
    obtain ⟨r, result, growOr, readResult, orCost, orNots⟩ :=
      Build.emitOr input_length readEnabledGuard
        (Build.read_persist input_length (growGuard.trans growAnd) old)
    refine ⟨r, result, ((initial.trans growGuard).trans growAnd).trans growOr, ?_,
      orNots.trans (andNots.trans (guardNots.trans noNot)), ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      omega
    · simpa only [List.any_cons] using readResult

/-- AND each block with its supplied selector, then OR the outputs.
The added gate count beyond the block circuits is at most two per block. -/
theorem append_enabled_blocks (s : Build (n + 2)) (ports : Fin p → ℕ) (signals : Word n → Word p)
    (reads : ∀ j, Read input s (ports j) (fun X => signals X j))
    (enable : Fin k → ℕ) (enabled : Fin k → Word n → Bool)
    (enableReads : ∀ i, Read input s (enable i) (enabled i))
    (guards : Fin k → Word p → Bool) (cost : Fin k → ℕ)
    (compiled : ∀ i, MonotoneComputes (cost i) (guards i)) :
    ∃ (t : Build (n + 2)) (out : ℕ), Ext s t ∧
      t.cost ≤ s.cost + (∑ i, cost i) + 2 * k ∧ t.nots = s.nots ∧
      Read input t out (fun X => (List.finRange k).any (fun i => guards i (signals X) && enabled i X)) := by
  obtain ⟨t, out, ext, bound, noNot, read⟩ :=
    append_enabled_list s ports signals reads enable enabled enableReads guards cost compiled (List.finRange k)
  refine ⟨t, out, ext, ?_, noNot, read⟩
  have twos : (∑ _ : Fin k, (2 : ℕ)) = 2*k := by simp [Nat.mul_comm]
  simpa only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    Finset.sum_add_distrib, twos, Nat.add_assoc] using bound

theorem select_state_bands {m h : ℕ} (base width : Fin k → ℕ) (f : Word m → Word h → Bool)
    (x : Word m) (t : Word h)
    (cover : ∃ i, OnHammingBand (base i) (width i) x) :
    (List.finRange k).any (fun i =>
      bandExtension (base i) (width i) (fun y => f y t) x &&
        !(decide (base i + width i < hammingWeight x))) = f x t := by
  have term (i : Fin k) : (bandExtension (base i) (width i) (fun y => f y t) x &&
        !(decide (base i + width i < hammingWeight x))) = true ↔
      OnHammingBand (base i) (width i) x ∧ f x t = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    by_cases lower : hammingWeight x < base i
    · simp [bandExtension, OnHammingBand, lower, not_le_of_gt lower]
    · by_cases upper : hammingWeight x ≤ base i + width i
      · simp [bandExtension, OnHammingBand, lower, Nat.le_of_not_gt lower, upper]
      · simp [bandExtension, OnHammingBand, lower, upper]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, yes⟩
    exact ((term i).mp yes).2
  · intro yes
    obtain ⟨i, inside⟩ := cover
    exact ⟨i, by simp, (term i).mpr ⟨inside, yes⟩⟩

/-- Once the parameter polarities and the negative block thresholds are
available, all state-band computation and selection uses only AND/OR. -/
theorem append_state_band_cut_of_rails {m h g : ℕ} (s : Build (n + 2))
    (f : Word m → Word h → Bool) (source : Cb (Fin (m + h)) g (combined f))
    (base width : Fin k → ℕ) (room : ∀ i, base i + width i ≤ m)
    (mono : ∀ i, StateBandMonotone (base i) (width i) f)
    (cover : ∀ x : Word m, ∃ i, OnHammingBand (base i) (width i) x)
    (state : Word n → Word m) (parameters : Word n → Word h)
    (ports : Fin (m + h + h) → ℕ)
    (reads : ∀ j, Read input s (ports j) (fun X => encode (state X) (parameters X) j))
    (upper : Fin k → ℕ)
    (upperReads : ∀ i, Read input s (upper i)
      (fun X => !(decide (base i + width i < hammingWeight (state X))))) :
    ∃ (t : Build (n + 2)) (out : ℕ), Ext s t ∧
      t.cost ≤ s.cost + (∑ i, bandGateBudget (m + h + h) (width i) (g + 4 * h + 4)) + 2*k ∧
      t.nots = s.nots ∧ Read input t out (fun X => f (state X) (parameters X)) := by
  have block (i : Fin k) := monotone_compiles_state_band (room i) source (mono i)
  choose guard fit exactOnRails using block
  obtain ⟨t, out, extended, small, noNot, readOut⟩ :=
    append_enabled_blocks s ports (fun X => encode (state X) (parameters X)) reads upper _ upperReads
      guard _ fit
  refine ⟨t, out, extended, small, noNot, readOut.1, fun X => (readOut.2 X).trans ?_⟩
  simp_rw [exactOnRails]
  exact select_state_bands base width f (state X) (parameters X) (cover (state X))

end PEqualNP.ResolutionCover.SliceComparator.StateBandParameters
