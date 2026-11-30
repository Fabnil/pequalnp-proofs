import DropRankSemantics
import NearFischerCanonicalBarrier

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n t : ℕ}

private theorem weight_support_subset {X Y : Fin n → Bool} (order : X ≤ Y) :
    (Finset.univ.filter fun i => X i = true) ⊆ (Finset.univ.filter fun i => Y i = true) := by
  intro i present
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (Bool.le_iff_imp.mp (order i)) (Finset.mem_filter.mp present).2⟩

private theorem weight_monotone : Monotone (hammingWeight (n := n)) :=
  fun _ _ order => Finset.card_le_card (weight_support_subset order)

private theorem weight_strict {X Y : Fin n → Bool} (order : X ≤ Y) (different : X ≠ Y) :
    hammingWeight X < hammingWeight Y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨weight_support_subset order, ?_⟩
  intro same
  apply different
  funext i
  have mem : i ∈ (Finset.univ.filter fun j => X j = true) ↔
      i ∈ (Finset.univ.filter fun j => Y j = true) := by rw [same]
  exact Bool.eq_iff_iff.mpr (by simpa using mem)

private theorem certificate_label_at {f : (Fin n → Bool) → Bool} {X : Fin n → Bool}
    {W : Fin (2*t) → Fin n → Bool} (valid : DropCertificate f X W) (j : Fin (2*t)) :
    f (W j) = decide (j.val % 2 = 0) := by
  let i : Fin t := ⟨j.val/2, by have bound := j.isLt; omega⟩
  by_cases even : j.val % 2 = 0
  · have place : j = dropBefore i := by
      apply Fin.ext
      simp only [dropBefore_val, i]
      omega
    rw [show decide (j.val % 2 = 0) = true by simp [even], place]
    exact (valid.2.2 i).1
  · have place : j = dropAfter i := by
      apply Fin.ext
      simp only [dropAfter_val, i]
      omega
    rw [show decide (j.val % 2 = 0) = false by simp [even], place]
    exact (valid.2.2 i).2

private theorem parity_succ_ne (k : ℕ) :
    decide (k % 2 = 0) ≠ decide ((k+1) % 2 = 0) := by
  by_cases even : k % 2 = 0
  · have oddNext : ¬ (k+1) % 2 = 0 := by omega
    simp [even, oddNext]
  · have evenNext : (k+1) % 2 = 0 := by omega
    simp [even, evenNext]

/-- A witness that uses the entire weight budget expands to one word
per weight, with the prescribed alternating values. -/
theorem exists_dropCertificate_iff_fullParityChain (f : (Fin n → Bool) → Bool)
    (X : Fin n → Bool) (weight : hammingWeight X = 2*t) (one : f X = true) :
    (∃ W : Fin (2*t) → Fin n → Bool, DropCertificate f X W) ↔ HasFullParityChain f X := by
  constructor
  · rintro ⟨W, valid⟩
    let C (k : ℕ) : Fin n → Bool := if before : k < 2*t then W ⟨k,before⟩ else X
    have chain : Monotone C := by
      intro i j order
      by_cases before : j < 2*t
      · have early : i < 2*t := order.trans_lt before
        simpa only [C, dite_eq_left early, dite_eq_left before] using
          valid.1 (show (⟨i,early⟩ : Fin (2*t)) ≤ ⟨j,before⟩ from order)
      · by_cases early : i < 2*t
        · simpa only [C, dite_eq_left early, dite_eq_right before] using valid.2.1 ⟨i,early⟩
        · simp only [C, dite_eq_right early, dite_eq_right before, le_refl]
    have finish : C (2*t) = X := by simp [C]
    have parity (k : ℕ) (within : k ≤ 2*t) : f (C k) = decide (k % 2 = 0) := by
      by_cases before : k < 2*t
      · simpa only [C, dite_eq_left before] using certificate_label_at valid ⟨k,before⟩
      · have eq : k = 2*t := by omega
        rw [eq, finish, one]
        have even : (2*t) % 2 = 0 := by omega
        simp [even]
    let rank (j : Fin (2*t+1)) : Fin (2*t+1) :=
      ⟨hammingWeight (C j.val), by
        have upper := weight_monotone (chain (show j.val ≤ 2*t by have := j.isLt; omega))
        rw [finish, weight] at upper
        omega⟩
    have strict : StrictMono rank := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      have within := j.isLt
      change hammingWeight (C j.val) < hammingWeight (C (j.val+1))
      apply weight_strict (chain (Nat.le_succ _))
      intro same
      have equal : decide (j.val % 2 = 0) = decide ((j.val+1) % 2 = 0) := by
        rw [← parity j.val (by omega), ← parity (j.val+1) (by omega), same]
      exact parity_succ_ne _ equal
    refine ⟨C, ⟨chain, weight ▸ finish, ?_⟩, ?_⟩
    · intro k within
      let j : Fin (2*t+1) := ⟨k, by omega⟩
      exact congrArg Fin.val (strict.apply_eq (x := j))
    · intro k within
      exact parity k (by omega)
  · rintro ⟨C, ⟨mono, finish, _⟩, parity⟩
    refine ⟨fun j => C j.val, ⟨fun _ _ order => mono order, ?_, ?_⟩⟩
    · intro j
      rw [← finish]
      exact mono (by have := j.isLt; omega)
    · intro i
      simp only [dropBefore_val, dropAfter_val]
      have before := parity (2*i.val) (by have := i.isLt; omega)
      have after := parity (2*i.val+1) (by have := i.isLt; omega)
      have even : (2*i.val) % 2 = 0 := by omega
      have odd : ¬ (2*i.val+1) % 2 = 0 := by omega
      exact ⟨by simpa [even] using before, by simpa [odd] using after⟩

theorem dropCount_ge_iff_fullParityChain (f : (Fin n → Bool) → Bool) (X : Fin n → Bool)
    (weight : hammingWeight X = 2*t) (one : f X = true) :
    t ≤ dropCount f X ↔ HasFullParityChain f X :=
  (exists_dropCertificate_iff_le_dropCount f X t).symm.trans
    (exists_dropCertificate_iff_fullParityChain f X weight one)

theorem dropCount_middleParity_iff {middle high : ℕ}
    (accept : (Fin n → Bool) → Bool) (X : Fin n → Bool)
    (even : middle % 2 = 0) (reachable : middle ≤ hammingWeight X) (below : hammingWeight X < high)
    (weight : hammingWeight X = 2*t) (one : middleParity middle high accept X = true) :
    t ≤ dropCount (middleParity middle high accept) X ↔
      ∃ Y, Y ≤ X ∧ hammingWeight Y = middle ∧ accept Y = true :=
  (dropCount_ge_iff_fullParityChain _ X weight one).trans
    (fullParityChain_middleParity_iff accept X even reachable below)

theorem saturatedThreshold_middleParity_iff {middle high : ℕ}
    (accept : (Fin n → Bool) → Bool) (X : Fin n → Bool) (positive : 0 < t)
    (even : middle % 2 = 0) (reachable : middle ≤ hammingWeight X) (below : hammingWeight X < high)
    (weight : hammingWeight X = 2*t) (one : middleParity middle high accept X = true) :
    nearFischerSaturatedThreshold (middleParity middle high accept)
      (dropCount (middleParity middle high accept)) t X = true ↔
      ∃ Y, Y ≤ X ∧ hammingWeight Y = middle ∧ accept Y = true := by
  let f := middleParity middle high accept
  have fit : nearFischerRank f X ≤ t := by
    have offset := nearFischerOffset_le f
    have value : (f X).toNat = 1 := congrArg Bool.toNat one
    rw [nearFischerRank, weight, value]
    omega
  have noOvershoot : ¬ t+1 ≤ nearFischerRank f X := by omega
  rw [nearFischerSaturatedThreshold_true_iff f (dropCount f) t positive X, or_iff_right noOvershoot]
  exact dropCount_middleParity_iff accept X even reachable below weight one

section Verifier

open scoped BigOperators

variable {m extra : ℕ}

private abbrev VerifierPorts (m extra : ℕ) :=
  (Fin m × Fin 2) ⊕ ((Fin m × Fin 2) ⊕ (Fin m ⊕ Fin extra))

private def verifierIndex (m extra : ℕ) : VerifierPorts m extra ≃ Fin (5*m+extra) :=
  let tail : Fin m ⊕ Fin extra ≃ Fin (m+extra) := finSumFinEquiv
  let rest : (Fin m × Fin 2) ⊕ (Fin m ⊕ Fin extra) ≃ Fin (m*2+(m+extra)) :=
    (Equiv.sumCongr finProdFinEquiv tail).trans finSumFinEquiv
  ((Equiv.sumCongr finProdFinEquiv rest).trans finSumFinEquiv).trans (finCongr (by omega))

private def packVerifierWord (a b : Fin m × Fin 2 → Bool) (c : Fin m → Bool) :
    Fin (5*m+extra) → Bool :=
  (Sum.elim a (Sum.elim b (Sum.elim c (fun _ => false)))) ∘ (verifierIndex m extra).symm

private def pairWord (x : Fin m → Bool) (p : Fin m × Fin 2) : Bool :=
  if p.2 = 1 then x p.1 else !x p.1

private theorem pack_weight (a b : Fin m × Fin 2 → Bool) (c : Fin m → Bool) :
    hammingWeight (packVerifierWord (extra := extra) a b c) =
      (∑ p, (a p).toNat) + (∑ p, (b p).toNat) + ∑ i, (c i).toNat := by
  have weight_eq_sum (w : Fin (5*m+extra) → Bool) : hammingWeight w = ∑ i, (w i).toNat := by
    have bit (i) : (w i).toNat = if w i = true then 1 else 0 := by cases w i <;> rfl
    simp_rw [bit]
    rw [← Finset.sum_filter]
    simp [hammingWeight]
  rw [weight_eq_sum]
  let packed : VerifierPorts m extra → Bool := Sum.elim a (Sum.elim b (Sum.elim c (fun _ => false)))
  have same := Equiv.sum_comp (verifierIndex m extra).symm (fun p => (packed p).toNat)
  change (∑ i, (packed ((verifierIndex m extra).symm i)).toNat) = _
  rw [same]
  simp [packed, Fintype.sum_sum_type, Nat.add_assoc]

private theorem pairWord_sum (x : Fin m → Bool) : (∑ p, (pairWord x p).toNat) = m := by
  rw [Fintype.sum_prod_type]
  have count (i : Fin m) : (∑ j : Fin 2, (pairWord x (i,j)).toNat) = 1 := by
    rw [Fin.sum_univ_two]
    cases hx : x i <;> simp [pairWord, Bool.toNat, hx]
  simp [count]

/-- Fix all formula bits, permit both choices of each witness bit, and fill
the remaining designated positions to obtain weight 4*m. -/
def verifierTarget (extra : ℕ) (z : Fin m → Bool) : Fin (5*m+extra) → Bool :=
  packVerifierWord (pairWord z) (fun _ => true) (fun _ => true)

theorem verifierTarget_weight (extra : ℕ) (z : Fin m → Bool) :
    hammingWeight (verifierTarget extra z) = 4*m := by
  rw [verifierTarget, pack_weight, pairWord_sum]
  simp [Fintype.card_prod, Bool.toNat]
  omega

private def formulaPort (i : Fin m) (b : Fin 2) : Fin (5*m+extra) :=
  verifierIndex m extra (.inl (i,b))

private def witnessPort (i : Fin m) (b : Fin 2) : Fin (5*m+extra) :=
  verifierIndex m extra (.inr (.inl (i,b)))

private def decodeFormula (Y : Fin (5*m+extra) → Bool) : Fin m → Bool :=
  fun i => Y (formulaPort i 1)

private def decodeWitness (Y : Fin (5*m+extra) → Bool) : Fin m → Bool :=
  fun i => Y (witnessPort i 1)

private def verifierPairs (Y : Fin (5*m+extra) → Bool) : Prop :=
  (∀ i : Fin m, Y (formulaPort i 0) = !decodeFormula Y i) ∧
    ∀ i : Fin m, Y (witnessPort i 0) = !decodeWitness Y i

private instance (Y : Fin (5*m+extra) → Bool) : Decidable (verifierPairs Y) := by
  unfold verifierPairs
  infer_instance

/-- Decode a formula and witness from one-hot pairs before applying the verifier. -/
def verifierMiddle (V : (Fin m → Bool) → (Fin m → Bool) → Bool) (Y : Fin (5*m+extra) → Bool) : Bool :=
  if verifierPairs Y then V (decodeFormula Y) (decodeWitness Y) else false

private theorem pack_formulaPort (a b : Fin m × Fin 2 → Bool) (c : Fin m → Bool)
    (i : Fin m) (s : Fin 2) : packVerifierWord (extra := extra) a b c (formulaPort i s) = a (i,s) := by
  simp [packVerifierWord, formulaPort]

private theorem pack_witnessPort (a b : Fin m × Fin 2 → Bool) (c : Fin m → Bool)
    (i : Fin m) (s : Fin 2) : packVerifierWord (extra := extra) a b c (witnessPort i s) = b (i,s) := by
  simp [packVerifierWord, witnessPort]

private theorem force_bool_eq {a b : Bool} (pos : a ≤ b) (neg : (!a) ≤ (!b)) : a = b := by
  cases a <;> cases b <;> simp_all [Bool.le_iff_imp]

theorem verifier_middle_subordinate_iff (V : (Fin m → Bool) → (Fin m → Bool) → Bool)
    (z : Fin m → Bool) (extra : ℕ) :
    (∃ Y, Y ≤ verifierTarget extra z ∧ hammingWeight Y = 2*m ∧ verifierMiddle V Y = true) ↔
      ∃ u, V z u = true := by
  constructor
  · rintro ⟨Y, within, _, legal⟩
    have pairs : verifierPairs Y := by
      by_contra absent
      simp [verifierMiddle, absent] at legal
    have source : decodeFormula Y = z := by
      funext i
      apply force_bool_eq
      · simpa [decodeFormula, verifierTarget, pack_formulaPort, pairWord] using within (formulaPort i (1 : Fin 2))
      · have low := within (formulaPort i (0 : Fin 2))
        rw [pairs.1 i] at low
        simpa [verifierTarget, pack_formulaPort, pairWord] using low
    exact ⟨decodeWitness Y, by simpa [verifierMiddle, pairs, source] using legal⟩
  · rintro ⟨u, accepted⟩
    let Y := packVerifierWord (extra := extra) (pairWord z) (pairWord u) (fun _ => false)
    have source : decodeFormula Y = z := by
      funext i
      simp [Y, decodeFormula, pack_formulaPort, pairWord]
    have witness : decodeWitness Y = u := by
      funext i
      simp [Y, decodeWitness, pack_witnessPort, pairWord]
    have pairs : verifierPairs Y := by
      constructor <;> intro i
      · simp [Y, pack_formulaPort, pairWord, source]
      · simp [Y, pack_witnessPort, pairWord, witness]
    refine ⟨Y, ?_, ?_, by simp [verifierMiddle, pairs, source, witness, accepted]⟩
    · intro i
      cases port : (verifierIndex m extra).symm i with
      | inl p => simp [Y, verifierTarget, packVerifierWord, port]
      | inr p =>
        cases p with
        | inl q => simp [Y, verifierTarget, packVerifierWord, port]
        | inr q => cases q <;> simp [Y, verifierTarget, packVerifierWord, port]
    · change hammingWeight (packVerifierWord (extra := extra) (pairWord z) (pairWord u) (fun _ => false)) = 2*m
      simp only [pack_weight, pairWord_sum]
      simp [Bool.toNat]
      omega

/-- The canonical rank predicate on this literal projection is exactly the
existential language of the supplied verifier. -/
theorem canonical_dropSAT_threshold_iff (V : (Fin m → Bool) → (Fin m → Bool) → Bool)
    (z : Fin m → Bool) (padding : ℕ) (positive : 0 < m) :
    let f := middleParity (2*m) (4*m+1) (verifierMiddle (extra := padding) V)
    nearFischerSaturatedThreshold f (dropCount f) (2*m) (verifierTarget padding z) = true ↔
      ∃ u, V z u = true := by
  have weight := verifierTarget_weight padding z
  have atTarget : middleParity (2*m) (4*m+1) (verifierMiddle V) (verifierTarget padding z) = true := by
    have other : 4*m ≠ 2*m := by omega
    have even : (4*m) % 2 = 0 := by omega
    simp [middleParity, weight, other, even]
  have bridge := saturatedThreshold_middleParity_iff (t := 2*m) (middle := 2*m) (high := 4*m+1)
    (verifierMiddle V) (verifierTarget padding z)
    (show 0 < 2*m by omega) (show (2*m)%2=0 by omega) (by omega) (by omega)
    (show hammingWeight (verifierTarget padding z) = 2*(2*m) by omega) atTarget
  exact bridge.trans (verifier_middle_subordinate_iff V z padding)

end Verifier

end PEqualNP.ResolutionCover.SliceComparator
