import LayeredNotMatchingLowerBound

/-!
# Precision bounds for real complements in maximum-weight perfect 3DM

A complement computes 1-z. Let A_g be the finite set of possible
output levels of complement g on the legal binary inputs. Fixing all
shallower complements makes g antitone on a comparable pair, as before.
Its rank within A_g has values from 0 through |A_g|-1. A layer i has
a sum of ranks bounded by p_i = sum_g (|A_g|-1) over that layer.
Equal sums on comparable endpoints fix every rank at that layer
once earlier layers agree. Thus N = product_i (p_i+1) intervals
suffice to pin all complements in one interval. The original Boolean
count uses A_g = {0,1}.

Geometric groups of 2^N-1 copies preserve relative error 1/200.
Single-copy groups use N copies at relative error 1/(100*N).
The counted gate bound remains L ≤ 2*(g+1)*(u+g+1)+1 for u compact
test bits and g binary nondecreasing real gates.

## A sharp universal alphabet

With one real complement every real-valued function on n input bits
can be computed by n+5 nodes, with only one counted gate. The
complement needs no more than n+1 values, all in [0,1]. In the
construction it reads the normalized Hamming count. If the
injective affine code is z = sum a_i*x_i with 0 ≤ a_i ≤ M, compute
1-M*sum x_i once and then add sum (M-a_i)*x_i to recover 1-z.
The two numbers (z,1-z) encode the cube as an antichain. A single
nondecreasing binary gate reads the prescribed function on this
antichain. The binary encoding is related to the unary lookup
construction in Jukna, Proposition 9.23.

The negative Hamming weight proves sharpness for the universal
problem. At two distinct inputs of a maximal increasing chain,
the output strictly drops. If the sole complement agreed, all
other gates would evaluate in the nondecreasing direction.
Consequently its output needs n+1 distinct values. The result
counts each arbitrary monotone real primitive as one gate.

## Application

With the earlier expanding lists of four colors per part,
m = Θ(c log c) and h = floor(log₂(c)/2), a base board has
O(c^(7/2)*(log c)^2) triples. The external list separator bound
L = 2^Ω(c) follows from de Rezende and Vinyals, Theorems 11 and
28 and Lemma 20 (https://doi.org/10.4230/LIPIcs.CCC.2025.36).
For one complement with K = floor(log₂ c) permitted levels, the
geometric family at error 1/200 uses at most c copies.
The resulting degree-three boards of logarithmic incidence girth
require 2^Ω(T^(2/9)/(log T)^(4/9)) counted gates with
K = Θ(log T), where T is the number of triples.

For exact optimization one can take K = 2^floor(c/log₂ c)
single copies. Then log T = Θ(c/log c), so the counted gate
bound is 2^Ω(log T*log log T). The allowed number of levels is
at least a constant times T/((log T)^(7/2)*(log log T)^(11/2)).
Incidence girth is Ω(log log T). Lean verifies the finite
transfers and the sharp universal alphabet. The existence of the
expanding lists and the numerical value of L enter externally.
-/

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

/-- The rank of a value counts the allowed levels strictly below it. -/
noncomputable def levelRank (levels : Finset ℝ) (value : ℝ) : ℕ :=
  (levels.filter fun u => u < value).card

private theorem levels_below_subset (levels : Finset ℝ) {x y : ℝ} (le : x ≤ y) :
    levels.filter (· < x) ⊆ levels.filter (· < y) := by
  intro u hu
  obtain ⟨mem, below⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨mem, below.trans_le le⟩

theorem levelRank_mono (levels : Finset ℝ) : Monotone (levelRank levels) :=
  fun _ _ le => Finset.card_le_card (levels_below_subset levels le)

theorem levelRank_injOn (levels : Finset ℝ) : Set.InjOn (levelRank levels) (levels : Set ℝ) := by
  apply StrictMonoOn.injOn
  intro x hx y _ less
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨levels_below_subset levels less.le, ?_⟩
  intro same
  have belowY : x ∈ levels.filter (· < y) := Finset.mem_filter.mpr ⟨hx, less⟩
  rw [← same] at belowY
  exact (lt_irrefl x) (Finset.mem_filter.mp belowY).2

theorem levelRank_le_width (levels : Finset ℝ) {value : ℝ} (allowed : value ∈ levels) :
    levelRank levels value ≤ levels.card - 1 := by
  have le : levelRank levels value ≤ levels.card := Finset.card_filter_le _ _
  have ne : levelRank levels value ≠ levels.card := fun eq =>
    (lt_irrefl value) ((Finset.card_filter_eq_iff.mp eq) value allowed)
  omega

variable {V : Type} {s d r : ℕ}

/-- A NOT gate contributes the number of possible strict drops to its layer budget. -/
noncomputable def Circuit.respectsLevelBudget (C : Circuit V s)
    (levels : Fin s → Finset ℝ) (cap : Fin d → ℕ) : Prop := by
  classical
  exact (∀ g ∈ C.notGates, wireNotDepth C g ≤ d) ∧
    ∀ i : Fin d, (∑ g ∈ C.notGates.filter (fun g => wireNotDepth C g = i.val + 1),
      ((levels g).card - 1)) ≤ cap i

/-- The layer budgets bound the length of a chain with no adjacent equal NOT values. -/
theorem exists_pinned_quantized_box (C : Circuit V s) (endpoints : Fin (r+1) → V → ℝ)
    (ordered : Monotone endpoints) (levels : Fin s → Finset ℝ) (cap : Fin d → ℕ)
    (budget : C.respectsLevelBudget levels cap)
    (vals : ∀ i g, g ∈ C.notGates → eval C (endpoints i) g ∈ levels g)
    (enough : (∏ i, (cap i+1)) ≤ r) :
    ∃ (i : Fin r) (D : AffineMonotone.Circuit V s),
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w, endpoints i.castSucc ≤ w → w ≤ endpoints i.succ →
        ∀ g, AffineMonotone.eval D w g = eval C w g := by
  classical
  obtain ⟨depth, layerCap⟩ := budget
  let layer := notLayer C depth
  let width (g : ↥C.notGates) := (levels g.val).card - 1
  let states (a : Fin (r+1)) (g : ↥C.notGates) := levelRank (levels g.val) (eval C (endpoints a) g.val)
  have valid (a : Fin (r+1)) (g : ↥C.notGates) : states a g ≤ width g :=
    levelRank_le_width _ (vals a g.val g.property)
  have reads (a b : Fin (r+1)) (g : ↥C.notGates) (same : states a g = states b g) :
      eval C (endpoints a) g.val = eval C (endpoints b) g.val :=
    (levelRank_injOn (levels g.val)) (vals a g.val g.property) (vals b g.val g.property) same
  have bounded (i : Fin d) : (∑ g ∈ Finset.univ.filter (fun g => layer g = i), width g) ≤ cap i := by
    let includeGate : ↥C.notGates ↪ Fin s := ⟨Subtype.val, Subtype.val_injective⟩
    let fiber := Finset.univ.filter (fun g => layer g = i)
    have image : fiber.map includeGate = C.notGates.filter (fun g => wireNotDepth C g = i.val+1) := by
      ext g
      constructor
      · intro inside
        obtain ⟨t, present, rfl⟩ := Finset.mem_map.mp inside
        have inLayer : layer t = i := (Finset.mem_filter.mp present).2
        have atDepth : (layer t).val+1 = wireNotDepth C t.val := notLayer_depth C depth t
        refine Finset.mem_filter.mpr ⟨t.property, ?_⟩
        change wireNotDepth C t.val = i.val+1
        rw [← atDepth, inLayer]
      · intro inside
        obtain ⟨present, atDepth⟩ := Finset.mem_filter.mp inside
        let t : ↥C.notGates := ⟨g, present⟩
        have inLayer : layer t = i := by
          apply Fin.ext
          have exactDepth : (layer t).val+1 = wireNotDepth C g := notLayer_depth C depth t
          omega
        exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inLayer⟩, rfl⟩
    have capAt := layerCap i
    rw [← image, Finset.sum_map] at capAt
    exact capAt
  have descending (a b : Fin (r+1)) (ab : a ≤ b) (i : Fin d)
      (earlier : ∀ g, layer g < i → states a g = states b g)
      (g : ↥C.notGates) (atLayer : layer g = i) : states b g ≤ states a g := by
    apply levelRank_mono (levels g.val)
    apply eval_not_antitone_of_depth_eq C _ _ (ordered ab) g.val g.property
    intro j jNot shallower
    let t : ↥C.notGates := ⟨j,jNot⟩
    have earlierLayer : layer t < i := by
      have tDepth : (layer t).val+1 = wireNotDepth C j := notLayer_depth C depth t
      have gDepth : (layer g).val+1 = wireNotDepth C g.val := notLayer_depth C depth g
      rw [atLayer] at gDepth
      change (layer t).val < i.val
      omega
    exact reads a b t (earlier t earlierLayer)
  obtain ⟨i, same⟩ := exists_equal_adjacent_layer_ranks layer states width cap valid bounded descending enough
  refine ⟨i, pin_box_of_endpoint_agreement C endpoints i ?_⟩
  intro g gNot
  exact reads _ _ ⟨g,gNot⟩ (congrFun same ⟨g,gNot⟩)

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.InternalNot

open MonotoneReal (binary bitValue)
open scoped BigOperators

private def prefixInput {n : ℕ} (j : Fin (n+1)) (i : Fin n) : Bool :=
  decide (i.val < j.val)

private theorem binary_prefix_apply {n : ℕ} (j : Fin (n+1)) (i : Fin n) :
    binary (prefixInput j) i = if i.val < j.val then 1 else 0 := by
  by_cases before : i.val < j.val <;> simp [binary, bitValue, prefixInput, before]

private theorem binary_prefix_mono {n : ℕ} :
    Monotone (fun j : Fin (n+1) => binary (prefixInput j)) := by
  intro a b ab i
  change binary (prefixInput a) i ≤ binary (prefixInput b) i
  rw [binary_prefix_apply, binary_prefix_apply]
  by_cases first : i.val < a.val
  · have second : i.val < b.val := lt_of_lt_of_le first ab
    simp [first, second]
  · simp [first]
    split <;> norm_num

private theorem sum_binary_prefix {n : ℕ} (j : Fin (n+1)) :
    (∑ i : Fin n, binary (prefixInput j) i) = (j.val : ℝ) := by
  let embed : Fin j.val ↪ Fin n := Fin.castLEEmb (Nat.le_of_lt_succ j.isLt)
  have selected : (Finset.univ.filter (fun i : Fin n => i.val < j.val)) = Finset.univ.map embed := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro before
      exact ⟨⟨i.val,before⟩, Fin.ext rfl⟩
    · rintro ⟨i,rfl⟩
      exact i.isLt
  simp_rw [binary_prefix_apply]
  rw [← Finset.sum_filter, selected, Finset.sum_map]
  simp

/-- A single complement needs at least n+1 output levels to realize the
negative Hamming weight, even when the ordinary gates are unbounded. -/
theorem negative_hamming_needs_levels {n s : ℕ} (C : Circuit (Fin n) s)
    (gate : Fin s) (sole : C.notGates = {gate}) (levels : Finset ℝ)
    (allowed : ∀ x : Fin n → Bool, eval C (binary x) gate ∈ levels)
    (exactValue : ∀ x : Fin n → Bool,
      eval C (binary x) C.output = -(∑ i, binary x i)) :
    n+1 ≤ levels.card := by
  let atGate : Fin (n+1) → ↥levels :=
    fun j => ⟨eval C (binary (prefixInput j)) gate, allowed (prefixInput j)⟩
  have cannotRepeat (a b : Fin (n+1)) (strict : a < b) (same : atGate a = atGate b) : False := by
    have compare := eval_le_of_nots_eq C (binary (prefixInput a)) (binary (prefixInput b))
      (binary_prefix_mono strict.le) C.output (fun j _ member => by
        have atUnique : j = gate := by simpa only [sole, Finset.mem_singleton] using member
        subst j
        exact congrArg Subtype.val same)
    rw [exactValue (prefixInput a), exactValue (prefixInput b), sum_binary_prefix a,
      sum_binary_prefix b] at compare
    have formal : a.val < b.val := strict
    have reals : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast formal
    linarith only [compare, reals]
  have injective : Function.Injective atGate := by
    intro a b same
    rcases lt_trichotomy a b with earlier | equal | later
    · exact False.elim (cannotRepeat a b earlier same)
    · exact equal
    · exact False.elim (cannotRepeat b a later same.symm)
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective atGate injective

private def notThrough {V : Type} {s : ℕ} (C : Circuit V s) (g : Fin s) : Finset (Fin s) :=
  C.notGates.filter (fun j => j ≤ g)

private theorem wireNotDepth_le_notThrough {V : Type} {s : ℕ} (C : Circuit V s) (g : Fin s) :
    wireNotDepth C g ≤ (notThrough C g).card := by
  have sub (a : Fin g.val) : notThrough C (child g a) ⊆ notThrough C g := by
    intro j inside
    obtain ⟨neg, before⟩ := Finset.mem_filter.mp inside
    exact Finset.mem_filter.mpr ⟨neg, before.trans (child_lt g a).le⟩
  cases gate : C.gates g with
  | mono op =>
    conv_lhs => rw [wireNotDepth, gate]
    cases op with
    | input i => exact Nat.zero_le _
    | affine bias weight nonneg =>
      apply Finset.sup_le
      intro a _
      exact (wireNotDepth_le_notThrough C (child g a)).trans (Finset.card_le_card (sub a))
    | nonlinear f mono a b =>
      exact max_le
        ((wireNotDepth_le_notThrough C (child g a)).trans (Finset.card_le_card (sub a)))
        ((wireNotDepth_le_notThrough C (child g b)).trans (Finset.card_le_card (sub b)))
  | neg a =>
    rw [wireNotDepth_neg C g a gate]
    have self : g ∈ notThrough C g :=
      Finset.mem_filter.mpr ⟨(C.mem_notGates_iff g).mpr ⟨a,gate⟩,le_rfl⟩
    have outside : g ∉ notThrough C (child g a) := by
      intro inside
      exact (not_le_of_gt (child_lt g a)) (Finset.mem_filter.mp inside).2
    have less := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub a, fun eq => outside (eq.symm ▸ self)⟩)
    exact (Nat.add_le_add_right (wireNotDepth_le_notThrough C (child g a)) 1).trans less
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

theorem wireNotDepth_le_notCount {V : Type} {s : ℕ} (C : Circuit V s) (g : Fin s) :
    wireNotDepth C g ≤ C.notGates.card :=
  (wireNotDepth_le_notThrough C g).trans (Finset.card_filter_le _ _)

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators
open MonotoneReal (binary bitValue)

variable {n : ℕ}

private def naturalCode (x : Fin n → Bool) : ℕ := ∑ i, 2^i.val * (x i).toNat

private theorem naturalCode_succ (x : Fin (n+1) → Bool) :
    naturalCode x = (x 0).toNat + 2 * naturalCode (fun i : Fin n => x i.succ) := by
  simp only [naturalCode, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  apply congrArg (fun z : ℕ => (x 0).toNat + z)
  exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)

private theorem naturalCode_injective (n : ℕ) : Function.Injective (@naturalCode n) := by
  induction n with
  | zero =>
    intro x y _
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    intro x y same
    rw [naturalCode_succ x, naturalCode_succ y] at same
    have xBit := Bool.toNat_le (x 0)
    have yBit := Bool.toNat_le (y 0)
    have firstNat : (x 0).toNat = (y 0).toNat := by omega
    have bit_injective : Function.Injective Bool.toNat := by
      intro a b sameBit
      cases a <;> cases b <;> simp_all
    have first := bit_injective firstNat
    have restNat : naturalCode (fun i : Fin n => x i.succ) = naturalCode (fun i : Fin n => y i.succ) := by
      omega
    have rest := ih restNat
    exact funext (Fin.cases first (fun i => congrFun rest i))

private noncomputable def bitScale (n : ℕ) : ℝ := 1/((n : ℝ)+1)

private theorem bitScale_pos (n : ℕ) : 0 < bitScale n := by
  unfold bitScale
  positivity

private noncomputable def codeWeight (n : ℕ) (i : Fin n) : ℝ :=
  bitScale n * ((2:ℝ)^i.val / (2:ℝ)^n)

private theorem codeWeight_nonneg (n : ℕ) (i : Fin n) : 0 ≤ codeWeight n i := by
  unfold codeWeight bitScale
  positivity

private theorem codeWeight_le_scale (n : ℕ) (i : Fin n) : codeWeight n i ≤ bitScale n := by
  have ratio : (2:ℝ)^i.val / (2:ℝ)^n ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr
    simpa only [one_mul] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) i.isLt.le
  simpa only [codeWeight, mul_one] using mul_le_mul_of_nonneg_left ratio (bitScale_pos n).le

private noncomputable def realCode (x : Fin n → Bool) : ℝ :=
  bitScale n * ((naturalCode x:ℝ) / (2:ℝ)^n)

private theorem bitValue_cast_toNat (b : Bool) : bitValue b = (b.toNat:ℝ) := by
  cases b <;> norm_num [bitValue]

private theorem weightedCode (x : Fin n → Bool) : (∑ i, codeWeight n i * binary x i) = realCode x := by
  simp only [realCode, naturalCode, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    codeWeight, binary, bitValue_cast_toNat, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem realCode_injective (n : ℕ) : Function.Injective (@realCode n) := by
  intro x y same
  unfold realCode at same
  have divEq := mul_left_cancel₀ (ne_of_gt (bitScale_pos n)) same
  have cross := congrArg (fun z : ℝ => z * (2:ℝ)^n) divEq
  have positive : (2:ℝ)^n ≠ 0 := by positivity
  simp only [div_mul_cancel₀ _ positive] at cross
  have natEq : naturalCode x = naturalCode y := by exact_mod_cast cross
  exact naturalCode_injective n natEq

private noncomputable def codePoint (x : Fin n → Bool) : ℝ × ℝ := (realCode x, 1-realCode x)

private theorem codePoint_le_eq {x y : Fin n → Bool} (le : codePoint x ≤ codePoint y) : x = y := by
  have forward : realCode x ≤ realCode y := le.1
  have backward : 1-realCode x ≤ 1-realCode y := le.2
  exact realCode_injective n (le_antisymm forward (by linarith only [backward]))

private noncomputable def decoderFloor (F : (Fin n → Bool) → ℝ) : ℝ := by
  classical
  exact (Finset.univ.image F).min' ⟨F (fun _ => false), Finset.mem_image_of_mem F (Finset.mem_univ _)⟩

private theorem decoderFloor_le (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : decoderFloor F ≤ F x := by
  classical
  exact Finset.min'_le _ (F x) (Finset.mem_image_of_mem F (Finset.mem_univ x))

private noncomputable def decoderCandidates (F : (Fin n → Bool) → ℝ) (p : ℝ × ℝ) : Finset ℝ := by
  classical
  exact insert (decoderFloor F) ((Finset.univ.filter (fun x => codePoint x ≤ p)).image F)

private theorem mem_decoderCandidates (F : (Fin n → Bool) → ℝ) (p : ℝ × ℝ) (v : ℝ) :
    v ∈ decoderCandidates F p ↔ v = decoderFloor F ∨ ∃ x, codePoint x ≤ p ∧ F x = v := by
  classical
  simp only [decoderCandidates, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem decoderCandidates_nonempty (F : (Fin n → Bool) → ℝ) (p : ℝ × ℝ) :
    (decoderCandidates F p).Nonempty :=
  ⟨decoderFloor F, (mem_decoderCandidates F p _).mpr (Or.inl rfl)⟩

private noncomputable def decoder (F : (Fin n → Bool) → ℝ) (p : ℝ × ℝ) : ℝ :=
  (decoderCandidates F p).max' (decoderCandidates_nonempty F p)

private theorem decoder_mono (F : (Fin n → Bool) → ℝ) : Monotone (decoder F) := by
  intro p q ordered
  have member : decoder F p ∈ decoderCandidates F p := Finset.max'_mem _ _
  have grown : decoder F p ∈ decoderCandidates F q := by
    rcases (mem_decoderCandidates F p _).mp member with floor | ⟨x, below, value⟩
    · exact (mem_decoderCandidates F q _).mpr (Or.inl floor)
    · exact (mem_decoderCandidates F q _).mpr (Or.inr ⟨x, below.trans ordered, value⟩)
  exact Finset.le_max' _ _ grown

private theorem decoder_at_code (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    decoder F (codePoint x) = F x := by
  apply le_antisymm
  · apply Finset.max'_le
    intro v member
    rcases (mem_decoderCandidates F (codePoint x) v).mp member with eq | ⟨y, below, eq⟩
    · rw [eq]
      exact decoderFloor_le F x
    · rw [← eq, codePoint_le_eq below]
  · exact Finset.le_max' _ _ ((mem_decoderCandidates F (codePoint x) _).mpr (Or.inr ⟨x,le_rfl,rfl⟩))

private noncomputable def countWeight (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.lastCases 0 (fun _ => bitScale n)

private theorem countWeight_nonneg (n : ℕ) (i : Fin (n+1)) : 0 ≤ countWeight n i := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [countWeight]
  · simpa only [countWeight, Fin.lastCases_castSucc] using (bitScale_pos n).le

private noncomputable def companionWeight (n : ℕ) : Fin (n+3) → ℝ :=
  Fin.lastCases 1 (Fin.lastCases 0 (Fin.lastCases 0 (fun i => bitScale n - codeWeight n i)))

private theorem companionWeight_nonneg (n : ℕ) (i : Fin (n+3)) : 0 ≤ companionWeight n i := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [companionWeight]
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · simp [companionWeight]
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · simp [companionWeight]
      · simpa only [companionWeight, Fin.lastCases_castSucc, sub_nonneg] using codeWeight_le_scale n a

private noncomputable def decoderSuffix (F : (Fin n → Bool) → ℝ) (i : Fin 5) : Gate (Fin n) (n+i.val) :=
  match i with
  | ⟨0, _⟩ => .mono (.affine 0 (codeWeight n) (codeWeight_nonneg n))
  | ⟨1, _⟩ => .mono (.affine 0 (countWeight n) (countWeight_nonneg n))
  | ⟨2, _⟩ => .neg (Fin.last (n+1))
  | ⟨3, _⟩ => .mono (.affine 0 (companionWeight n) (companionWeight_nonneg n))
  | ⟨4, _⟩ => .mono (.nonlinear (decoder F) (decoder_mono F) (Fin.castAdd 3 (Fin.last n)) (Fin.last (n+3)))
  | ⟨i+5, h⟩ => False.elim (by omega)

private noncomputable def decoderCircuit (F : (Fin n → Bool) → ℝ) : Circuit (Fin n) (n+5) where
  gates := Fin.addCases (motive := fun g => Gate (Fin n) g.val)
    (fun i => .mono (.input i)) (decoderSuffix F)
  output := Fin.natAdd n (4 : Fin 5)

private theorem decoderCircuit_gate_raw (F : (Fin n → Bool) → ℝ) (i : Fin n) :
    (decoderCircuit F).gates (i.castAdd 5) = .mono (.input i) := by
  simp only [decoderCircuit, Fin.addCases_left]

private theorem decoderCircuit_gate_suffix (F : (Fin n → Bool) → ℝ) (i : Fin 5) :
    (decoderCircuit F).gates (Fin.natAdd n i) = decoderSuffix F i := by
  simp only [decoderCircuit, Fin.addCases_right]

private theorem decoderCircuit_gate_kinds (F : (Fin n → Bool) → ℝ) (g : Fin (n+5)) :
    (decoderCircuit F).isNot g = decide (g = Fin.natAdd n (2 : Fin 5)) ∧
    (decoderCircuit F).isNonlinear g = decide (g = Fin.natAdd n (4 : Fin 5)) := by
  refine Fin.addCases ?_ ?_ g
  · intro i
    have different (a : Fin 5) : i.castAdd 5 ≠ Fin.natAdd n a := by
      intro eq
      have valEq := congrArg Fin.val eq
      change i.val = n+a.val at valEq
      omega
    simp [Circuit.isNot, Circuit.isNonlinear, decoderCircuit_gate_raw, different]
  · intro i
    fin_cases i <;> simp [Circuit.isNot, Circuit.isNonlinear, decoderCircuit_gate_suffix, decoderSuffix,
      Fin.ext_iff]

private theorem decoderCircuit_notGates (F : (Fin n → Bool) → ℝ) :
    (decoderCircuit F).notGates = {Fin.natAdd n (2 : Fin 5)} := by
  ext g
  simp only [Circuit.mem_notGates, (decoderCircuit_gate_kinds F g).1, decide_eq_true_eq, Finset.mem_singleton]

private theorem decoderCircuit_nonlinearGates (F : (Fin n → Bool) → ℝ) :
    (decoderCircuit F).nonlinearGates = {Fin.natAdd n (4 : Fin 5)} := by
  ext g
  simp only [Circuit.mem_nonlinearGates, (decoderCircuit_gate_kinds F g).2, decide_eq_true_eq, Finset.mem_singleton]

private theorem eval_decoder_raw (F : (Fin n → Bool) → ℝ) (w : Fin n → ℝ) (i : Fin n) :
    eval (decoderCircuit F) w (i.castAdd 5) = w i := by
  rw [eval, decoderCircuit_gate_raw]

private theorem eval_decoder_code (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    eval (decoderCircuit F) (binary x) (Fin.natAdd n (0 : Fin 5)) = realCode x := by
  rw [eval, decoderCircuit_gate_suffix]
  change 0 + (∑ i : Fin n, codeWeight n i * eval (decoderCircuit F) (binary x) (i.castAdd 5)) = _
  simp only [zero_add, eval_decoder_raw, weightedCode]

private theorem eval_decoder_count (F : (Fin n → Bool) → ℝ) (w : Fin n → ℝ) :
    eval (decoderCircuit F) w (Fin.natAdd n (1 : Fin 5)) = bitScale n * ∑ i, w i := by
  rw [eval, decoderCircuit_gate_suffix]
  change 0 + (∑ i : Fin (n+1), countWeight n i * eval (decoderCircuit F) w
    (child (Fin.natAdd n (1 : Fin 5)) i)) = _
  simp only [zero_add, Fin.sum_univ_castSucc, countWeight, Fin.lastCases_castSucc,
    Fin.lastCases_last, zero_mul, add_zero]
  change (∑ i : Fin n, bitScale n * eval (decoderCircuit F) w (i.castAdd 5)) = _
  simp only [eval_decoder_raw, Finset.mul_sum]

private theorem eval_decoder_not (F : (Fin n → Bool) → ℝ) (w : Fin n → ℝ) :
    eval (decoderCircuit F) w (Fin.natAdd n (2 : Fin 5)) = 1 - bitScale n * ∑ i, w i := by
  rw [eval, decoderCircuit_gate_suffix]
  change 1 - eval (decoderCircuit F) w (Fin.natAdd n (1 : Fin 5)) = _
  rw [eval_decoder_count]

private theorem eval_decoder_companion (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    eval (decoderCircuit F) (binary x) (Fin.natAdd n (3 : Fin 5)) = 1-realCode x := by
  rw [eval, decoderCircuit_gate_suffix]
  change 0 + (∑ i : Fin (n+3), companionWeight n i * eval (decoderCircuit F) (binary x)
    (child (Fin.natAdd n (3 : Fin 5)) i)) = _
  simp only [zero_add, Fin.sum_univ_castSucc, companionWeight, Fin.lastCases_castSucc,
    Fin.lastCases_last, zero_mul, add_zero, one_mul]
  change (∑ i : Fin n, (bitScale n - codeWeight n i) * eval (decoderCircuit F) (binary x) (i.castAdd 5)) +
    eval (decoderCircuit F) (binary x) (Fin.natAdd n (2 : Fin 5)) = _
  rw [eval_decoder_not]
  simp only [eval_decoder_raw, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, weightedCode]
  ring

private theorem eval_decoder_output (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    eval (decoderCircuit F) (binary x) (decoderCircuit F).output = F x := by
  change eval (decoderCircuit F) (binary x) (Fin.natAdd n (4 : Fin 5)) = _
  rw [eval, decoderCircuit_gate_suffix]
  change decoder F (eval (decoderCircuit F) (binary x) (Fin.natAdd n (0 : Fin 5)),
    eval (decoderCircuit F) (binary x) (Fin.natAdd n (3 : Fin 5))) = _
  rw [eval_decoder_code, eval_decoder_companion]
  exact decoder_at_code F x

/-- All values of the one complement are determined by the Hamming count. -/
noncomputable def complementValues (n : ℕ) : Finset ℝ :=
  Finset.univ.image (fun j : Fin (n+1) => 1 - bitScale n * (j.val:ℝ))

theorem complementValues_card (n : ℕ) : (complementValues n).card ≤ n+1 := by
  simpa only [complementValues, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin (n+1))))
      (f := fun j : Fin (n+1) => 1 - bitScale n * (j.val:ℝ)))

theorem complementValues_Icc (n : ℕ) (v : ℝ) (mem : v ∈ complementValues n) : v ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp mem
  have countLt : (j.val:ℝ) < (n:ℝ)+1 := by exact_mod_cast j.isLt
  have positive : 0 < (n:ℝ)+1 := by positivity
  have ratio : (j.val:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ positive).mpr (by simpa only [one_mul] using countLt.le)
  have value : bitScale n * (j.val:ℝ) = (j.val:ℝ)/((n:ℝ)+1) := by unfold bitScale; ring
  constructor
  · rw [value]
    exact sub_nonneg.mpr ratio
  · have nonneg : 0 ≤ bitScale n * (j.val:ℝ) := mul_nonneg (bitScale_pos n).le (Nat.cast_nonneg _)
    linarith only [nonneg]

private theorem eval_decoder_not_mem (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    eval (decoderCircuit F) (binary x) (Fin.natAdd n (2 : Fin 5)) ∈ complementValues n := by
  let count := ∑ i, (x i).toNat
  have bound : count ≤ n := by
    calc
      count ≤ ∑ _ : Fin n, (1:ℕ) := Finset.sum_le_sum (fun i _ => Bool.toNat_le (x i))
      _ = n := by simp
  rw [eval_decoder_not]
  apply Finset.mem_image.mpr
  refine ⟨⟨count,Nat.lt_succ_of_le bound⟩,Finset.mem_univ _,?_⟩
  simp only [count, binary, bitValue_cast_toNat, Nat.cast_sum]

/-- Arbitrary binary-cube functions admit one complement taking only Hamming-count
values and one binary nondecreasing gate, with free monotone affine gates. -/
theorem real_negation_collapse (F : (Fin n → Bool) → ℝ) :
    ∃ (C : Circuit (Fin n) (n+5)) (values : Finset ℝ),
      C.notGates.card = 1 ∧ C.nonlinearGates.card = 1 ∧ values.card ≤ n+1 ∧
      (∀ v ∈ values, v ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x g, g ∈ C.notGates → eval C (binary x) g ∈ values) ∧
      ∀ x, eval C (binary x) C.output = F x := by
  refine ⟨decoderCircuit F, complementValues n, ?_, ?_, complementValues_card n, complementValues_Icc n,
    ?_, eval_decoder_output F⟩
  · rw [decoderCircuit_notGates, Finset.card_singleton]
  · rw [decoderCircuit_nonlinearGates, Finset.card_singleton]
  · intro x g mem
    rw [decoderCircuit_notGates,Finset.mem_singleton] at mem
    rw [mem]
    exact eval_decoder_not_mem F x

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.InternalNot

open MonotoneReal (binary)
open scoped BigOperators

/-- The sharp universal output alphabet for a single real complement. -/
theorem one_complement_universal_iff (n K : ℕ) :
    (∀ F : (Fin n → Bool) → ℝ, ∃ (s : ℕ) (C : Circuit (Fin n) s) (A : Finset ℝ),
      C.notGates.card = 1 ∧ C.nonlinearGates.card ≤ 1 ∧ A.card ≤ K ∧
      (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x g, g ∈ C.notGates → eval C (binary x) g ∈ A) ∧
      ∀ x, eval C (binary x) C.output = F x) ↔ n+1 ≤ K := by
  constructor
  · intro universal
    let F : (Fin n → Bool) → ℝ := fun x => -(∑ i, binary x i)
    obtain ⟨_,C,A,one,_,small,_,allowed,exactValue⟩ := universal F
    obtain ⟨g,sole⟩ := Finset.card_eq_one.mp one
    have neg : g ∈ C.notGates := by rw [sole]; exact Finset.mem_singleton_self g
    exact (negative_hamming_needs_levels C g sole A
      (fun x => allowed x g neg) exactValue).trans small
  · intro allowed F
    obtain ⟨C,A,one,gates,small,bounded,values,correct⟩ := real_negation_collapse F
    exact ⟨_,C,A,one,gates.le,small.trans allowed,bounded,values,correct⟩

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.InternalNot

variable {V : Type} {s d : ℕ}

/-- Each complement has a finite range on binary weights. A layer spends
one unit for each level of a complement above its least level. -/
def Circuit.QuantizedNegations (C : Circuit V s) (cap : Fin d → ℕ) : Prop :=
  ∃ levels : Fin s → Finset ℝ, C.respectsLevelBudget levels cap ∧
    ∀ w, BinaryInput w → ∀ g ∈ C.notGates, eval C w g ∈ levels g

theorem quantized_negations_of_single (C : Circuit V s) (gate : Fin s)
    (sole : C.notGates = {gate}) (allowed : Finset ℝ) (K : ℕ)
    (few : allowed.card ≤ K) (atGate : ∀ w, BinaryInput w → eval C w gate ∈ allowed) :
    C.QuantizedNegations (fun _ : Fin 1 => K-1) := by
  classical
  refine ⟨fun _ => allowed, ⟨?_,?_⟩, ?_⟩
  · intro g _
    have bound := wireNotDepth_le_notCount C g
    simpa only [sole, Finset.card_singleton] using bound
  · intro i
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ 1*(allowed.card-1) := by
        apply Nat.mul_le_mul_right
        exact (Finset.card_filter_le _ _).trans (by rw [sole, Finset.card_singleton])
      _ ≤ _ := by rw [Nat.one_mul]; exact Nat.sub_le_sub_right few 1
  · intro w binary g neg
    have unique : g = gate := by simpa only [sole, Finset.mem_singleton] using neg
    simpa only [unique] using atGate w binary

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF matchingCopies card_matchingCopies
  card_matchingCopies_shore noShort_matchingCopies degree_matchingCopies)
open BinaryWeights (RelativeApproximates copies_satisfiable)

variable {k c m h n r s d : ℕ} {N : Fin k → Finset (Fin c)}

theorem relative_quantized_band_separator (B : PartiteMarkedBoard (pairs N m) h)
    (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (C : InternalNot.Circuit ↥(matchingCopies r B.board) s)
    (cap : Fin d → ℕ) (quantized : C.QuantizedNegations cap)
    (enough : (∏ i, (cap i+1)) ≤ n) (η : ℝ) (etaNonneg : 0 ≤ η)
    (cPos : 0 < c) (gap : CopyBandMargin N ends η)
    (approx : RelativeApproximates (matchingCopies r B.board) (fun w => InternalNot.eval C w C.output) η) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1) := by
  obtain ⟨levels, budget, allowed⟩ := quantized
  let endpoints := copyPrefixWeight B r ∘ ends
  have monotone : Monotone endpoints := (copyPrefixWeight_mono B r).comp ordered
  have allowedAt (j : Fin (n+1)) := allowed (endpoints j) (copyPrefixWeight_binary B r (ends j))
  exact relative_not_band_separator_of_pinned B ends ordered C η etaNonneg cPos gap approx
    (InternalNot.exists_pinned_quantized_box C endpoints monotone levels cap budget allowedAt enough)

def HasRelativeQuantizedBound (N : Fin (2*c) → Finset (Fin c)) (m h L r : ℕ)
    (cap : Fin d → ℕ) (η : ℝ) : Prop :=
  let u := collisionPairCount N*m*m
  ∃ (B : Finset Triple) (q : ℕ),
    r*(4*c*m+2*c+u) ≤ B.card ∧ B.card ≤ r*(294*2^h*(22*c*m+6*c+8*u)) ∧
    NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
    0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
    ∀ (s : ℕ) (C : InternalNot.Circuit ↥B s),
      C.QuantizedNegations cap →
      RelativeApproximates B (fun w => InternalNot.eval C w C.output) η →
      L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1

theorem relative_quantized_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ) (ends : Fin (n+1) → Fin (r+1)) (ordered : Monotone ends)
    (enough : (∏ i, (cap i+1)) ≤ n)
    (cPos : 0 < c) (mPos : 0 < m) (rPos : 0 < r) (hTwo : 2 ≤ h)
    (η : ℝ) (etaNonneg : 0 ≤ η) (gap : CopyBandMargin N ends η)
    (lower : ListLower N m L) :
    HasRelativeQuantizedBound N m h L r cap η := by
  obtain ⟨B⟩ := sparse_partite_marked_board (pairs N m) (by omega) mPos h hTwo
  let copies := matchingCopies r B.board
  have source := list_lower_of_color_separator N m L lower
  refine ⟨copies,r*B.q,?_,?_,noShort_matchingCopies r B.girth,
    degree_matchingCopies r B.board B.degree,copies_satisfiable r B.board B.satisfiable,
    Nat.mul_pos rPos B.qPos,?_,?_⟩
  · change _ ≤ (matchingCopies r B.board).card
    rw [card_matchingCopies]
    apply Nat.mul_le_mul_left
    simpa only [card_test, ← Nat.mul_assoc] using B.lower
  · change (matchingCopies r B.board).card ≤ _
    rw [card_matchingCopies]
    apply Nat.mul_le_mul_left
    simpa only [card_test, ← Nat.mul_assoc] using B.size
  · intro i
    change ((matchingCopies r B.board).image (fun t => t i)).card = r*B.q
    rw [card_matchingCopies_shore, B.balanced i]
  · intro _ C quantized approx
    have bound := source _ (relative_quantized_band_separator B ends ordered C cap quantized
      enough η etaNonneg cPos gap approx)
    simpa only [card_test] using bound

/-- Single-copy intervals spend the layer product directly in copies. -/
theorem uniform_quantized_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    let copies := ∏ i, (cap i+1)
    HasRelativeQuantizedBound N m h L copies cap (1/(100*(copies : ℝ))) := by
  let copies := ∏ i, (cap i+1)
  have positive : 0 < copies := by dsimp only [copies]; positivity
  exact relative_quantized_family N m h L cap (fun j : Fin (copies+1) => j)
    monotone_id (by rfl) cPos mPos positive hTwo (1/(100*(copies : ℝ))) (by positivity)
    (uniform_copy_band_margin N copies positive cPos small) lower

/-- Geometric intervals retain constant error for finite-valued complements. -/
theorem geometric_quantized_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cap : Fin d → ℕ) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    let groups := ∏ i, (cap i+1)
    HasRelativeQuantizedBound N m h L (2^groups-1) cap (1/200) := by
  let groups := ∏ i, (cap i+1)
  have groupsPos : 0 < groups := by dsimp only [groups]; positivity
  have two : 2 ≤ 2^groups := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) groupsPos
  have positive : 0 < 2^groups-1 := by omega
  exact relative_quantized_family N m h L cap (geometricCopyEnds groups)
    (geometricCopyEnds_mono groups) (by rfl) cPos mPos positive hTwo (1/200) (by norm_num)
    (geometric_copy_band_margin N groups cPos small) lower

theorem single_quantized_relative_family (N : Fin (2*c) → Finset (Fin c)) (m h L K : ℕ)
    (levelsPos : 0 < K) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasRelativeQuantizedBound N m h L (2^K-1) (fun _ : Fin 1 => K-1) (1/200) := by
  have width : K-1+1 = K := Nat.sub_add_cancel levelsPos
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, width] using
    geometric_quantized_family N m h L (fun _ : Fin 1 => K-1) cPos mPos hTwo small lower

theorem single_uniform_quantized_family (N : Fin (2*c) → Finset (Fin c)) (m h L K : ℕ)
    (levelsPos : 0 < K) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (lower : ListLower N m L) :
    HasRelativeQuantizedBound N m h L K (fun _ : Fin 1 => K-1) (1/(100*(K : ℝ))) := by
  have width : K-1+1 = K := Nat.sub_add_cancel levelsPos
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, width] using
    uniform_quantized_family N m h L (fun _ : Fin 1 => K-1) cPos mPos hTwo small lower

end PEqualNP.SparsePartite.Collision
