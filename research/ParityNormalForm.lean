import Mathlib

namespace BinaryParitySpan

abbrev F₂ := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module F₂ V]
variable {m : ℕ}

def bit (b : Bool) : F₂ := if b then 1 else 0

def parity (z : Fin m → Bool) : F₂ := ∑ i, bit (z i)

def active (rows : Fin m → Bool → V) (z : Fin m → Bool) (i : Fin m) : V := rows i (z i)

def base (rows : Fin m → Bool → V) (i : Fin m) : V := rows i false

def combine (v : Fin m → V) (c : Fin m → F₂) : V := ∑ i, c i • v i

def Recognizes (rows : Fin m → Bool → V) (target : V) : Prop :=
  ∀ z, parity z = 1 ↔ target ∈ Submodule.span F₂ (Set.range (active rows z))

theorem parity_iff_weight (z : Fin m → Bool) :
    parity z = 1 ↔ (Finset.univ.filter (fun j => z j = true)).card % 2 = 1 := by
  simp only [parity, bit, Finset.sum_boole]
  constructor
  · intro odd
    have one : (1 : F₂).val = 1 := by decide
    simpa only [ZMod.val_natCast, one] using
      congrArg ZMod.val odd
  · intro odd
    rw [← ZMod.natCast_mod _ 2, odd, Nat.cast_one]

def NormalForm (rows : Fin m → Bool → V) (target : V) : Prop :=
  ∃ delta : V,
    (∀ i, rows i true = base rows i + delta) ∧
    target = (∑ i, base rows i) + delta ∧
    delta ∉ Submodule.span F₂ (Set.range (base rows)) ∧
    ∀ c : Fin m → F₂, combine (base rows) c = 0 →
      c = (fun _ => 0) ∨ c = (fun _ => 1)

private theorem field_cases (r : F₂) : r = 0 ∨ r = 1 :=
  (by decide : ∀ x : F₂, x = 0 ∨ x = 1) r

private theorem flip_bit (b : Bool) : bit (!b) = bit b + 1 := by
  cases b <;> decide

private theorem one_add_one : (1 : F₂) + 1 = 0 := by decide

private theorem parity_flip (z : Fin m → Bool) (i : Fin m) :
    parity (Function.update z i (!(z i))) = parity z + 1 := by
  classical
  have term (j : Fin m) :
      bit (Function.update z i (!(z i)) j) = bit (z j) + if j = i then 1 else 0 := by
    by_cases same : j = i
    · subst j
      simp [flip_bit]
    · simp [same]
  unfold parity
  simp_rw [term, Finset.sum_add_distrib]
  simp

def singletonInput (i : Fin m) : Fin m → Bool := Function.update (fun _ => false) i true

private theorem singleton_parity (i : Fin m) : parity (singletonInput i) = 1 := by
  classical
  unfold parity
  rw [Finset.sum_eq_single i]
  · simp [singletonInput, bit]
  · intro j _ diff
    simp [singletonInput, bit, diff]
  · simp

theorem all_coefficients_one_of_no_flip {rows : Fin m → Bool → V} {target : V}
    (z : Fin m → Bool)
    (rejects : ∀ i, target ∉ Submodule.span F₂ (Set.range
      (active rows (Function.update z i (!(z i))))))
    (c : Fin m → F₂) (represents : combine (active rows z) c = target) : c = (fun _ => 1) := by
  classical
  funext i
  rcases field_cases (c i) with zero | one
  · exfalso
    let flipped := Function.update z i (!(z i))
    have same : combine (active rows flipped) c = combine (active rows z) c := by
      unfold combine
      apply Finset.sum_congr rfl
      intro j _
      by_cases isFlipped : j = i
      · subst j
        simp [zero]
      · simp [active, flipped, isFlipped]
    have member : target ∈ Submodule.span F₂ (Set.range (active rows flipped)) :=
      (Submodule.mem_span_range_iff_exists_fun F₂).2 ⟨c, same.trans represents⟩
    exact rejects i member
  · exact one

private theorem all_coefficients_one {rows : Fin m → Bool → V} {target : V}
    (correct : Recognizes rows target) (z : Fin m → Bool) (odd : parity z = 1)
    (c : Fin m → F₂) (represents : combine (active rows z) c = target) : c = (fun _ => 1) := by
  refine all_coefficients_one_of_no_flip z (fun i member => ?_) c represents
  have newOdd := (correct _).2 member
  rw [parity_flip, odd, one_add_one] at newOdd
  exact zero_ne_one newOdd

private theorem active_sum {rows : Fin m → Bool → V} {target : V}
    (correct : Recognizes rows target) (z : Fin m → Bool) (odd : parity z = 1) :
    (∑ i, active rows z i) = target := by
  obtain ⟨c, represents⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).1 ((correct z).1 odd)
  have all := all_coefficients_one correct z odd c represents
  simpa [combine, all] using represents

omit [Module F₂ V] in
private theorem singleton_sum (rows : Fin m → Bool → V) (i : Fin m) :
    (∑ j, active rows (singletonInput i) j) = (∑ j, base rows j) + (rows i true - rows i false) := by
  classical
  calc
    (∑ j, active rows (singletonInput i) j) =
        ∑ j, (base rows j + if j = i then rows i true - rows i false else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases equal : j = i
      · subst j
        simp [active, singletonInput, base]
      · simp [active, singletonInput, base, equal]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem base_kernel {rows : Fin m → Bool → V} {target : V}
    (correct : Recognizes rows target) (c : Fin m → F₂) (relation : combine (base rows) c = 0) :
    c = (fun _ => 0) ∨ c = (fun _ => 1) := by
  classical
  by_cases someZero : ∃ i, c i = 0
  · obtain ⟨i, zero⟩ := someZero
    let z := singletonInput i
    have lifted : combine (active rows z) c = 0 := by
      calc
        combine (active rows z) c = combine (base rows) c := by
          unfold combine
          apply Finset.sum_congr rfl
          intro j _
          by_cases equal : j = i
          · subst j
            simp [zero]
          · simp [z, active, singletonInput, base, equal]
        _ = 0 := relation
    have odd : parity z = 1 := singleton_parity i
    have plus : combine (active rows z) (fun j => c j + 1) = target := by
      simp only [combine, add_smul, one_smul, Finset.sum_add_distrib]
      change combine (active rows z) c + (∑ j, active rows z j) = target
      rw [lifted, zero_add, active_sum correct z odd]
    have all := all_coefficients_one correct z odd _ plus
    left
    funext j
    have equality : c j + 1 = 1 := congrFun all j
    exact add_right_cancel (b := 1) (by simpa only [zero_add] using equality)
  · right
    funext i
    exact (field_cases (c i)).resolve_left fun zero => someZero ⟨i, zero⟩

theorem normal_of_recognizes {rows : Fin m → Bool → V} {target : V} (positive : 0 < m)
    (correct : Recognizes rows target) : NormalForm rows target := by
  classical
  let i : Fin m := ⟨0, positive⟩
  let delta := rows i true - rows i false
  have targetEq (j : Fin m) : target = (∑ t, base rows t) + (rows j true - rows j false) :=
    (active_sum correct _ (singleton_parity j)).symm.trans (singleton_sum rows j)
  have atBase : target = (∑ t, base rows t) + delta := targetEq i
  refine ⟨delta, ?_, atBase, ?_, base_kernel correct⟩
  · intro j
    have differences := add_left_cancel ((targetEq j).symm.trans atBase)
    calc
      rows j true = (rows j true - rows j false) + rows j false := by simp
      _ = base rows j + delta := by rw [differences]; exact add_comm _ _
  · intro inside
    let W := Submodule.span F₂ (Set.range (base rows))
    have bases : (∑ j, base rows j) ∈ W :=
      Submodule.sum_mem W fun j _ => Submodule.subset_span ⟨j, rfl⟩
    have targetIn : target ∈ W := atBase ▸ Submodule.add_mem W bases inside
    have bad := (correct (fun _ => false)).2 targetIn
    simp [parity, bit] at bad

private theorem active_decompose {rows : Fin m → Bool → V} {delta : V}
    (relation : ∀ i, rows i true = base rows i + delta) (z : Fin m → Bool) (i : Fin m) :
    active rows z i = base rows i + bit (z i) • delta := by
  cases b : z i <;> simp [active, b, bit, relation, base]

private theorem combine_decompose {rows : Fin m → Bool → V} {delta : V}
    (link : ∀ i, rows i true = base rows i + delta) (z : Fin m → Bool) (c : Fin m → F₂) :
    combine (active rows z) c = combine (base rows) c + (∑ j, c j * bit (z j)) • delta := by
  simp only [combine, active_decompose link, smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]

theorem recognizes_of_normal {rows : Fin m → Bool → V} {target : V}
    (normal : NormalForm rows target) : Recognizes rows target := by
  classical
  obtain ⟨delta, link, targetEq, outside, kernel⟩ := normal
  intro z
  constructor
  · intro odd
    refine (Submodule.mem_span_range_iff_exists_fun F₂).2 ⟨fun _ => 1, ?_⟩
    change combine (active rows z) (fun _ => 1) = target
    rw [combine_decompose link]
    simp only [combine, one_smul, one_mul]
    change (∑ j, base rows j) + parity z • delta = target
    rw [odd, one_smul]
    exact targetEq.symm
  · intro accepted
    obtain ⟨c, represented⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).1 accepted
    change combine (active rows z) c = target at represented
    rw [combine_decompose link, targetEq] at represented
    let dot : F₂ := ∑ j, c j * bit (z j)
    change combine (base rows) c + dot • delta = (∑ j, base rows j) + delta at represented
    have dotOne : dot = 1 := by
      rcases field_cases dot with zero | one
      · exfalso
        let W := Submodule.span F₂ (Set.range (base rows))
        have all (j : Fin m) : base rows j ∈ W := Submodule.subset_span ⟨j, rfl⟩
        have leftIn : combine (base rows) c ∈ W := Submodule.sum_smul_mem W c fun j _ => all j
        have rightIn : (∑ j, base rows j) ∈ W := Submodule.sum_mem W fun j _ => all j
        rw [zero, zero_smul, add_zero] at represented
        have form : delta = combine (base rows) c - (∑ j, base rows j) := by rw [represented, add_comm, add_sub_cancel_right]
        exact outside (form ▸ Submodule.sub_mem W leftIn rightIn)
      · exact one
    have equalBase := add_right_cancel (by simpa only [dotOne, one_smul] using represented)
    have dependent : combine (base rows) (fun j => c j - 1) = 0 := by
      simp only [combine, sub_smul, one_smul, Finset.sum_sub_distrib]
      change combine (base rows) c - (∑ j, base rows j) = 0
      rw [equalBase, sub_self]
    rcases kernel _ dependent with allZero | allOne
    · have all (j : Fin m) : c j = 1 := sub_eq_zero.mp (congrFun allZero j)
      simpa only [dot, all, one_mul, parity] using dotOne
    · have all (j : Fin m) : c j = 0 := by
        have eq : c j - 1 = 1 := congrFun allOne j
        exact (sub_eq_iff_eq_add.mp eq).trans one_add_one
      simp [dot, all] at dotOne

/-- A binary span program with one active row per input bit recognizes parity
exactly when its rows are obtained by one common shift of the base family. -/
theorem recognizes_iff_normal {rows : Fin m → Bool → V} {target : V} (positive : 0 < m) :
    Recognizes rows target ↔ NormalForm rows target :=
  ⟨normal_of_recognizes positive, recognizes_of_normal⟩

private theorem negative_eq (x : V) : -x = x := by
  rw [← neg_one_smul F₂, show (-1 : F₂) = 1 by decide, one_smul]

private theorem double_zero (x : V) : x + x = 0 :=
  (congrArg (x + ·) (negative_eq x).symm).trans (add_neg_cancel x)

theorem sum_iff_of_isolated {P : (Fin m → Bool) → Prop}
    {rows : Fin m → Bool → V} {target : V}
    (correct : ∀ z, P z ↔ target ∈ Submodule.span F₂ (Set.range (active rows z)))
    (isolated : ∀ z, P z → ∀ i, ¬ P (Function.update z i (!(z i)))) (z : Fin m → Bool) :
    P z ↔ (∑ i, active rows z i) = target := by
  constructor
  · intro yes
    obtain ⟨c, representation⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).1 ((correct z).1 yes)
    have all := all_coefficients_one_of_no_flip z (fun i member => isolated z yes i ((correct _).2 member))
      c representation
    simpa only [all, one_smul] using representation
  · intro all
    exact (correct z).2 ((Submodule.mem_span_range_iff_exists_fun F₂).2
      ⟨fun _ => 1, by simpa only [one_smul] using all⟩)

private theorem row_xor_three {f : Bool → V} (a b c : Bool) :
    f (Bool.xor (Bool.xor a b) c) = f a + f b + f c := by
  let delta := f true - f false
  have form (s : Bool) : f s = f false + bit s • delta := by
    cases s <;> simp [bit, delta]
  have coef : bit (Bool.xor (Bool.xor a b) c) = bit a + bit b + bit c := by
    cases a <;> cases b <;> cases c <;> decide
  rw [form (Bool.xor (Bool.xor a b) c), coef, add_smul, add_smul,
    form a, form b, form c]
  calc
    f false + (bit a • delta + bit b • delta + bit c • delta) =
        ((f false + f false) + f false) + (bit a • delta + bit b • delta + bit c • delta) := by
      rw [double_zero, zero_add]
    _ = _ := by abel

/-- If every positive input is isolated, a binary one-row-per-literal span
program recognizes an affine set. Here affinity is expressed as ternary XOR closure. -/
theorem isolated_accepts_xor_three {P : (Fin m → Bool) → Prop}
    {rows : Fin m → Bool → V} {target : V}
    (correct : ∀ z, P z ↔ target ∈ Submodule.span F₂ (Set.range (active rows z)))
    (isolated : ∀ z, P z → ∀ i, ¬ P (Function.update z i (!(z i))))
    {x y z : Fin m → Bool} (hx : P x) (hy : P y) (hz : P z) :
    P (fun j => Bool.xor (Bool.xor (x j) (y j)) (z j)) := by
  let mixed := fun j => Bool.xor (Bool.xor (x j) (y j)) (z j)
  apply (sum_iff_of_isolated correct isolated mixed).2
  calc
    (∑ i, active rows mixed i) =
        ∑ i, (active rows x i + active rows y i + active rows z i) :=
      Finset.sum_congr rfl fun i _ => row_xor_three (x i) (y i) (z i)
    _ = target := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        (sum_iff_of_isolated correct isolated x).1 hx,
        (sum_iff_of_isolated correct isolated y).1 hy,
        (sum_iff_of_isolated correct isolated z).1 hz, double_zero, zero_add]

def exactlyOne (z : Fin m → Bool) : Prop := (Finset.univ.filter fun j => z j = true).card = 1

theorem singleton_exactly_one (i : Fin m) : exactlyOne (singletonInput i) := by
  classical
  have selected : (Finset.univ.filter (fun j => singletonInput i j = true)) = {i} := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases equal : j = i
    · subst j
      simp [singletonInput]
    · simp [singletonInput, equal]
  simp [exactlyOne, selected]

theorem exactly_one_isolated (z : Fin m → Bool) (yes : exactlyOne z) (i : Fin m) :
    ¬ exactlyOne (Function.update z i (!(z i))) := by
  intro flipped
  have old : parity z = 1 := (parity_iff_weight z).2 (by simp [exactlyOne] at yes; rw [yes])
  have next : parity (Function.update z i (!(z i))) = 1 := (parity_iff_weight _).2
    (by simp [exactlyOne] at flipped; rw [flipped])
  rw [parity_flip, old, one_add_one] at next
  exact zero_ne_one next

theorem exactly_one_not_affine (large : 3 ≤ m) :
    ∃ x y z : Fin m → Bool, exactlyOne x ∧ exactlyOne y ∧ exactlyOne z ∧
      ¬ exactlyOne (fun i => Bool.xor (Bool.xor (x i) (y i)) (z i)) := by
  classical
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  let k : Fin m := ⟨2, by omega⟩
  have ij : i ≠ j := fun eq => by have v := congrArg Fin.val eq; simp [i, j] at v
  have ik : i ≠ k := fun eq => by have v := congrArg Fin.val eq; simp [i, k] at v
  have jk : j ≠ k := fun eq => by have v := congrArg Fin.val eq; simp [j, k] at v
  let mixed := fun a => Bool.xor (Bool.xor (singletonInput i a) (singletonInput j a)) (singletonInput k a)
  refine ⟨singletonInput i, singletonInput j, singletonInput k, singleton_exactly_one i,
    singleton_exactly_one j, singleton_exactly_one k, fun accepts => ?_⟩
  change exactlyOne mixed at accepts
  have selected : (Finset.univ.filter (fun a => mixed a = true)) = {i, j, k} := by
    ext a
    by_cases first : a = i
    · subst a
      simp [mixed, singletonInput, ij, ik]
    by_cases second : a = j
    · subst a
      simp [mixed, singletonInput, ij.symm, jk]
    by_cases third : a = k
    · subst a
      simp [mixed, singletonInput, ik.symm, jk.symm]
    simp [mixed, singletonInput, first, second, third]
  have size : ({i, j, k} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ij, ik]),
      Finset.card_insert_of_notMem (by simp [jk]), Finset.card_singleton]
  simp [exactlyOne, selected, size] at accepts

theorem exactly_one_no_binary_single_rows (large : 3 ≤ m)
    (rows : Fin m → Bool → V) (target : V) :
    ¬ ∀ z, exactlyOne z ↔ target ∈ Submodule.span F₂ (Set.range (active rows z)) := by
  intro correct
  obtain ⟨x, y, z, hx, hy, hz, reject⟩ := exactly_one_not_affine large
  exact reject (isolated_accepts_xor_three correct exactly_one_isolated hx hy hz)

noncomputable def canonicalBase {n : ℕ} (basis : Module.Basis (Option (Fin n)) F₂ V) : Fin (n + 1) → V :=
  Fin.snoc (fun j : Fin n => basis (some j)) (∑ j : Fin n, basis (some j))

noncomputable def canonicalRows {n : ℕ} (basis : Module.Basis (Option (Fin n)) F₂ V) : Fin (n + 1) → Bool → V :=
  fun j b => canonicalBase basis j + bit b • basis none

theorem canonical_recognizes {n : ℕ} (basis : Module.Basis (Option (Fin n)) F₂ V) :
    Recognizes (canonicalRows basis) (basis none) := by
  classical
  apply recognizes_of_normal
  let short := fun j : Fin n => basis (some j)
  have baseEq : base (canonicalRows basis) = canonicalBase basis := by
    funext j
    simp [base, canonicalRows, bit]
  have independ : LinearIndependent F₂ short := (linearIndependent_option.mp basis.linearIndependent).1
  have outside : basis none ∉ Submodule.span F₂ (Set.range short) :=
    (linearIndependent_option.mp basis.linearIndependent).2
  refine ⟨basis none, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [canonicalRows, baseEq, bit]
  · rw [baseEq, Fin.sum_univ_castSucc]
    simp only [canonicalBase, Fin.snoc_castSucc, Fin.snoc_last, double_zero, zero_add]
  · rw [baseEq]
    intro inside
    apply outside
    refine (Submodule.span_le.2 ?_) inside
    rintro _ ⟨j, rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [canonicalBase, Fin.snoc_last]
      exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
    · rw [canonicalBase, Fin.snoc_castSucc]
      exact Submodule.subset_span ⟨i, rfl⟩
  · intro c dependency
    rw [baseEq] at dependency
    simp only [combine, Fin.sum_univ_castSucc, canonicalBase, Fin.snoc_castSucc,
      Fin.snoc_last, Finset.smul_sum, ← Finset.sum_add_distrib, ← add_smul] at dependency
    have vanishes := (Fintype.linearIndependent_iff.mp independ)
      (fun i => c i.castSucc + c (Fin.last n)) dependency
    have same (i : Fin n) : c i.castSucc = c (Fin.last n) :=
      add_right_cancel ((vanishes i).trans (double_zero (c (Fin.last n))).symm)
    rcases field_cases (c (Fin.last n)) with zero | one
    · left
      funext j
      exact Fin.lastCases zero (fun i => (same i).trans zero) j
    · right
      funext j
      exact Fin.lastCases one (fun i => (same i).trans one) j

theorem tight_exists (n : ℕ) :
    ∃ (rows : Fin (n + 1) → Bool → Fin (n + 1) → F₂) (target : Fin (n + 1) → F₂),
      Recognizes rows target := by
  let basis := (Pi.basisFun F₂ (Fin (n + 1))).reindex (finSuccEquiv n)
  exact ⟨canonicalRows basis, basis none, canonical_recognizes basis⟩

private theorem base_sum_zero {rows : Fin m → Bool → Fin m → F₂} {target : Fin m → F₂}
    (normal : NormalForm rows target) : (∑ j, base rows j) = 0 := by
  classical
  obtain ⟨delta, _, _, outside, kernel⟩ := normal
  by_contra nonzero
  have indep : LinearIndependent F₂ (base rows) := by
    rw [Fintype.linearIndependent_iff]
    intro c relation j
    rcases kernel c relation with allZero | allOne
    · exact congrFun allZero j
    · exact False.elim (nonzero (by simpa only [allOne, one_smul] using relation))
  have plus := indep.option outside
  have tooMany := plus.fintype_card_le_finrank
  simp only [Fintype.card_option, Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at tooMany
  omega

private theorem omit_last_independent {n : ℕ} {rows : Fin (n + 1) → Bool → V}
    (kernel : ∀ c : Fin (n + 1) → F₂, combine (base rows) c = 0 →
      c = (fun _ => 0) ∨ c = (fun _ => 1)) :
    LinearIndependent F₂ (fun i : Fin n => base rows i.castSucc) := by
  rw [Fintype.linearIndependent_iff]
  intro c relation i
  have extended : combine (base rows) (Fin.snoc c 0) = 0 := by
    simp only [combine, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      zero_smul, add_zero]
    exact relation
  rcases kernel _ extended with allZero | allOne
  · simpa only [Fin.snoc_castSucc] using congrFun allZero i.castSucc
  · have impossible : (0 : F₂) = 1 := by
      simpa only [Fin.snoc_last] using congrFun allOne (Fin.last n)
    exact (zero_ne_one impossible).elim

theorem tight_canonical {n : ℕ} {rows : Fin (n + 1) → Bool → Fin (n + 1) → F₂}
    {target : Fin (n + 1) → F₂} (correct : Recognizes rows target) :
    ∃ basis : Module.Basis (Option (Fin n)) F₂ (Fin (n + 1) → F₂),
      target = basis none ∧
      (∀ j : Fin n, rows j.castSucc false = basis (some j)) ∧
      rows (Fin.last n) false = ∑ j : Fin n, basis (some j) ∧
      (∀ j, rows j true = rows j false + target) ∧
      Module.finrank F₂ (Submodule.span F₂ (Set.range (base rows))) = n := by
  classical
  have normal := normal_of_recognizes (Nat.succ_pos n) correct
  have totalZero := base_sum_zero normal
  obtain ⟨delta, link, goalEq, outside, kernel⟩ := normal
  have targetDelta : target = delta := by simpa only [totalZero, zero_add] using goalEq
  let omitLast := fun j : Fin n => base rows j.castSucc
  have last : base rows (Fin.last n) = ∑ j, omitLast j := by
    rw [Fin.sum_univ_castSucc] at totalZero
    exact (eq_neg_of_add_eq_zero_right totalZero).trans (negative_eq _)
  have sameSpan : Submodule.span F₂ (Set.range (base rows)) =
      Submodule.span F₂ (Set.range omitLast) := by
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [last]
        exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩
      · exact Submodule.subset_span ⟨j, rfl⟩
    · exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩)
  have indep : LinearIndependent F₂ omitLast := omit_last_independent kernel
  have augIndep := indep.option (show delta ∉ Submodule.span F₂ (Set.range omitLast) by rwa [← sameSpan])
  let aug := fun o : Option (Fin n) => Option.casesOn' o delta omitLast
  have cardEq : Fintype.card (Option (Fin n)) = Module.finrank F₂ (Fin (n + 1) → F₂) := by
    simp [Module.finrank_fintype_fun_eq_card]
  let basis := basisOfLinearIndependentOfCardEqFinrank' aug augIndep cardEq
  have eval (o : Option (Fin n)) : basis o = aug o := by simp [basis]
  refine ⟨basis, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [eval]
  · intro j
    rw [eval]
    rfl
  · simp only [eval]
    exact last
  · intro j
    rw [targetDelta]
    exact link j
  · rw [sameSpan, finrank_span_eq_card indep, Fintype.card_fin]

theorem tight_isomorphic {n : ℕ}
    {rows₁ rows₂ : Fin (n + 1) → Bool → Fin (n + 1) → F₂} {target₁ target₂ : Fin (n + 1) → F₂}
    (correct₁ : Recognizes rows₁ target₁) (correct₂ : Recognizes rows₂ target₂) :
    ∃ changeBasis : (Fin (n + 1) → F₂) ≃ₗ[F₂] (Fin (n + 1) → F₂),
      changeBasis target₁ = target₂ ∧ ∀ i b, changeBasis (rows₁ i b) = rows₂ i b := by
  obtain ⟨b₁, t₁, short₁, last₁, plus₁, _⟩ := tight_canonical correct₁
  obtain ⟨b₂, t₂, short₂, last₂, plus₂, _⟩ := tight_canonical correct₂
  let iso : (Fin (n + 1) → F₂) ≃ₗ[F₂] (Fin (n + 1) → F₂) :=
    b₁.equiv b₂ (Equiv.refl (Option (Fin n)))
  have maps (i : Option (Fin n)) : iso (b₁ i) = b₂ i := by
    change b₁.equiv b₂ (Equiv.refl (Option (Fin n))) (b₁ i) = b₂ i
    simp only [Module.Basis.equiv_apply, Equiv.refl_apply]
  have target : iso target₁ = target₂ := by rw [t₁, t₂, maps]
  have falseRows (i : Fin (n + 1)) : iso (rows₁ i false) = rows₂ i false := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [last₁, last₂, map_sum, maps]
    · rw [short₁, short₂, maps]
  refine ⟨iso, target, fun i b => ?_⟩
  cases b
  · exact falseRows i
  · rw [plus₁, plus₂, map_add, falseRows, target]

theorem tight_one {rows : Fin 1 → Bool → Fin 1 → F₂} {target : Fin 1 → F₂}
    (correct : Recognizes rows target) : rows 0 false = 0 ∧ rows 0 true = target := by
  obtain ⟨_, _, _, last, link, _⟩ := tight_canonical (n := 0) correct
  have zero : rows 0 false = 0 := by simpa using last
  exact ⟨zero, by rw [link, zero, zero_add]⟩

theorem tight_unique_isomorphism {n : ℕ}
    {rows₁ rows₂ : Fin (n + 1) → Bool → Fin (n + 1) → F₂} {target₁ target₂ : Fin (n + 1) → F₂}
    (correct₁ : Recognizes rows₁ target₁) (correct₂ : Recognizes rows₂ target₂) :
    ∃! changeBasis : (Fin (n + 1) → F₂) ≃ₗ[F₂] (Fin (n + 1) → F₂),
      changeBasis target₁ = target₂ ∧ ∀ i b, changeBasis (rows₁ i b) = rows₂ i b := by
  obtain ⟨ourMap, goals, rows⟩ := tight_isomorphic correct₁ correct₂
  obtain ⟨basis, target, short, _, _, _⟩ := tight_canonical correct₁
  refine ⟨ourMap, ⟨goals, rows⟩, fun other ⟨otherGoals, otherRows⟩ => ?_⟩
  apply basis.ext'
  intro i
  cases i with
  | none => rw [← target, goals, otherGoals]
  | some j => rw [← short, rows, otherRows]

end BinaryParitySpan
