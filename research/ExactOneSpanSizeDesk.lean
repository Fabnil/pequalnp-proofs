import Mathlib

namespace BinaryParitySpan

abbrev F₂ := ZMod 2

variable {m : ℕ}

def bit (b : Bool) : F₂ := if b then 1 else 0

def parity (z : Fin m → Bool) : F₂ := ∑ i, bit (z i)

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

end BinaryParitySpan

namespace BinaryParitySubspaces

abbrev F₂ := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module F₂ V]
variable {m : ℕ}

noncomputable def without (U : Fin m → Submodule F₂ V) (i : Fin m) : Submodule F₂ V :=
  ⨆ j : {j : Fin m // j ≠ i}, U j.1

theorem le_without (U : Fin m → Submodule F₂ V) {i j : Fin m} (diff : j ≠ i) :
    U j ≤ without U i :=
  le_iSup (fun a : {a : Fin m // a ≠ i} => U a.1) ⟨j, diff⟩

theorem independent_witness (U : Fin m → Submodule F₂ V) (target : V)
    (present : target ∈ ⨆ i, U i) (essential : ∀ i, target ∉ without U i) :
    ∃ v : Fin m → V, (∀ i, v i ∈ U i) ∧ (∑ i, v i) = target ∧ LinearIndependent F₂ v := by
  classical
  have inFull : target ∈ ⨆ i ∈ (Finset.univ : Finset (Fin m)), U i := by simpa using present
  obtain ⟨a, eq⟩ := (Submodule.mem_iSup_finset_iff_exists_sum U target).1 inFull
  let v := fun i => (a i : V)
  have witness (i : Fin m) : v i ∈ U i := (a i).property
  refine ⟨v, witness, eq, ?_⟩
  rw [linearIndependent_iff_notMem_span]
  intro i dependent
  apply essential i
  rw [← eq]
  apply Submodule.sum_mem
  intro j _
  by_cases same : j = i
  · subst j
    refine (Submodule.span_le.2 ?_) dependent
    rintro _ ⟨j, member, rfl⟩
    change j ∈ (Set.univ : Set (Fin m)) ∧ j ∉ ({i} : Set (Fin m)) at member
    have diff : j ≠ i := by simpa only [Set.mem_singleton_iff] using member.2
    exact le_without U diff (witness j)
  · exact le_without U same (witness j)

theorem essential_when_flips_reject {S : Fin m → Bool → Submodule F₂ V} {target : V}
    (z : Fin m → Bool)
    (rejects : ∀ i, target ∉ ⨆ j, S j (Function.update z i (!(z i)) j)) :
    ∀ i, target ∉ without (fun j => S j (z j)) i := by
  classical
  intro i member
  let flipped := Function.update z i (!(z i))
  have retained : without (fun j => S j (z j)) i ≤ ⨆ j, S j (flipped j) := by
    unfold without
    apply iSup_le
    rintro ⟨j, diff⟩
    change S j (z j) ≤ ⨆ j, S j (flipped j)
    have bitEq : flipped j = z j := by simp [flipped, diff]
    rw [← bitEq]
    exact le_iSup (fun j => S j (flipped j)) j
  exact rejects i (retained member)

end BinaryParitySubspaces

namespace BinaryParitySubspaces

variable {V : Type*} [AddCommGroup V] [Module F₂ V]
variable {m : ℕ}

open BinaryParitySpan (exactlyOne singletonInput singleton_exactly_one exactly_one_isolated)

private theorem vectors_from_singletons {S : Fin m → Bool → Submodule F₂ V} {target : V}
    (correct : ∀ z, exactlyOne z ↔ target ∈ ⨆ i, S i (z i)) (a : Fin m) :
    ∃ v : Fin m → V, (∀ i, v i ∈ S i (singletonInput a i)) ∧
      (∑ i, v i) = target ∧ ∀ i, v i ≠ 0 := by
  have yes := singleton_exactly_one a
  have essential := essential_when_flips_reject (singletonInput a)
    (fun i member => exactly_one_isolated _ yes i ((correct _).2 member))
  obtain ⟨v, member, total, independent⟩ := independent_witness _ target ((correct _).1 yes) essential
  exact ⟨v, member, total, independent.ne_zero⟩

private theorem unique_nonzero_on_line {U : Submodule F₂ V} (one : Module.finrank F₂ U = 1)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) (xPos : x ≠ 0) (yPos : y ≠ 0) : x = y := by
  rw [eq_span_singleton_of_mem_of_finrank_eq_one one hx xPos] at hy
  obtain ⟨c, eq⟩ := Submodule.mem_span_singleton.1 hy
  rcases (by decide : ∀ c : F₂, c = 0 ∨ c = 1) c with zero | one
  · exact (yPos (by simpa only [zero, zero_smul] using eq.symm)).elim
  · simpa only [one, one_smul] using eq

private theorem twice_zero (x : V) : (2 : ℕ) • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul F₂, show ((2 : ℕ) : F₂) = 0 by decide, zero_smul]

private theorem thrice_eq (x : V) : (3 : ℕ) • x = x := by
  rw [← Nat.cast_smul_eq_nsmul F₂, show ((3 : ℕ) : F₂) = 1 by decide, one_smul]

theorem exact_one_thin_negatives {S : Fin m → Bool → Submodule F₂ V} {target : V}
    (correct : ∀ z, exactlyOne z ↔ target ∈ ⨆ i, S i (z i)) :
    (Finset.univ.filter (fun i => Module.finrank F₂ (S i false) = 1)).card ≤ 2 := by
  classical
  choose v active total nonzero using vectors_from_singletons correct
  let thin : Finset (Fin m) := Finset.univ.filter (fun i => Module.finrank F₂ (S i false) = 1)
  by_contra notBounded
  have big : 3 ≤ thin.card := by dsimp only [thin]; omega
  obtain ⟨T, within, three⟩ := Finset.exists_subset_card_eq big
  let z : Fin m → Bool := fun a => decide (a ∈ T)
  let combined : Fin m → V := fun a => ∑ h ∈ T, v h a
  have negative (a h : Fin m) (different : a ≠ h) : v h a ∈ S a false := by
    simpa [singletonInput, different] using active h a
  have member (a : Fin m) : combined a ∈ S a (z a) := by
    by_cases inT : a ∈ T
    · have thinRank : Module.finrank F₂ (S a false) = 1 := (Finset.mem_filter.1 (within inT)).2
      have two : (T.erase a).card = 2 := by
        have erased := Finset.card_erase_add_one inT
        omega
      obtain ⟨j, jmem⟩ := Finset.card_pos.1 (show 0 < (T.erase a).card by omega)
      have common (h : Fin m) (hmem : h ∈ T.erase a) : v h a = v j a :=
        unique_nonzero_on_line thinRank (negative a h (Finset.ne_of_mem_erase hmem).symm)
          (negative a j (Finset.ne_of_mem_erase jmem).symm) (nonzero h a) (nonzero j a)
      have cancel : (∑ h ∈ T.erase a, v h a) = 0 := by
        calc
          (∑ h ∈ T.erase a, v h a) = ∑ _h ∈ T.erase a, v j a := Finset.sum_congr rfl common
          _ = 0 := by simp [two, twice_zero]
      have keep : combined a = v a a := by
        change (∑ h ∈ T, v h a) = v a a
        rw [← Finset.sum_erase_add _ (fun h => v h a) inT, cancel, zero_add]
      rw [keep]
      simpa [z, inT, singletonInput] using active a a
    · have all : ∀ h ∈ T, v h a ∈ S a false := fun h hmem =>
        negative a h (fun eq => inT (eq ▸ hmem))
      simpa [combined, z, inT] using Submodule.sum_mem (S a false) all
  have representation : (∑ a, combined a) = target := by
    change (∑ a, ∑ h ∈ T, v h a) = target
    rw [Finset.sum_comm]
    simp only [total, Finset.sum_const, three, thrice_eq]
  have accepted : target ∈ ⨆ i, S i (z i) := by
    rw [← representation]
    apply Submodule.sum_mem
    exact fun a _ => le_iSup (fun j => S j (z j)) a (member a)
  have one := (correct z).2 accepted
  have found : (Finset.univ.filter (fun a => z a = true)) = T := by
    ext a
    simp [z]
  simp [exactlyOne, found, three] at one

variable [FiniteDimensional F₂ V]

theorem exact_one_size_lower (large : 2 ≤ m) {S : Fin m → Bool → Submodule F₂ V} {target : V}
    (correct : ∀ z, exactlyOne z ↔ target ∈ ⨆ i, S i (z i)) :
    3 * m - 2 ≤ ∑ i, (Module.finrank F₂ (S i false) + Module.finrank F₂ (S i true)) := by
  classical
  choose v active _ nonzero using vectors_from_singletons correct
  have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by
    simpa only [Fintype.card_fin] using (show 1 < m by omega))
  have present (i : Fin m) (b : Bool) : ∃ x : V, x ∈ S i b ∧ x ≠ 0 := by
    cases b
    · obtain ⟨j, different⟩ := exists_ne i
      exact ⟨v j i, by simpa [singletonInput, different.symm] using active j i, nonzero j i⟩
    · exact ⟨v i i, by simpa [singletonInput] using active i i, nonzero i i⟩
  have positive (i : Fin m) (b : Bool) : 1 ≤ Module.finrank F₂ (S i b) := by
    obtain ⟨x, inside, different⟩ := present i b
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, inside⟩, fun eq => different (congrArg Subtype.val eq)⟩
  let negativeRank : Fin m → ℕ := fun i => Module.finrank F₂ (S i false)
  let positiveRank : Fin m → ℕ := fun i => Module.finrank F₂ (S i true)
  let thin : Finset (Fin m) := Finset.univ.filter (fun i => negativeRank i = 1)
  have few : thin.card ≤ 2 := exact_one_thin_negatives correct
  have indicatorSum : (∑ i : Fin m, if i ∈ thin then 1 else 0) = thin.card := by
    rw [Finset.sum_boole]
    simp
  have negatives : 2 * m ≤ (∑ i, negativeRank i) + thin.card := by
    calc
      2 * m = ∑ _i : Fin m, 2 := by simp [mul_comm]
      _ ≤ ∑ i, (negativeRank i + if i ∈ thin then 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases yes : i ∈ thin
        · have rank := positive i false
          change 1 ≤ negativeRank i at rank
          simp only [ite_eq_left yes]
          omega
        · have high : negativeRank i ≠ 1 := by
            intro eq
            exact yes (Finset.mem_filter.2 ⟨Finset.mem_univ _, eq⟩)
          have rank := positive i false
          change 1 ≤ negativeRank i at rank
          simp only [ite_eq_right yes, add_zero]
          omega
      _ = _ := by rw [Finset.sum_add_distrib, indicatorSum]
  have positives : m ≤ ∑ i, positiveRank i := by
    calc
      m = ∑ _i : Fin m, (1 : ℕ) := by simp
      _ ≤ ∑ i, positiveRank i := Finset.sum_le_sum fun i _ => positive i true
  change 3 * m - 2 ≤ ∑ i, (negativeRank i + positiveRank i)
  rw [Finset.sum_add_distrib]
  omega

theorem exact_one_size_desk :
    ∀ (m d : ℕ) (S : Fin m → Bool → Submodule (ZMod 2) (Fin d → ZMod 2))
      (target : Fin d → ZMod 2),
      2 ≤ m →
      (∀ z : Fin m → Bool, (Finset.univ.filter (fun i => z i = true)).card = 1 ↔
        target ∈ ⨆ i, S i (z i)) →
      3 * m - 2 ≤ ∑ i, (Module.finrank (ZMod 2) (S i false) + Module.finrank (ZMod 2) (S i true)) := by
  intro m d S target large correct
  exact exact_one_size_lower (S := S) (target := target) large correct

end BinaryParitySubspaces
