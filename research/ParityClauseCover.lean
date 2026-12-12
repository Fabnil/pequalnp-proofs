import Mathlib

namespace ParityClauseCover

open Finset

variable {n q r : ℕ}

def blockCount (block : Fin n → Fin q) (word : Finset (Fin n)) (b : Fin q) : ℕ :=
  (word.filter fun i => block i = b).card

def sameParity (block : Fin n → Fin q) (x y : Finset (Fin n)) : Prop :=
  ∀ b, blockCount block x b % 2 = blockCount block y b % 2

def falsifies (positive negative word : Finset (Fin n)) : Prop :=
  Disjoint positive word ∧ negative ⊆ word

theorem insert_pair_sameParity {block : Fin n → Fin q} {word : Finset (Fin n)}
    {i j : Fin n} (hi : i ∉ word) (hj : j ∉ word) (hij : i ≠ j)
    (hblock : block i = block j) : sameParity block (insert i (insert j word)) word := by
  intro b
  unfold blockCount
  rw [filter_insert, filter_insert]
  by_cases hb : block j = b
  · simp only [hb, ite_true, hblock]
    have hj' : j ∉ word.filter (fun x => block x = b) :=
      fun h => hj (mem_filter.mp h).1
    have hi' : i ∉ insert j (word.filter fun x => block x = b) := by
      simp only [mem_insert, mem_filter, not_or]
      exact ⟨hij, fun h => hi h.1⟩
    rw [card_insert_of_notMem hi', card_insert_of_notMem hj']
    omega
  · simp only [hblock, hb, ite_false]

theorem unmentionedZeros_card_le {block : Fin n → Fin q}
    {positive negative y : Finset (Fin n)} (hy : y.card + 2 = r)
    (hf : falsifies positive negative y)
    (hpass : ∀ x : Finset (Fin n), x.card = r → sameParity block x y →
      ¬ falsifies positive negative x) :
    (univ \ (y ∪ positive)).card ≤ q := by
  classical
  rw [← Fintype.card_fin q, ← card_univ]
  apply card_le_card_of_injOn block (fun _ _ => mem_univ _)
  intro i hi j hj heq
  by_contra hij
  obtain ⟨hiy, hip⟩ := notMem_union.mp (mem_sdiff.mp hi).2
  obtain ⟨hjy, hjp⟩ := notMem_union.mp (mem_sdiff.mp hj).2
  have hit : i ∉ insert j y := by simp [hij, hiy]
  have hcard : (insert i (insert j y)).card = r := by
    rw [card_insert_of_notMem hit, card_insert_of_notMem hjy]
    omega
  apply hpass _ hcard (insert_pair_sameParity hiy hjy hij heq)
  constructor
  · simpa [disjoint_insert_right, hip, hjp] using hf.1
  · intro k hk
    exact mem_insert_of_mem (mem_insert_of_mem (hf.2 hk))

section Counting

variable {ι : Type*}
variable {positive negative : ι → Finset (Fin n)}

def accepts (positive negative : ι → Finset (Fin n)) (term : Finset ι)
    (x : Finset (Fin n)) : Prop :=
  ∀ c ∈ term, ¬ falsifies (positive c) (negative c) x

theorem exists_clause_encoding (hq : q < r) {x : Finset (Fin n)} (hx : x.card = r)
    {term : Finset ι} {block : Fin n → Fin q}
    (hweight : ∀ y, accepts positive negative term y → y.card = r)
    (hcover : ∀ y, y.card = r → sameParity block y x → accepts positive negative term y) :
    ∃ c : ι, ∃ free restored : Finset (Fin n),
      free.card ≤ q ∧ restored.card ≤ 2 ∧ x = (univ \ (positive c ∪ free)) ∪ restored := by
  classical
  have hcollision : ∃ i ∈ x, ∃ j ∈ x, i ≠ j ∧ block i = block j := by
    by_contra! hn
    have H := card_le_card_of_injOn block (t := (univ : Finset (Fin q)))
      (s := x) (fun _ _ => mem_univ _) (fun i hi j hj he => by
        by_contra hne
        exact hn i hi j hj hne he)
    simp [hx, not_le.mpr hq] at H
  obtain ⟨i, hi, j, hj, hij, heq⟩ := hcollision
  let y := (x.erase i).erase j
  have hiy : i ∉ y := by simp [y]
  have hjy : j ∉ y := by simp [y]
  have hyn : x = insert i (insert j y) := by
    rw [show y = (x.erase i).erase j from rfl, insert_erase (mem_erase.mpr ⟨hij.symm, hj⟩),
      insert_erase hi]
  have hycard : y.card + 2 = r := by
    have hit : i ∉ insert j y := by simp [hij, hiy]
    rw [hyn, card_insert_of_notMem hit, card_insert_of_notMem hjy] at hx
    omega
  have hpar : sameParity block x y := by
    rw [hyn]
    exact insert_pair_sameParity hiy hjy hij heq
  have hyreject : ¬ accepts positive negative term y := by
    intro h
    have := hweight y h
    omega
  unfold accepts at hyreject
  push Not at hyreject
  obtain ⟨c, hc, hf⟩ := hyreject
  let free := univ \ (y ∪ positive c)
  have hfree : free.card ≤ q := by
    apply unmentionedZeros_card_le (block := block) hycard hf
    intro w hw hp
    apply hcover w hw _ c hc
    intro b
    exact (hp b).trans (hpar b).symm
  have hydecode : y = univ \ (positive c ∪ free) := by
    ext a
    have hp (ha : a ∈ positive c) : a ∉ y := disjoint_left.mp hf.1 ha
    simp only [free, mem_sdiff, mem_univ, mem_union, true_and]
    have hdisj : ¬ (a ∈ positive c ∧ a ∈ y) := fun ⟨h₁, h₂⟩ => hp h₁ h₂
    tauto
  refine ⟨c, free, {i, j}, hfree, ?_, ?_⟩
  · simp [hij]
  · rw [← hydecode, hyn]
    ext a
    simp only [mem_insert, mem_union, mem_singleton]
    tauto

private def code (word : Finset (Fin n)) (b : ℕ) : Fin b → Option (Fin n) :=
  fun j => word.sort[j.val]?

private theorem code_inj {x y : Finset (Fin n)} {b : ℕ} (hx : x.card ≤ b)
    (hy : y.card ≤ b) (h : code x b = code y b) : x = y := by
  have heq : x.sort = y.sort := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < b
    · exact congrFun h ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by simpa using hx.trans (Nat.le_of_not_gt hi)),
        List.getElem?_eq_none (by simpa using hy.trans (Nat.le_of_not_gt hi))]
  ext a
  rw [← mem_sort (r := (· ≤ ·)), heq, mem_sort]

variable [Fintype ι]

theorem covered_card_le (words : Finset (Finset (Fin n)))
    (h : ∀ x ∈ words, ∃ c : ι, ∃ free restored : Finset (Fin n),
      free.card ≤ q ∧ restored.card ≤ 2 ∧ x = (univ \ (positive c ∪ free)) ∪ restored) :
    words.card ≤ Fintype.card ι * (n + 1) ^ (q + 2) := by
  classical
  have hw (x : ↥words) := h x.val x.property
  choose c free restored hfree hrestored hx using hw
  let encode (x : ↥words) : ι × (Fin q → Option (Fin n)) × (Fin 2 → Option (Fin n)) :=
    (c x, code (free x) q, code (restored x) 2)
  have hi : Function.Injective encode := by
    intro x y heq
    have hc : c x = c y := congrArg Prod.fst heq
    have hf : free x = free y := code_inj (hfree x) (hfree y) (congrArg (fun k => k.2.1) heq)
    have hr : restored x = restored y :=
      code_inj (hrestored x) (hrestored y) (congrArg (fun k => k.2.2) heq)
    apply Subtype.ext
    rw [hx x, hx y, hc, hf, hr]
  simpa [pow_add] using Fintype.card_le_of_injective encode hi

theorem middle_clause_cover (E : Finset (Finset (Fin n))) (hq : q < n / 2)
    (h : ∀ x : Finset (Fin n), x.card = n / 2 → x ∉ E →
      ∃ term : Finset ι, ∃ block : Fin n → Fin q,
        (∀ y, accepts positive negative term y → y.card = n / 2) ∧
        (∀ y, y.card = n / 2 → sameParity block y x → accepts positive negative term y)) :
    2 ^ n ≤ (n + 1) * E.card + Fintype.card ι * (n + 1) ^ (q + 3) := by
  classical
  let middle := (univ : Finset (Fin n)).powersetCard (n / 2)
  have hm : ∀ x, x ∈ middle ↔ x.card = n / 2 := by simp [middle]
  have hcod : (middle \ E).card ≤ Fintype.card ι * (n + 1) ^ (q + 2) := by
    apply covered_card_le (positive := positive)
    intro x hx
    obtain ⟨hmid, hE⟩ := mem_sdiff.mp hx
    obtain ⟨term, block, hterm, hpar⟩ := h x ((hm x).mp hmid) hE
    exact exists_clause_encoding hq ((hm x).mp hmid) hterm hpar
  have hcard : n.choose (n / 2) ≤ E.card + Fintype.card ι * (n + 1) ^ (q + 2) := by
    calc
      _ = middle.card := by simp [middle, card_powersetCard]
      _ ≤ (middle \ E).card + E.card := card_le_card_sdiff_add_card
      _ ≤ _ := by omega
  have hchoose : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
    calc
      2 ^ n = ∑ i ∈ range (n + 1), n.choose i := (Nat.sum_range_choose n).symm
      _ ≤ ∑ _i ∈ range (n + 1), n.choose (n / 2) :=
        sum_le_sum (fun i _ => Nat.choose_le_middle i n)
      _ = (n + 1) * n.choose (n / 2) := by simp [sum_const]
  calc
    _ ≤ (n + 1) * n.choose (n / 2) := hchoose
    _ ≤ (n + 1) * (E.card + Fintype.card ι * (n + 1) ^ (q + 2)) :=
      Nat.mul_le_mul_left _ hcard
    _ = _ := by rw [Nat.mul_add, show q + 3 = (q + 2) + 1 by omega, pow_succ]; ring

end Counting

end ParityClauseCover
