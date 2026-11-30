import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

private theorem factorial_density (D : ℕ) : D^D ≤ 3^D * D.factorial := by
  have bound := Real.pow_div_factorial_le_exp (D : ℝ) (by positivity) D
  have exponential : Real.exp (D : ℝ) ≤ (3 : ℝ)^D := calc
    _ = Real.exp 1 ^ D := by simpa only [mul_one] using Real.exp_nat_mul (1 : ℝ) D
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le _
  have scaled := (div_le_iff₀ (by positivity : 0 < (D.factorial : ℝ))).mp (bound.trans exponential)
  exact_mod_cast scaled

private theorem descFactorial_density {D k : ℕ} (positive : 0 < D) (room : k ≤ D) :
    D^k ≤ 3^D * D.descFactorial k := by
  have rest : (D-k).factorial ≤ D^(D-k) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D^(D-k) by positivity)
  calc
    D^k * D^(D-k) = D^D := by rw [← pow_add, Nat.add_sub_of_le room]
    _ ≤ 3^D * D.factorial := factorial_density D
    _ = (3^D * D.descFactorial k) * (D-k).factorial := by
      rw [← Nat.factorial_mul_descFactorial room]
      ac_rfl
    _ ≤ (3^D * D.descFactorial k) * D^(D-k) := Nat.mul_le_mul_left _ rest

private noncomputable def goodHashes {n : ℕ} (S : Finset (Fin n)) (D : ℕ) :
    Finset (Fin n → Fin D) := by
  classical
  exact Finset.univ.filter fun h => Set.InjOn h (S : Set (Fin n))

@[simp] private theorem mem_goodHashes {n D : ℕ} {S : Finset (Fin n)} {h : Fin n → Fin D} :
    h ∈ goodHashes S D ↔ Set.InjOn h (S : Set (Fin n)) := by
  classical
  simp [goodHashes]

private noncomputable def goodEquiv {n : ℕ} (S : Finset (Fin n)) (D : ℕ) :
    ↥(goodHashes S D) ≃ (↥S ↪ Fin D) × (↥(Sᶜ) → Fin D) := by
  classical
  let join (p : (↥S ↪ Fin D) × (↥(Sᶜ) → Fin D)) (i : Fin n) : Fin D :=
    if yes : i ∈ S then p.1 ⟨i,yes⟩ else p.2 ⟨i,Finset.mem_compl.mpr yes⟩
  refine {
    toFun := fun h => ⟨⟨fun i => h.val i.val, ?_⟩, fun i => h.val i.val⟩
    invFun := fun p => ⟨join p, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro a b same
    exact Subtype.ext (mem_goodHashes.mp h.property a.property b.property same)
  · apply mem_goodHashes.mpr
    intro a ha b hb same
    have aS : a ∈ S := ha
    have bS : b ∈ S := hb
    have point : (⟨a,aS⟩ : ↥S) = ⟨b,bS⟩ := p.1.injective (by
      simpa only [join,dite_eq_left aS,dite_eq_left bS] using same)
    exact congrArg Subtype.val point
  · intro h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp [join,hi]
      rfl
    · simp [join,hi]
  · intro p
    apply Prod.ext
    · exact Function.Embedding.ext fun i => by simp [join]
    · funext i
      simp [join, Finset.mem_compl.mp i.property]

private theorem goodHashes_card {n : ℕ} (S : Finset (Fin n)) (D : ℕ) :
    (goodHashes S D).card = D.descFactorial S.card * D^(n-S.card) := by
  classical
  rw [← Fintype.card_coe, Fintype.card_congr (goodEquiv S D), Fintype.card_prod,
    Fintype.card_embedding_eq, Fintype.card_fun]
  simp

private theorem goodHashes_density {n D : ℕ} (S : Finset (Fin n)) (positive : 0 < D)
    (size : S.card ≤ D) : D^n ≤ 3^D * (goodHashes S D).card := by
  have within : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  rw [goodHashes_card]
  calc
    D^n = D^S.card * D^(n-S.card) := by
      rw [← pow_add, Nat.add_sub_of_le within]
    _ ≤ (3^D * D.descFactorial S.card) * D^(n-S.card) :=
      Nat.mul_le_mul_right _ (descFactorial_density positive size)
    _ = _ := by rw [Nat.mul_assoc]

private noncomputable def badTuples {α : Type*} [Fintype α] (A : Finset α) (s : ℕ) :
    Finset (Fin s → α) := by
  classical
  exact Finset.univ.filter fun u => ∀ j, u j ∈ Aᶜ

@[simp] private theorem mem_badTuples {α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset α} {s : ℕ} {u : Fin s → α} : u ∈ badTuples A s ↔ ∀ j, u j ∉ A := by
  classical
  simp [badTuples]

private theorem badTuples_card {α : Type*} [Fintype α] (A : Finset α) (s : ℕ) :
    (badTuples A s).card = (Fintype.card α - A.card)^s := by
  classical
  let e : ↥(badTuples A s) ≃ (Fin s → ↥(Aᶜ)) :=
    { toFun := fun u j => ⟨u.val j,Finset.mem_compl.mpr (mem_badTuples.mp u.property j)⟩
      invFun := fun p => ⟨fun j => (p j).val,
        mem_badTuples.mpr (fun j => Finset.mem_compl.mp (p j).property)⟩
      left_inv := fun u => Subtype.ext rfl
      right_inv := fun p => funext (fun j => Subtype.ext rfl) }
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Finset.card_compl] using
    Fintype.card_congr e

private theorem density_doubles {N a c : ℕ} (nonempty : 0 < N) (size : c ≤ N)
    (density : N ≤ a*c) : 2*(N-c)^a ≤ N^a := by
  let b := N-c
  have total : b+c = N := Nat.sub_add_cancel size
  have bound : b ≤ a*c := (Nat.sub_le _ _).trans density
  cases a with
  | zero => simp at density; omega
  | succ a =>
    have addend : b^(a+1) ≤ (a+1)*b^a*c := calc
      _ = b^a*b := by rw [pow_succ]
      _ ≤ b^a*((a+1)*c) := Nat.mul_le_mul_left _ bound
      _ = _ := by ac_rfl
    calc
      2*b^(a+1) = b^(a+1)+b^(a+1) := two_mul _
      _ ≤ b^(a+1)+(a+1)*b^a*c := Nat.add_le_add_left addend _
      _ ≤ N^(a+1) := by
        simpa only [Nat.cast_id,Nat.succ_sub_one,total] using
          pow_add_mul_le_add_pow (a := b) (b := c) (Nat.zero_le _) (Nat.zero_le _) (a+1)

private theorem exists_hash_family_pos (n D : ℕ) (positive : 0 < D) :
    ∃ H : Finset (Fin n → Fin D), H.card ≤ 3^D*(n+1) ∧
      ∀ S : Finset (Fin n), S.card ≤ D → ∃ h ∈ H, Set.InjOn h (S : Set (Fin n)) := by
  classical
  let N := D^n
  let a := (3 : ℕ)^D
  let r := a*(n+1)
  let small : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card ≤ D)
  let bad := small.biUnion (fun S => badTuples (goodHashes S D) r)
  have count : Fintype.card (Fin n → Fin D) = N := by simp [N]
  have plenty : 0 < N^r := pow_pos (pow_pos positive _) _
  have bound (S : Finset (Fin n)) (sized : S.card ≤ D) :
      2^(n+1)*(badTuples (goodHashes S D) r).card ≤ N^r := by
    rw [badTuples_card,count]
    let c := (goodHashes S D).card
    have size : c ≤ N := (Finset.card_le_univ _).trans_eq count
    have half := density_doubles (pow_pos positive n) size (goodHashes_density S positive sized)
    change 2^(n+1)*(N-c)^(a*(n+1)) ≤ N^(a*(n+1))
    rw [pow_mul (N-c), pow_mul N, ← mul_pow]
    exact Nat.pow_le_pow_left half _
  have smallCount : small.card ≤ 2^n := by
    simpa only [Fintype.card_finset,Fintype.card_fin] using Finset.card_le_univ small
  have scaled : 2^n*(2*bad.card) ≤ 2^n*N^r := calc
    _ = 2^(n+1)*bad.card := by rw [pow_succ, mul_assoc]
    _ ≤ 2^(n+1)*(∑ S ∈ small, (badTuples (goodHashes S D) r).card) :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ S ∈ small, 2^(n+1)*(badTuples (goodHashes S D) r).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _S ∈ small, N^r := Finset.sum_le_sum (fun S inSmall =>
      bound S (Finset.mem_filter.mp inSmall).2)
    _ = small.card*N^r := by simp
    _ ≤ 2^n*N^r := Nat.mul_le_mul_right _ smallCount
  have half := Nat.le_of_mul_le_mul_left scaled (show 0 < (2 : ℕ)^n by positivity)
  have proper : bad.card < (Finset.univ : Finset (Fin r → Fin n → Fin D)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, count]
    omega
  obtain ⟨h, used⟩ := Finset.sdiff_nonempty_of_card_lt_card proper
  have avoids := (Finset.mem_sdiff.mp used).2
  refine ⟨Finset.univ.image h, by simpa [r] using Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := h), ?_⟩
  intro S size
  have found : ∃ j, h j ∈ goodHashes S D := by
    by_contra missing
    apply avoids
    exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,size⟩,
      mem_badTuples.mpr (fun j good => missing ⟨j,good⟩)⟩
  obtain ⟨j, hit⟩ := found
  exact ⟨h j,Finset.mem_image_of_mem h (Finset.mem_univ j),mem_goodHashes.mp hit⟩

/-- There is a small family of colorings that separates every support of at
most D coordinates. A palette with one color also covers the empty support. -/
theorem exists_sparse_perfect_hash_family (n D : ℕ) :
    ∃ H : Finset (Fin n → Fin (max 1 D)), H.card ≤ 3^D*(n+1) ∧
      ∀ S : Finset (Fin n), S.card ≤ D → ∃ h ∈ H, Set.InjOn h (S : Set (Fin n)) := by
  classical
  by_cases positive : 0 < D
  · rw [max_eq_right positive]
    exact exists_hash_family_pos n D positive
  · have zero : D = 0 := by omega
    subst D
    let h : Fin n → Fin (max 1 0) := fun _ => ⟨0,by decide⟩
    refine ⟨{h},by simp,fun S size => ?_⟩
    have empty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    subst S
    exact ⟨h,by simp,by simp⟩

end PEqualNP.ResolutionCover.SliceComparator
