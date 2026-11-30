import NearFischerCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {n M r g : ℕ}
variable {f : (Fin n → Bool) → Bool}

/-- Use the height itself when it has the required parity, and the preceding integer otherwise. -/
def parityScore (f : (Fin n → Bool) → Bool) (H : ℕ → ℕ) (X : Fin n → Bool) : ℕ :=
  let h := H (hammingWeight X)
  if h % 2 = (f X).toNat then h else h-1

private theorem score_threshold_iff (H : ℕ → ℕ) (S : (Fin n → Bool) → ℕ)
    (scoreParity : ∀ X, S X % 2 = (f X).toNat)
    (scoreChoice : ∀ X, S X = H (hammingWeight X) ∨ S X = H (hammingWeight X)-1)
    {t : ℕ} (positive : 0 < t) (X : Fin n → Bool) :
    t ≤ S X ↔ t < H (hammingWeight X) ∨
      (H (hammingWeight X) = t ∧ (f X).toNat = t % 2) := by
  have parity := scoreParity X
  rcases scoreChoice X with equal | equal <;> rw [equal] at parity ⊢ <;> omega

private theorem height_threshold_band (H : ℕ → ℕ) (heightMono : Monotone H) (t : ℕ) :
    ∃ k : ℕ, (fun X : Fin n → Bool => decide (t ≤ H (hammingWeight X))) =
      bandExtension k 0 (fun _ => true) := by
  classical
  by_cases hit : ∃ k : ℕ, t ≤ H k
  · let k := Nat.find hit
    refine ⟨k,?_⟩
    funext X
    by_cases below : hammingWeight X < k
    · have miss : ¬ t ≤ H (hammingWeight X) := Nat.find_min hit below
      simp [bandExtension,below,miss]
    · have enough : t ≤ H (hammingWeight X) :=
        (Nat.find_spec hit).trans (heightMono (Nat.le_of_not_gt below))
      simp [bandExtension,below,enough]
  · refine ⟨n+1,?_⟩
    funext X
    have cap : hammingWeight X ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
    have miss : ¬ t ≤ H (hammingWeight X) := fun h => hit ⟨_,h⟩
    simp [bandExtension,Nat.lt_succ_of_le cap,miss]

private theorem cb_scoreParityTest (source : Cb (Fin n) g f) (t : ℕ) :
    Cb (Fin n) (g+1) (fun X => decide ((f X).toNat = t % 2)) := by
  rcases Nat.mod_two_eq_zero_or_one t with even | odd
  · apply source.not.congr
    intro X
    cases f X <;> simp [even]
  · apply (source.mono (Nat.le_succ g)).congr
    intro X
    cases f X <;> simp [odd]

private theorem monotone_score_threshold (source : Cb (Fin n) g f)
    (H : ℕ → ℕ) (heightMono : Monotone H) (S : (Fin n → Bool) → ℕ) (scoreMono : Monotone S)
    (scoreParity : ∀ X, S X % 2 = (f X).toNat)
    (scoreChoice : ∀ X, S X = H (hammingWeight X) ∨ S X = H (hammingWeight X)-1)
    {t : ℕ} (positive : 0 < t)
    (fiber : (∀ X Y, H (hammingWeight X) = t → H (hammingWeight Y) = t → f X = f Y) ∨
      (∃ k, ∀ X : Fin n → Bool, H (hammingWeight X) = t → hammingWeight X = k)) :
    MonotoneComputes (bandGateBudget n 0 (g+1)) (fun X => decide (t ≤ S X)) := by
  classical
  have test := score_threshold_iff H S scoreParity scoreChoice positive
  have mono : Monotone (fun X => decide (t ≤ S X)) := by
    intro X Y ordered
    apply Bool.le_iff_imp.mpr
    simp only [decide_eq_true_eq]
    exact fun accepted => accepted.trans (scoreMono ordered)
  have byHeight (threshold : ℕ)
      (same : ∀ X, decide (t ≤ S X) = decide (threshold ≤ H (hammingWeight X))) :
      MonotoneComputes (bandGateBudget n 0 (g+1)) (fun X => decide (t ≤ S X)) := by
    obtain ⟨k,band⟩ := height_threshold_band (n := n) H heightMono threshold
    exact monotone_compiles_padded_band ((Cb.const true).mono (by omega)) mono ((funext same).trans band)
  by_cases present : ∃ X : Fin n → Bool, H (hammingWeight X) = t
  · obtain ⟨sample,hit⟩ := present
    rcases fiber with constant | ⟨k,layer⟩
    · by_cases matchingBit : (f sample).toNat = t % 2
      · apply byHeight t
        intro X
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,test X]
        constructor
        · intro yes
          omega
        · intro yes
          by_cases equal : H (hammingWeight X) = t
          · exact Or.inr ⟨equal,(congrArg Bool.toNat (constant X sample equal hit)).trans matchingBit⟩
          · exact Or.inl (by omega)
      · apply byHeight (t+1)
        intro X
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,test X]
        constructor
        · rintro (higher | ⟨equal,bit⟩)
          · omega
          · exact (matchingBit ((congrArg Bool.toNat (constant X sample equal hit)).symm.trans bit)).elim
        · exact fun higher => Or.inl (by omega)
    · have atHeight : H k = t := by simpa only [layer sample hit] using hit
      apply monotone_compiles_padded_band (q := k) (d := 0) (cb_scoreParityTest source t) mono
      funext X
      rcases lt_trichotomy (hammingWeight X) k with low | same | high
      · have before : H (hammingWeight X) ≤ t := (heightMono low.le).trans_eq atHeight
        have different : H (hammingWeight X) ≠ t := fun eq => low.ne (layer X eq)
        have reject : ¬ t ≤ S X := by rw [test X]; omega
        rw [bandExtension_eq_of_below low]
        exact decide_eq_false_iff_not.mpr reject
      · apply Bool.eq_iff_iff.mpr
        simp [bandExtension,same,atHeight,test X]
      · have after : t ≤ H (hammingWeight X) := atHeight.symm.trans_le (heightMono high.le)
        have different : H (hammingWeight X) ≠ t := fun eq => high.ne' (layer X eq)
        have accept : t ≤ S X := (test X).mpr (Or.inl (by omega))
        rw [bandExtension_eq_of_above (show k+0 < hammingWeight X by simpa using high)]
        exact decide_eq_true accept
  · apply byHeight (t+1)
    intro X
    have different : H (hammingWeight X) ≠ t := fun eq => present ⟨X,eq⟩
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,test X]
    omega

/-- The even score tests are rank thresholds and the odd tests are rank guards. -/
theorem negation_compiles_of_score_thresholds {a : ℕ} (S : (Fin n → Bool) → ℕ)
    (scoreParity : ∀ X, S X % 2 = (f X).toNat) (scoreRange : ∀ X, S X < 2*M)
    (positive : 0 < M) (limit : M ≤ 2^r)
    (thresholds : ∀ t : ℕ, 0 < t → t < 2*M → MonotoneComputes a (fun X => decide (t ≤ S X))) :
    NegationComputes ((M-1)*a+M*a+4*(M-1)+2*M) r f := by
  let R (X : Fin n → Bool) := S X / 2
  have rankRange (X : Fin n → Bool) : R X < M := by
    have := scoreRange X
    dsimp [R]
    omega
  have threshold (i : Fin (M-1)) : MonotoneComputes a (rankThreshold R i.val) := by
    apply (thresholds (2*(i.val+1)) (by omega) (by have := i.isLt; omega)).congr
    intro X
    apply Bool.eq_iff_iff.mpr
    simp only [rankThreshold,R,decide_eq_true_eq]
    omega
  have guard (i : Fin M) : MonotoneComputes a (rankGuard R f i.val) := by
    apply (thresholds (2*i.val+1) (by omega) (by have := i.isLt; omega)).congr
    intro X
    apply Bool.eq_iff_iff.mpr
    simp only [rankGuard,rankThreshold,R,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    have bit := scoreParity X
    cases out : f X <;> simp [out] at bit ⊢ <;> omega
  exact negation_compiles_rank_guards R f positive rankRange limit threshold guard

def compressedHeightGateBudget (n M g : ℕ) : ℕ := 2*M*((n+2)^3+2*g+9)

/-- A bounded monotone score with prescribed parity gives a small circuit
when each exceptional height has constant output or occupies one layer. -/
theorem negation_compiles_compressed_height (source : Cb (Fin n) g f)
    (H : ℕ → ℕ) (heightMono : Monotone H) (S : (Fin n → Bool) → ℕ) (scoreMono : Monotone S)
    (scoreParity : ∀ X, S X % 2 = (f X).toNat) (scoreRange : ∀ X, S X < 2*M)
    (scoreChoice : ∀ X, S X = H (hammingWeight X) ∨ S X = H (hammingWeight X)-1)
    (fibers : ∀ t, (∀ X Y, H (hammingWeight X) = t → H (hammingWeight Y) = t → f X = f Y) ∨
      (∃ k, ∀ X : Fin n → Bool, H (hammingWeight X) = t → hammingWeight X = k))
    (positive : 0 < M) (limit : M ≤ 2^r) :
    NegationComputes (compressedHeightGateBudget n M g) r f := by
  let A := bandGateBudget n 0 (g+1)
  obtain ⟨C,fit,nots,correct⟩ := negation_compiles_of_score_thresholds (a := A)
    S scoreParity scoreRange positive limit (fun t ht _ =>
      monotone_score_threshold source H heightMono S scoreMono scoreParity scoreChoice ht (fibers t))
  have bound : (M-1)*A+M*A+4*(M-1)+2*M ≤ compressedHeightGateBudget n M g := by
    have count : (M-1)*A+M*A ≤ (2*M)*A := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right A (by omega)
    calc
      _ ≤ (2*M)*A+6*M := by omega
      _ = _ := by unfold A compressedHeightGateBudget bandGateBudget; ring
  exact ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans bound⟩,nots,correct⟩

theorem negation_compiles_parityScore (source : Cb (Fin n) g f) (H : ℕ → ℕ)
    (heightMono : Monotone H) (scoreMono : Monotone (parityScore f H))
    (scoreParity : ∀ X, parityScore f H X % 2 = (f X).toNat)
    (scoreRange : ∀ X, parityScore f H X < 2*M)
    (fibers : ∀ t, (∀ X Y, H (hammingWeight X) = t → H (hammingWeight Y) = t → f X = f Y) ∨
      (∃ k, ∀ X : Fin n → Bool, H (hammingWeight X) = t → hammingWeight X = k))
    (positive : 0 < M) (limit : M ≤ 2^r) :
    NegationComputes (compressedHeightGateBudget n M g) r f := by
  apply negation_compiles_compressed_height source H heightMono (parityScore f H)
    scoreMono scoreParity scoreRange _ fibers positive limit
  intro X
  by_cases equal : H (hammingWeight X) % 2 = (f X).toNat
  · exact Or.inl (by simp [parityScore,equal])
  · exact Or.inr (by simp [parityScore,equal])

end PEqualNP.ResolutionCover.SliceComparator
