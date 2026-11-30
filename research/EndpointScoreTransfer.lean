import SampleEndpointDeficit
import EndpointRankCompiler
import PointwiseScoreTransfer

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n : ℕ} {I : Type*} [Fintype I]

def voteRankSpan (F : (Fin n → Bool) → Bool) (R : (Fin n → Bool) → ℕ)
    (lo hi : Fin n → Bool) : ℕ := (R hi+(F hi).toNat)-(R lo+(F lo).toNat)

noncomputable def expectedVoteRankSpan
    (F : I → (Fin n → Bool) → Bool) (R : I → (Fin n → Bool) → ℕ)
    (mass : I → ℝ) (lo hi : Fin n → Bool) : ℝ :=
  ∑ i, mass i*(voteRankSpan (F i) (R i) lo hi : ℝ)

noncomputable def endpointSamplingMargin (D K : ℕ) (ε σ : ℝ) : ℝ :=
  ((D : ℝ)*(1-2*ε)-σ)/(4*((D : ℝ)+(K : ℝ)))

theorem endpointSamplingMargin_spec {D K : ℕ} {ε σ : ℝ}
    (KPos : 0 < K) (εNonneg : 0 ≤ ε) (σNonneg : 0 ≤ σ)
    (gap : σ < (D : ℝ)*(1-2*ε)) :
    let δ := endpointSamplingMargin D K ε σ
    0 < δ ∧ δ ≤ 1/2 ∧ (0 ≤ ε+δ ∧ ε+δ < 1/2) ∧
      σ+2*(K : ℝ)*δ < (D : ℝ)*(1-2*(ε+δ)) := by
  let δ := endpointSamplingMargin D K ε σ
  have KReal : 0 < (K : ℝ) := by exact_mod_cast KPos
  have positive : 0 < (D : ℝ)+(K : ℝ) := by positivity
  have δPos : 0 < δ := div_pos (sub_pos.mpr gap) (by positivity)
  have identity : 4*((D : ℝ)+(K : ℝ))*δ = (D : ℝ)*(1-2*ε)-σ := by
    unfold δ endpointSamplingMargin
    field_simp
  have carried : σ+2*(K : ℝ)*δ < (D : ℝ)*(1-2*(ε+δ)) := by nlinarith
  have belowHalf : ε+δ < 1/2 := by
    by_contra! high
    have notPos := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg D)
      (show 1-2*(ε+δ) ≤ 0 by linarith)
    have nonneg := mul_nonneg (by positivity : 0 ≤ 2*(K : ℝ)) δPos.le
    linarith
  exact ⟨δPos,by linarith,⟨by linarith,belowHalf⟩,carried⟩

theorem voteRank_mono_of_guards {a : ℕ} (F : (Fin n → Bool) → Bool) (R : (Fin n → Bool) → ℕ)
    (guards : ∀ j, MonotoneComputes a (rankGuard R F j)) :
    Monotone (fun X => R X+(F X).toNat) := by
  intro X Y order
  by_contra! falls
  let j := R Y+(F Y).toNat
  have before : rankGuard R F j X = true := by
    rw [rankGuard_eq_threshold_with_bit]
    exact decide_eq_true (by change j+1 ≤ R X+(F X).toNat; omega)
  have after := Bool.le_iff_imp.mp ((guards j).monotone order) before
  rw [rankGuard_eq_threshold_with_bit] at after
  simp [rankThreshold,j] at after

/-- An endpoint span of the expected rank plus vote can be smaller than
the worst-case span implied by the number of NOT gates. Sample both that
span and the promised error using the same fixed list. -/
theorem bounded_score_completion_of_endpoint_span {D K a : ℕ}
    (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → Prop)
    (F : I → (Fin n → Bool) → Bool) (R : I → (Fin n → Bool) → ℕ)
    (KPos : 0 < K) (bounded : ∀ i X, R i X < K)
    (thresholds : ∀ i k, MonotoneComputes a (rankThreshold (R i) k))
    (guards : ∀ i k, MonotoneComputes a (rankGuard (R i) (F i) k))
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1) (ε : ℝ)
    (error : ∀ X, P X → (∑ i, if F i X = f X then 0 else mass i) ≤ ε) (εNonneg : 0 ≤ ε)
    (lo hi : Fin n → Bool) (anchors : ∀ X, P X → lo ≤ X ∧ X ≤ hi)
    (loOn : P lo) (loTrue : f lo = true)
    (gap : expectedVoteRankSpan F R mass lo hi < (D : ℝ)*(1-2*ε))
    (L : ℕ) (room : (n : ℝ)+1 <
      (L : ℝ)*(endpointSamplingMargin D K ε (expectedVoteRankSpan F R mass lo hi))^2/4) :
    ∃ f' : (Fin n → Bool) → Bool, (∀ X, P X → f' X = f X) ∧
      ∃ S : (Fin n → Bool) → ℕ, Monotone S ∧ (∀ X, S X ≤ 2*D) ∧
        (∀ X, S X % 2 = (f' X).toNat) ∧
        ∀ k, MonotoneComputes (empiricalRankFromGuardsBudget L K a) (fun X => decide (k ≤ S X)) := by
  let σ := expectedVoteRankSpan F R mass lo hi
  let δ := endpointSamplingMargin D K ε σ
  let Z (i : I) := (voteRankSpan (F i) (R i) lo hi : ℝ)/(K : ℝ)
  have σNonneg : 0 ≤ σ := by
    unfold σ expectedVoteRankSpan
    exact Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (Nat.cast_nonneg _)
  obtain ⟨δPos,δSmall,range,spanGap⟩ := endpointSamplingMargin_spec KPos εNonneg σNonneg gap
  have kReal : 0 < (K : ℝ) := by exact_mod_cast KPos
  have normalized (i : I) : 0 ≤ Z i ∧ Z i ≤ 1 := by
    refine ⟨by dsimp [Z]; positivity,(div_le_one₀ kReal).mpr ?_⟩
    have cap := bounded i hi
    have out : (F i hi).toNat ≤ 1 := by cases F i hi <;> decide
    exact_mod_cast (show voteRankSpan (F i) (R i) lo hi ≤ K by unfold voteRankSpan; omega)
  have average : (∑ i, mass i*Z i) = σ/(K : ℝ) := by
    unfold Z σ expectedVoteRankSpan
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
  obtain ⟨sample,accuracy,floorBound,test⟩ :=
    exists_samples_with_statistic f F P Z normalized mass nonneg total ε δ δPos δSmall
      ⟨range.1,by linarith [range.2]⟩ error L room
  let e := ⌊(L : ℝ)*(ε+δ)⌋₊
  have LPos : 0 < L := by
    by_contra! zero
    have noSamples : L = 0 := by omega
    simp [noSamples] at room
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have lReal : 0 < (L : ℝ) := by exact_mod_cast LPos
  have countRoomReal : 2*(e : ℝ) < (L : ℝ) := by
    have round := mul_lt_mul_of_pos_left range.2 lReal
    change (e : ℝ) ≤ (L : ℝ)*(ε+δ) at floorBound
    linarith
  have countRoom : 2*e < L := by exact_mod_cast countRoomReal
  have width : ((L-2*e : ℕ) : ℝ) = (L : ℝ)-2*(e : ℝ) := by
    rw [Nat.cast_sub countRoom.le]
    push_cast
    rfl
  have actualSpan : (∑ j : Fin L, (voteRankSpan (F (sample j)) (R (sample j)) lo hi : ℝ)) <
      (D : ℝ)*((L-2*e : ℕ) : ℝ) := by
    rw [average] at test
    change (∑ j : Fin L, (voteRankSpan (F (sample j)) (R (sample j)) lo hi : ℝ)/(K : ℝ)) < _ at test
    rw [← Finset.sum_div] at test
    have unscaled := (div_lt_iff₀ kReal).mp test
    have relax : (L : ℝ)*(σ+2*(K : ℝ)*δ) < (L : ℝ)*((D : ℝ)*(1-2*(ε+δ))) :=
      mul_lt_mul_of_pos_left spanGap lReal
    have count : (D : ℝ)*((L : ℝ)*(1-2*(ε+δ))) ≤ (D : ℝ)*((L : ℝ)-2*(e : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith [floorBound]) (Nat.cast_nonneg D)
    have cancel : (L : ℝ)*(σ/(K : ℝ)+2*δ)*(K : ℝ) = (L : ℝ)*(σ+2*(K : ℝ)*δ) := by
      field_simp
    rw [cancel] at unscaled
    rw [width]
    apply unscaled.trans (relax.trans_le ?_)
    convert count using 1
    ring
  let G (j : Fin L) := F (sample j)
  let Q (j : Fin L) := R (sample j)
  have each (j : Fin L) : Q j lo+(G j lo).toNat ≤ Q j hi+(G j hi).toNat :=
    voteRank_mono_of_guards _ _ (guards (sample j)) (anchors lo loOn).2
  have aggregate : empiricalVoteRankSum G Q lo ≤ empiricalVoteRankSum G Q hi :=
    Finset.sum_le_sum fun j _ => each j
  have sumSpan : ((empiricalVoteRankSum G Q hi - empiricalVoteRankSum G Q lo : ℕ) : ℝ) =
      ∑ j : Fin L, (voteRankSpan (F (sample j)) (R (sample j)) lo hi : ℝ) := by
    rw [Nat.cast_sub aggregate]
    unfold empiricalVoteRankSum
    simp only [Nat.cast_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    symm
    exact Nat.cast_sub (each j)
  have span : empiricalVoteRankSum G Q hi-empiricalVoteRankSum G Q lo < D*(L-2*e) := by
    rw [← sumSpan] at actualSpan
    exact_mod_cast actualSpan
  exact empirical_endpoint_completion_score_of_promised_anchors P G Q
    (fun j => bounded (sample j)) (fun j => thresholds (sample j)) (fun j => guards (sample j))
    accuracy (Nat.sub_pos_of_lt countRoom) anchors loOn loTrue span

end PEqualNP.ResolutionCover.SliceComparator
