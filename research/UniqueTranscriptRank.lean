import Mathlib.LinearAlgebra.Matrix.Rank

namespace UniqueTranscriptRank

open scoped BigOperators

/-- If two local checks share at most one accepting transcript, their
acceptance matrix has rank at most the number of transcripts. -/
theorem rank_le_of_unique_transcript
    {A B T K : Type*} [Fintype A] [Fintype B] [Fintype T] [Field K]
    (left : A → T → Prop) (right : T → B → Prop)
    [∀ a t, Decidable (left a t)] [∀ t b, Decidable (right t b)]
    (unique : ∀ a b t u, left a t ∧ right t b → left a u ∧ right u b → t = u) :
    (Matrix.of fun a b => if ∃ t, left a t ∧ right t b then (1 : K) else 0).rank ≤
      Fintype.card T := by
  classical
  let L : Matrix A T K := Matrix.of fun a t => if left a t then 1 else 0
  let R : Matrix T B K := Matrix.of fun t b => if right t b then 1 else 0
  have factor : (Matrix.of fun a b => if ∃ t, left a t ∧ right t b then (1 : K) else 0) =
      L * R := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply, L, R]
    split_ifs with existsTranscript
    · obtain ⟨t, leftT, rightT⟩ := existsTranscript
      rw [Finset.sum_eq_single t]
      · simp [leftT, rightT]
      · intro u _ different
        by_cases leftU : left a u <;> by_cases rightU : right u b
        · exact (different (unique a b u t ⟨leftU, rightU⟩ ⟨leftT, rightT⟩)).elim
        all_goals simp [leftU, rightU]
      · simp
    · symm
      apply Finset.sum_eq_zero
      intro t _
      by_cases leftT : left a t <;> by_cases rightT : right t b
      · exact (existsTranscript ⟨t, leftT, rightT⟩).elim
      all_goals simp [leftT, rightT]
  rw [factor]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

end UniqueTranscriptRank
