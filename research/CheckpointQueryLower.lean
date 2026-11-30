import PromiseCriticalPair

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

variable {m p : ℕ}

abbrev CheckpointCell (m : ℕ) := Bool × ((Fin m → Bool) × (Fin m → Bool))

/-- The false side queries the positive verifier and the true side queries the negative verifier. -/
def checkpointReply (V W : PairVerifier m) (q : CheckpointCell m) : Bool :=
  if q.1 then W q.2.1 q.2.2 else V q.2.1 q.2.2

/-- The output is correct for every disjoint pair consistent with the recorded rejections. -/
def ValidForRejectingTranscript (Q : Finset (CheckpointCell m))
    (f : (Fin (6*m+p) → Bool) → Bool) : Prop :=
  ∀ V W : PairVerifier m, DisjointWitnesses V W →
    (∀ q ∈ Q, checkpointReply V W q = false) → CheckpointCompletion p V W f

private def singletonVerifier (entry : (Fin m → Bool) × (Fin m → Bool)) : PairVerifier m :=
  fun z w => decide ((z,w) = entry)

private def flippedPositive (q : CheckpointCell m) : PairVerifier m :=
  if q.1 then fun _ _ => false else singletonVerifier q.2

private def flippedNegative (q : CheckpointCell m) : PairVerifier m :=
  if q.1 then singletonVerifier q.2 else fun _ _ => false

private theorem flipped_reply (cell q : CheckpointCell m) :
    checkpointReply (flippedPositive cell) (flippedNegative cell) q = decide (q = cell) := by
  obtain ⟨target,entry⟩ := cell
  obtain ⟨side,query⟩ := q
  cases target <;> cases side <;> apply Bool.eq_iff_iff.mpr <;>
    simp [checkpointReply,flippedPositive,flippedNegative,singletonVerifier]

private theorem flipped_disjoint (cell : CheckpointCell m) :
    DisjointWitnesses (flippedPositive cell) (flippedNegative cell) := by
  obtain ⟨side,entry⟩ := cell
  cases side
  · intro z u w _
    rfl
  · intro z u w accepted
    simp [flippedPositive] at accepted

private theorem completion_eq_of_disjoint {V W : PairVerifier m} {f : (Fin (6*m+p) → Bool) → Bool}
    (disjoint : DisjointWitnesses V W) (valid : CheckpointCompletion p V W f) :
    f = pairParity p V W := by
  funext X
  apply valid X
  right
  rintro ⟨⟨u,positive⟩,⟨w,negative⟩⟩
  exact Bool.noConfusion (negative.symm.trans (disjoint (decodeData X) u w positive))

private theorem lower_onParity (p : ℕ) (V W : PairVerifier m) (positive : 0 < m)
    (z u : Fin m → Bool) : OnParity (pairParity p V W) (lowerWord p z u) ↔ V z u = true := by
  simp [onParity_pairParity_iff,show 2*m ≠ 4*m by omega]

private theorem upper_onParity (p : ℕ) (V W : PairVerifier m) (positive : 0 < m)
    (z w : Fin m → Bool) : OnParity (pairParity p V W) (upperWord p z w) ↔ W z w = true := by
  simp [onParity_pairParity_iff,show 4*m ≠ 2*m by omega]

private theorem one_flip_changes (p : ℕ) (positive : 0 < m) (cell : CheckpointCell m) :
    pairParity p (flippedPositive cell) (flippedNegative cell) ≠
      pairParity p (fun _ _ => false) (fun _ _ => false) := by
  intro same
  rcases cell with ⟨side,z,w⟩
  cases side
  · have hit : OnParity (pairParity p (flippedPositive (false,z,w)) (flippedNegative (false,z,w)))
        (lowerWord p z w) :=
      (lower_onParity p _ _ positive z w).mpr (by simp [flippedPositive,singletonVerifier])
    rw [same] at hit
    cases (lower_onParity p _ _ positive z w).mp hit
  · have hit : OnParity (pairParity p (flippedPositive (true,z,w)) (flippedNegative (true,z,w)))
        (upperWord p z w) :=
      (upper_onParity p _ _ positive z w).mpr (by simp [flippedNegative,singletonVerifier])
    rw [same] at hit
    cases (upper_onParity p _ _ positive z w).mp hit

/-- Any cell left unqueried permits a single-entry change that provably changes the required answer. -/
theorem checkpoint_queries_complete {Q : Finset (CheckpointCell m)} {f : (Fin (6*m+p) → Bool) → Bool}
    (positive : 0 < m) (valid : ValidForRejectingTranscript Q f) : ∀ cell, cell ∈ Q := by
  classical
  have empty : f = pairParity p (fun _ _ => false) (fun _ _ => false) := by
    have disjoint : DisjointWitnesses (fun _ _ => false : PairVerifier m) (fun _ _ => false) := by
      intro z u w _
      rfl
    apply completion_eq_of_disjoint disjoint
    exact valid _ _ disjoint (fun q _ => by simp [checkpointReply])
  intro cell
  by_contra missing
  have replies : ∀ q ∈ Q, checkpointReply (flippedPositive cell) (flippedNegative cell) q = false := by
    intro q present
    have different : q ≠ cell := fun same => missing (same ▸ present)
    simp [flipped_reply,different]
  have disjoint := flipped_disjoint cell
  have changed := completion_eq_of_disjoint disjoint (valid _ _ disjoint replies)
  exact one_flip_changes p positive cell (changed.symm.trans empty)

theorem checkpoint_query_card {Q : Finset (CheckpointCell m)} {f : (Fin (6*m+p) → Bool) → Bool}
    (positive : 0 < m) (valid : ValidForRejectingTranscript Q f) : Q.card = 2*2^(2*m) := by
  classical
  have all : Q = Finset.univ := Finset.eq_univ_of_forall (checkpoint_queries_complete positive valid)
  rw [all,Finset.card_univ]
  simp only [CheckpointCell,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
  rw [show 2*m = m+m by omega,pow_add]

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
