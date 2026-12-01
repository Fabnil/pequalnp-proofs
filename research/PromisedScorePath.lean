import PromisedDropChain

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n d len v M : ℕ}
variable {P : (Fin n → Bool) → Prop} {f : (Fin n → Bool) → Bool}
variable {X Y : Fin n → Bool}

/-- A score increases by one when the prescribed Boolean value changes. -/
def promisedScoreStep (f : (Fin n → Bool) → Bool) (X Y : Fin n → Bool) (v : ℕ) : ℕ :=
  if f X = f Y then v else v+1

/-- A path of prescribed inputs certifies a parity score at its endpoint.
The initial score can be the bit or a score inside the shifted weight limit. -/
inductive PromisedScorePath (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (d : ℕ) : ℕ → (Fin n → Bool) → ℕ → Prop where
  | atBit {X : Fin n → Bool} (legal : P X) : PromisedScorePath P f d 0 X (f X).toNat
  | atWeight {X : Fin n → Bool} {v : ℕ} (legal : P X) (room : v+d ≤ hammingWeight X) (parity : v%2=(f X).toNat) :
      PromisedScorePath P f d 0 X v
  | next {len : ℕ} {X Y : Fin n → Bool} {v : ℕ} (prior : PromisedScorePath P f d len X v)
      (ordered : X ≤ Y) (distinct : X ≠ Y) (legal : P Y) :
      PromisedScorePath P f d (len+1) Y (promisedScoreStep f X Y v)

namespace PromisedScorePath

theorem legal (path : PromisedScorePath P f d len X v) : P X := by
  cases path with
  | atBit legal => exact legal
  | atWeight legal _ _ => exact legal
  | next _ _ _ legal => exact legal

theorem length_le_weight (path : PromisedScorePath P f d len X v) : len ≤ hammingWeight X := by
  induction path with
  | atBit => exact Nat.zero_le _
  | atWeight => exact Nat.zero_le _
  | next _ ordered distinct _ ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (hammingWeight_lt_of_le_ne ordered distinct))

theorem parity (path : PromisedScorePath P f d len X v) : v%2=(f X).toNat := by
  induction path with
  | @atBit X _ => cases f X <;> decide
  | atWeight _ _ parity => exact parity
  | @next len X Y v _ _ _ _ ih =>
    cases old : f X <;> cases new : f Y <;>
      simp [promisedScoreStep,old,new] at ih ⊢ <;> omega

theorem extend (path : PromisedScorePath P f d len X v) (ordered : X ≤ Y) (legalY : P Y) :
    ∃ k, PromisedScorePath P f d k Y (promisedScoreStep f X Y v) := by
  classical
  by_cases eq : X=Y
  · subst Y
    exact ⟨len,by simpa [promisedScoreStep] using path⟩
  · exact ⟨len+1,path.next ordered eq legalY⟩

theorem weight_upper (path : PromisedScorePath P f d len X v) : v ≤ hammingWeight X+1 := by
  induction path with
  | @atBit X _ => cases f X <;> simp
  | atWeight _ room _ => omega
  | @next len X Y v _ ordered distinct _ ih =>
    have grows := hammingWeight_lt_of_le_ne ordered distinct
    unfold promisedScoreStep
    split <;> omega

/-- Each path either stays under the shifted weight ceiling or supplies
one certified drop per pair of score units. -/
theorem weight_or_drops (path : PromisedScorePath P f d len X v) :
    v+d ≤ hammingWeight X ∨ Nonempty (PromisedDrops P f (v/2) X) := by
  induction path with
  | @atBit X _ =>
    right
    have zero : (f X).toNat/2 = 0 := by cases f X <;> decide
    rw [zero]
    exact ⟨PromisedDrops.empty P f X⟩
  | atWeight _ room _ => exact Or.inl room
  | @next len X Y v prior ordered distinct legalY ih =>
    rcases ih with height | found
    · left
      have grows := hammingWeight_lt_of_le_ne ordered distinct
      unfold promisedScoreStep
      split <;> omega
    · obtain ⟨D⟩ := found
      right
      have oldParity := prior.parity
      cases old : f X <;> cases new : f Y
      · simpa only [promisedScoreStep,old,new,ite_true] using
          (⟨D.weaken ordered⟩ : Nonempty (PromisedDrops P f (v/2) Y))
      · have same : (v+1)/2 = v/2 := by simp [old] at oldParity; omega
        simpa only [promisedScoreStep,old,new,Bool.false_eq_true,ite_false,same] using
          (⟨D.weaken ordered⟩ : Nonempty (PromisedDrops P f (v/2) Y))
      · have next : (v+1)/2 = v/2+1 := by simp [old] at oldParity; omega
        simpa only [promisedScoreStep,old,new,Bool.true_eq_false,ite_false,next] using
          (⟨D.append prior.legal legalY ordered old new⟩ : Nonempty (PromisedDrops P f (v/2+1) Y))
      · simpa only [promisedScoreStep,old,new,ite_true] using
          (⟨D.weaken ordered⟩ : Nonempty (PromisedDrops P f (v/2) Y))

theorem capacity (path : PromisedScorePath P f d len X v) (shape : n ≤ 2*M-1+d)
    (drops : ∀ q, Nonempty (PromisedDrops P f q (fun _ => true)) → q<M) :
    v ≤ 2*M-1 := by
  rcases path.weight_or_drops with height | found
  · have room : hammingWeight X ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
    omega
  · obtain ⟨D⟩ := found
    have room := drops (v/2) ⟨D.weaken (fun _ => Bool.le_true _)⟩
    omega

end PromisedScorePath
end PEqualNP.ResolutionCover.SliceComparator
