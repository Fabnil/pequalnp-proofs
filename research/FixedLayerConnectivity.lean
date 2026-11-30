import SliceComparatorInversion

namespace PEqualNP.ResolutionCover.SliceComparator

variable {α β : Type*} [DecidableEq α]

/-- Two sets of the same size in a fixed interval are connected by swaps.
Each swap passes through their one-element enlargement in the same interval. -/
private theorem fixed_finset_same_layer_constant (R : Finset α → β) {A B : Finset α} {k : ℕ}
    (agree : ∀ S T, A ⊆ S → S ⊆ T → T ⊆ B → S.card = k → T.card = k+1 → R S = R T)
    {S T : Finset α} (insideS : A ⊆ S ∧ S ⊆ B) (sizeS : S.card = k)
    (insideT : A ⊆ T ∧ T ⊆ B) (sizeT : T.card = k) : R S = R T := by
  have walk (d : ℕ) : ∀ X : Finset α, (X \ T).card = d → A ⊆ X → X ⊆ B →
      X.card = k → R X = R T := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro X measure start finish size
      by_cases same : X ⊆ T
      · have equal : X = T := Finset.eq_of_subset_of_card_le same (by omega)
        rw [equal]
      · obtain ⟨x,inX,outT⟩ := Finset.not_subset.mp same
        have reverse : ¬ T ⊆ X := by
          intro sub
          have equal : T = X := Finset.eq_of_subset_of_card_le sub (by omega)
          exact same (by rw [← equal])
        obtain ⟨y,inT,outX⟩ := Finset.not_subset.mp reverse
        let U := insert y X
        let Y := U.erase x
        have xInU : x ∈ U := Finset.mem_insert_of_mem inX
        have xOutA : x ∉ A := fun own => outT (insideT.1 own)
        have grows : X ⊆ U := fun _ mem => Finset.mem_insert_of_mem mem
        have shrinks : Y ⊆ U := Finset.erase_subset _ _
        have finishU : U ⊆ B := Finset.insert_subset (insideT.2 inT) finish
        have startY : A ⊆ Y := by
          intro v fixed
          exact Finset.mem_erase.mpr
            ⟨fun equal => xOutA (equal ▸ fixed), grows (start fixed)⟩
        have sizeU : U.card = k+1 := by rw [Finset.card_insert_of_notMem outX,size]
        have sizeY : Y.card = k := by rw [Finset.card_erase_of_mem xInU,sizeU]; omega
        have smaller : Y \ T ⊂ X \ T := by
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro v used
            obtain ⟨inY,notInT⟩ := Finset.mem_sdiff.mp used
            have inU := shrinks inY
            rcases Finset.mem_insert.mp inU with equal | inX
            · exact (notInT (by simpa [equal] using inT)).elim
            · exact Finset.mem_sdiff.mpr ⟨inX,notInT⟩
          · intro equal
            have member : x ∈ Y \ T := by
              rw [equal]
              exact Finset.mem_sdiff.mpr ⟨inX,outT⟩
            exact (Finset.notMem_erase x U) (Finset.mem_sdiff.mp member).1
        have progress : (Y \ T).card < d := (Finset.card_lt_card smaller).trans_eq measure
        calc
          _ = R U := agree X U start grows finishU size sizeU
          _ = R Y := (agree Y U startY shrinks finishU sizeY sizeU).symm
          _ = _ := ih _ progress Y rfl startY (shrinks.trans finishU) sizeY
  exact walk _ S rfl insideS.1 insideS.2 sizeS

/-- Equality on all incidence edges between adjacent levels of a Finset
interval forces one common value on the two levels. -/
theorem fixed_finset_adjacent_layers_constant (R : Finset α → β) {A B : Finset α} {k : ℕ}
    (capacity : A.card ≤ k)
    (agree : ∀ S T, A ⊆ S → S ⊆ T → T ⊆ B → S.card = k → T.card = k+1 → R S = R T)
    {S T : Finset α} (insideS : A ⊆ S ∧ S ⊆ B) (sizeS : S.card = k ∨ S.card = k+1)
    (insideT : A ⊆ T ∧ T ⊆ B) (sizeT : T.card = k ∨ T.card = k+1) :
    R S = R T := by
  have lower (X : Finset α) (inside : A ⊆ X ∧ X ⊆ B) (size : X.card = k ∨ X.card = k+1) :
      ∃ Y, A ⊆ Y ∧ Y ⊆ B ∧ Y.card = k ∧ R X = R Y := by
    rcases size with atLower | atUpper
    · exact ⟨X,inside.1,inside.2,atLower,rfl⟩
    · have notBelow : ¬ X ⊆ A := by
        intro sub
        have bound := Finset.card_le_card sub
        omega
      obtain ⟨x,mem,free⟩ := Finset.not_subset.mp notBelow
      let Y := X.erase x
      have sub : Y ⊆ X := Finset.erase_subset _ _
      have keep : A ⊆ Y := by
        intro v fixed
        exact Finset.mem_erase.mpr ⟨fun eq => free (eq ▸ fixed),inside.1 fixed⟩
      have cardY : Y.card = k := by rw [Finset.card_erase_of_mem mem,atUpper]; omega
      exact ⟨Y,keep,sub.trans inside.2,cardY,(agree Y X keep sub inside.2 cardY atUpper).symm⟩
  obtain ⟨S',lowS,hiS,cardS,equalS⟩ := lower S insideS sizeS
  obtain ⟨T',lowT,hiT,cardT,equalT⟩ := lower T insideT sizeT
  exact equalS.trans
    ((fixed_finset_same_layer_constant R agree ⟨lowS,hiS⟩ cardS ⟨lowT,hiT⟩ cardT).trans equalT.symm)

/-- Fixing coordinates to zero or one defines a Boolean interval. If a
function agrees along its adjacent-layer edges, it is constant on both layers. -/
theorem fixed_cube_adjacent_layers_constant {n : ℕ} (R : (Fin n → Bool) → β)
    {A B : Fin n → Bool} {k : ℕ} (capacity : hammingWeight A ≤ k)
    (agree : ∀ X Y, A ≤ X → X ≤ Y → Y ≤ B →
      hammingWeight X = k → hammingWeight Y = k+1 → R X = R Y)
    {X Y : Fin n → Bool} (insideX : A ≤ X ∧ X ≤ B)
    (weightX : hammingWeight X = k ∨ hammingWeight X = k+1)
    (insideY : A ≤ Y ∧ Y ≤ B) (weightY : hammingWeight Y = k ∨ hammingWeight Y = k+1) :
    R X = R Y := by
  let support (v : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i => v i = true)
  let word (S : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ S)
  have readBack (v : Fin n → Bool) : word (support v) = v := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [word,support]
  have writeBack (S : Finset (Fin n)) : support (word S) = S := by
    ext i
    simp [word,support]
  have order (u v : Fin n → Bool) : support u ⊆ support v ↔ u ≤ v := by
    constructor
    · intro sub i
      apply Bool.le_iff_imp.mpr
      intro yes
      have mem := sub (show i ∈ support u by simp [support,yes])
      simpa [support] using mem
    · intro ordered i mem
      simp only [support,Finset.mem_filter,Finset.mem_univ,true_and] at mem ⊢
      exact Bool.le_iff_imp.mp (ordered i) mem
  have edge (S T : Finset (Fin n)) (lower : support A ⊆ S) (middle : S ⊆ T)
      (upper : T ⊆ support B) (sizeS : S.card = k) (sizeT : T.card = k+1) :
      R (word S) = R (word T) := by
    apply agree
    · exact (order A (word S)).mp (by simpa only [writeBack] using lower)
    · exact (order (word S) (word T)).mp (by simpa only [writeBack] using middle)
    · exact (order (word T) B).mp (by simpa only [writeBack] using upper)
    · change (support (word S)).card = k
      rwa [writeBack]
    · change (support (word T)).card = k+1
      rwa [writeBack]
  have same := fixed_finset_adjacent_layers_constant (fun S => R (word S))
    (A := support A) (B := support B) capacity edge
    (S := support X) (T := support Y)
    ⟨(order A X).mpr insideX.1,(order X B).mpr insideX.2⟩ weightX
    ⟨(order A Y).mpr insideY.1,(order Y B).mpr insideY.2⟩ weightY
  simpa only [readBack] using same

end PEqualNP.ResolutionCover.SliceComparator
