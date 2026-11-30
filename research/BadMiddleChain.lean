import CheckpointWitnessChain

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

private abbrev CubeWord (m p : ℕ) := Fin (6*m+p) → Bool

variable {m p M : ℕ} {V W : PairVerifier m}

/-- Both rails of one data bit are fixed to the same value. -/
def FixedDataPair (i : Fin m) (b : Bool) (X : CubeWord m p) : Prop :=
  X (dataPort i 0) = b ∧ X (dataPort i 1) = b

private def pairPorts (p : ℕ) (i : Fin m) : Finset (Fin (6*m+p)) :=
  {dataPort i 0,dataPort i 1}

private theorem dataPort_inj {i j : Fin m} {a b : Fin 2}
    (same : dataPort (p:=p) i a = dataPort j b) : (i,a) = (j,b) := by
  exact Sum.inl.inj ((layoutIndex m p).injective same)

private theorem pairPorts_mem {i : Fin m} {k : Fin (6*m+p)} :
    k ∈ pairPorts p i ↔ ∃ b : Fin 2, k = dataPort i b := by
  simp only [pairPorts,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rintro ⟨b,rfl⟩
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem dataPort_mem_pairPorts (i : Fin m) (b : Fin 2) :
    dataPort (p:=p) i b ∈ pairPorts p i :=
  pairPorts_mem.mpr ⟨b,rfl⟩

private theorem pairPorts_card (p : ℕ) (i : Fin m) : (pairPorts p i).card = 2 := by
  have railsSeparate : dataPort (p:=p) i 0 ≠ dataPort i 1 := by
    intro same
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (dataPort_inj same))
  simp [pairPorts,railsSeparate]

def fixedPairLower (i : Fin m) (b : Bool) : CubeWord m p :=
  fun k => decide (b = true ∧ k ∈ pairPorts p i)

def fixedPairUpper (i : Fin m) (b : Bool) : CubeWord m p :=
  fun k => decide (b = true ∨ k ∉ pairPorts p i)

theorem fixedDataPair_iff_interval (i : Fin m) (b : Bool) (X : CubeWord m p) :
    FixedDataPair i b X ↔ fixedPairLower i b ≤ X ∧ X ≤ fixedPairUpper i b := by
  constructor
  · intro fixed
    have atPort (j : Fin 2) : X (dataPort i j) = b := by
      fin_cases j
      · exact fixed.1
      · exact fixed.2
    have selected (k : Fin (6*m+p)) (member : k ∈ pairPorts p i) : X k = b := by
      obtain ⟨j,rfl⟩ := pairPorts_mem.mp member
      exact atPort j
    constructor
    · intro k
      apply Bool.le_iff_imp.mpr
      intro bit
      obtain ⟨on,member⟩ := of_decide_eq_true bit
      exact (selected k member).trans on
    · intro k
      apply Bool.le_iff_imp.mpr
      intro bit
      apply decide_eq_true
      by_cases member : k ∈ pairPorts p i
      · exact Or.inl ((selected k member).symm.trans bit)
      · exact Or.inr member
  · rintro ⟨lower,upper⟩
    have read (j : Fin 2) : X (dataPort i j) = b := by
      have member := dataPort_mem_pairPorts (p:=p) i j
      cases state : b
      · apply Bool.eq_false_of_not_eq_true
        intro bit
        have yes := (Bool.le_iff_imp.mp (upper (dataPort i j))) bit
        simp [fixedPairUpper,state,member] at yes
      · apply (Bool.le_iff_imp.mp (lower (dataPort i j)))
        simp [fixedPairLower,state,member]
    exact ⟨read 0,read 1⟩

theorem FixedDataPair.not_oneHot {i : Fin m} {b : Bool} {X : CubeWord m p}
    (fixed : FixedDataPair i b X) : ¬ oneHotAt dataPort X := by
  intro hot
  have opposite := hot i
  rw [fixed.1,fixed.2] at opposite
  cases b <;> cases opposite

theorem fixedPairLower_weight (i : Fin m) (b : Bool) :
    hammingWeight (fixedPairLower (p:=p) i b) = if b then 2 else 0 := by
  cases b
  · simp [fixedPairLower,hammingWeight]
  · have support : (Finset.univ : Finset (Fin (6*m+p))).filter
        (fun k => fixedPairLower (p:=p) i true k = true) = pairPorts p i := by
      ext k
      simp [fixedPairLower]
    simp [hammingWeight,support,pairPorts_card]

theorem fixedPairUpper_weight (i : Fin m) (b : Bool) :
    hammingWeight (fixedPairUpper (p:=p) i b) = if b then 6*m+p else 6*m+p-2 := by
  cases b
  · have support : (Finset.univ : Finset (Fin (6*m+p))).filter
        (fun k => fixedPairUpper (p:=p) i false k = true) = (pairPorts p i)ᶜ := by
      ext k
      simp [fixedPairUpper]
    change hammingWeight (fixedPairUpper (p:=p) i false) = 6*m+p-2
    unfold hammingWeight
    rw [support,Finset.card_compl,pairPorts_card,Fintype.card_fin]
  · simp [fixedPairUpper,hammingWeight]

structure WeightTrack (n : ℕ) where
  word : ℕ → Fin n → Bool
  grows : Monotone word
  bottom : word 0 = (fun _ => false)
  top : word n = (fun _ => true)
  weight : ∀ w, w ≤ n → hammingWeight (word w) = w

private theorem WeightTrack.exists_through {n : ℕ} {A B : Fin n → Bool}
    (order : A ≤ B) (strict : hammingWeight A < hammingWeight B) :
    ∃ T : WeightTrack n, T.word (hammingWeight A) = A ∧ T.word (hammingWeight B) = B := by
  obtain ⟨Q,mono,bottom,start,finish,top,weight⟩ := full_track_through order strict
  exact ⟨⟨Q,mono,bottom,top,weight⟩,start,finish⟩

private def WeightTrack.splice {n : ℕ} (L R : WeightTrack n)
    (cut : ℕ) (meet : L.word cut = R.word cut) : WeightTrack n where
  word := glueTrack cut L.word R.word
  grows := glueTrack_mono L.grows R.grows meet
  bottom := by simp [glueTrack,L.bottom]
  top := by unfold glueTrack; split <;> first | exact L.top | exact R.top
  weight := by
    intro w room
    unfold glueTrack
    split <;> first | exact L.weight w room | exact R.weight w room

/-- A full increasing chain whose middle points have a non-one-hot data pair. -/
structure BadMiddleTrack (m p : ℕ) extends WeightTrack (6*m+p) where
  bad : ∀ w, 2*m < w → w < 4*m → ¬ oneHotAt dataPort (word w)

private theorem WeightTrack.fixes_zero_through (T : WeightTrack (6*m+p)) (i : Fin m)
    (atUpper : T.word (6*m+p-2) = fixedPairUpper i false)
    (w : ℕ) (before : w ≤ 6*m+p-2) : FixedDataPair i false (T.word w) := by
  apply (fixedDataPair_iff_interval _ _ _).mpr
  constructor
  · intro j
    simp [fixedPairLower]
  · simpa only [atUpper] using T.grows before

private theorem WeightTrack.fixes_one_from (T : WeightTrack (6*m+p)) (i : Fin m)
    (atLower : T.word 2 = fixedPairLower i true)
    (w : ℕ) (after : 2 ≤ w) : FixedDataPair i true (T.word w) := by
  apply (fixedDataPair_iff_interval _ _ _).mpr
  constructor
  · simpa only [atLower] using T.grows after
  · intro j
    simp [fixedPairUpper]

/-- A comparable adjacent middle pair in a fixed 00 or 11 subcube extends
to a full track that remains outside the one-hot data region in the middle. -/
theorem exists_bad_middle_track_through (i : Fin m) (b : Bool)
    {X Y : CubeWord m p} (fixedX : FixedDataPair i b X) (fixedY : FixedDataPair i b Y)
    (order : X ≤ Y) (adjacent : hammingWeight Y = hammingWeight X+1)
    (lower : 2*m < hammingWeight X) (upper : hammingWeight Y < 4*m) :
    ∃ T : BadMiddleTrack m p, T.word (hammingWeight X) = X ∧ T.word (hammingWeight Y) = Y := by
  have strict : hammingWeight X < hammingWeight Y := by omega
  obtain ⟨base,atX,atY⟩ := WeightTrack.exists_through order strict
  cases b
  · have cap : hammingWeight (fixedPairUpper (p:=p) i false) = 6*m+p-2 := by
      simpa using fixedPairUpper_weight (p:=p) i false
    have bankRoom : 4*m ≤ 6*m+p-2 := by omega
    have beforeCap := upper.trans_le bankRoom
    have between := ((fixedDataPair_iff_interval i false Y).mp fixedY).2
    obtain ⟨after,atMeet,atUpper⟩ := WeightTrack.exists_through between (by rwa [cap])
    rw [cap] at atUpper
    let joined := base.splice after (hammingWeight Y) (atY.trans atMeet.symm)
    have joinedUpper : joined.word (6*m+p-2) = fixedPairUpper i false := by
      simpa only [joined,WeightTrack.splice,glueTrack,ite_eq_right (not_le_of_gt beforeCap)] using atUpper
    refine ⟨⟨joined,fun w _ within =>
      (joined.fixes_zero_through i joinedUpper w (by omega)).not_oneHot⟩,?_,?_⟩
    · simpa only [joined,WeightTrack.splice,glueTrack,ite_eq_left strict.le] using atX
    · simpa only [joined,WeightTrack.splice,glueTrack,ite_eq_left le_rfl] using atY
  · have floor : hammingWeight (fixedPairLower (p:=p) i true) = 2 := by
      simpa using fixedPairLower_weight (p:=p) i true
    have afterFloor : 2 < hammingWeight X := by omega
    have between := ((fixedDataPair_iff_interval i true X).mp fixedX).1
    obtain ⟨before,atLower,atMeet⟩ := WeightTrack.exists_through between (by rwa [floor])
    rw [floor] at atLower
    let joined := before.splice base (hammingWeight X) (atMeet.trans atX.symm)
    have joinedLower : joined.word 2 = fixedPairLower i true := by
      simpa only [joined,WeightTrack.splice,glueTrack,ite_eq_left afterFloor.le] using atLower
    refine ⟨⟨joined,fun w within _ =>
      (joined.fixes_one_from i joinedLower w (by omega)).not_oneHot⟩,?_,?_⟩
    · simpa only [joined,WeightTrack.splice,glueTrack,ite_eq_left le_rfl] using atMeet
    · simpa only [joined,WeightTrack.splice,glueTrack,ite_eq_right (not_le_of_gt strict)] using atY

/-- A common reference keeps one pair at 00 and another at 11 throughout
the middle layers. -/
theorem exists_common_bad_middle_track (positive : 0 < m) (i j : Fin m) (different : i ≠ j) :
    ∃ T : BadMiddleTrack m p,
      (∀ w, w ≤ 6*m+p-2 → FixedDataPair i false (T.word w)) ∧
      ∀ w, 2 ≤ w → FixedDataPair j true (T.word w) := by
  have order : fixedPairLower (p:=p) j true ≤ fixedPairUpper i false := by
    intro k
    apply Bool.le_iff_imp.mpr
    intro selected
    have chosen : k ∈ pairPorts p j := (of_decide_eq_true selected).2
    have absent : k ∉ pairPorts p i := by
      intro other
      obtain ⟨a,ha⟩ := pairPorts_mem.mp other
      obtain ⟨b,hb⟩ := pairPorts_mem.mp chosen
      exact different (congrArg Prod.fst (dataPort_inj (ha.symm.trans hb)))
    exact decide_eq_true (Or.inr absent)
  have lb : hammingWeight (fixedPairLower (p:=p) j true) = 2 := by
    simpa using fixedPairLower_weight (p:=p) j true
  have ub : hammingWeight (fixedPairUpper (p:=p) i false) = 6*m+p-2 := by
    simpa using fixedPairUpper_weight (p:=p) i false
  have strict : hammingWeight (fixedPairLower (p:=p) j true) <
      hammingWeight (fixedPairUpper (p:=p) i false) := by rw [lb,ub]; omega
  obtain ⟨track,atLower,atUpper⟩ := WeightTrack.exists_through order strict
  rw [lb] at atLower
  rw [ub] at atUpper
  have fixes00 := track.fixes_zero_through i atUpper
  have fixes11 := track.fixes_one_from j atLower
  exact ⟨⟨track,fun w low _ => (fixes11 w (by omega)).not_oneHot⟩,fixes00,fixes11⟩

private theorem BadMiddleTrack.labels (T : BadMiddleTrack m p) (w : ℕ)
    (room : w ≤ 6*m+p) (low : w ≠ 2*m) (high : w ≠ 4*m) :
    CheckpointPromise p V W (T.word w) ∧ pairParity p V W (T.word w) =
      (if 2*m < w ∧ w < 4*m then decide (w%2=1) else decide (w%2=0)) := by
  have level := T.weight w room
  refine ⟨Or.inl ⟨by rwa [level],by rwa [level]⟩,?_⟩
  by_cases middle : 2*m < w ∧ w < 4*m
  · have fails := T.bad w middle.1 middle.2
    rcases Nat.mod_two_eq_zero_or_one w with even | odd
    · simp [pairParity,twoCheckpointParity,level,low,high,middle,fails,even]
    · simp [pairParity,twoCheckpointParity,level,low,high,middle,fails,odd]
  · simp [pairParity,twoCheckpointParity,level,low,high,middle]

def BadMiddleTrack.pairs (T : BadMiddleTrack m p) (positive : 0 < m)
    (shape : 6*m+p+1 = 2*M) : CheckpointWitnessPairs p V W M :=
  checkpoint_pairs_of_track positive shape T.word T.grows T.bottom T.top T.labels

@[simp] theorem BadMiddleTrack.pairs_left (T : BadMiddleTrack m p) (positive : 0 < m)
    (shape : 6*m+p+1 = 2*M) (i : Fin (M-1)) :
    (T.pairs (V:=V) (W:=W) positive shape).left i = T.word (leftLevel m i.val) := rfl

@[simp] theorem BadMiddleTrack.pairs_right (T : BadMiddleTrack m p) (positive : 0 < m)
    (shape : 6*m+p+1 = 2*M) (i : Fin (M-1)) :
    (T.pairs (V:=V) (W:=W) positive shape).right i = T.word (rightLevel m i.val) := rfl

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
