def mixedMask (t m : ℕ) : List ℕ :=
  if (t &&& m == 0) || (t &&& m == m) then [] else [m]

def refineBuckets (F t : ℕ) (buckets : List ℕ) (wire : ℕ) : List ℕ :=
  buckets.flatMap fun m =>
    mixedMask t (m &&& wire) ++ mixedMask t (m &&& (F ^^^ wire))

def fastDetc (F t : ℕ) (wires : List ℕ) (m : ℕ) : Bool :=
  (wires.foldl (refineBuckets F t) (mixedMask t m)).isEmpty

def tryExtra (F t : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, buckets => buckets.isEmpty
  | extra + 1, earlier, buckets =>
      buckets.isEmpty || (0 :: earlier).any
        (fun wire => tryExtra F t extra earlier (refineBuckets F t buckets wire))

theorem detcHomogeneous (F t : ℕ) (wires : List ℕ) (m : ℕ)
    (homogeneous : t &&& m = 0 ∨ t &&& m = m) : detc F t wires m = true := by
  induction wires generalizing m with
  | nil =>
      rcases homogeneous with h | h <;> simp [detc, h]
  | cons wire wires ih =>
      have splitHomogeneous (w : ℕ) :
          t &&& (m &&& w) = 0 ∨ t &&& (m &&& w) = m &&& w := by
        rw [← Nat.and_assoc]
        rcases homogeneous with h | h <;> simp [h]
      rw [detc, Bool.and_eq_true]
      exact ⟨ih _ (splitHomogeneous wire), ih _ (splitHomogeneous _)⟩

theorem foldRefineAppend (F t : ℕ) (wires left right : List ℕ) :
    wires.foldl (refineBuckets F t) (left ++ right) =
      wires.foldl (refineBuckets F t) left ++ wires.foldl (refineBuckets F t) right := by
  induction wires generalizing left right with
  | nil => rfl
  | cons wire wires ih =>
      have step : refineBuckets F t (left ++ right) wire =
          refineBuckets F t left wire ++ refineBuckets F t right wire := by
        simp [refineBuckets, List.flatMap_append]
      simp only [List.foldl_cons, step, ih]

theorem foldRefineNil (F t : ℕ) (wires : List ℕ) :
    wires.foldl (refineBuckets F t) [] = [] := by
  induction wires with
  | nil => rfl
  | cons wire wires ih => simpa [refineBuckets] using ih

theorem detcEqFast (F t : ℕ) (wires : List ℕ) (m : ℕ) :
    detc F t wires m = fastDetc F t wires m := by
  induction wires generalizing m with
  | nil =>
      cases h : ((t &&& m == 0) || (t &&& m == m)) <;>
        simp [detc, fastDetc, mixedMask, h]
  | cons wire wires ih =>
      by_cases h : ((t &&& m == 0) || (t &&& m == m)) = true
      · have homogeneous : t &&& m = 0 ∨ t &&& m = m := by
          simpa only [Bool.or_eq_true, beq_iff_eq] using h
        rw [detcHomogeneous F t (wire :: wires) m homogeneous]
        change true = ((wire :: wires).foldl (refineBuckets F t) (mixedMask t m)).isEmpty
        simp only [mixedMask, h, if_true, foldRefineNil, List.isEmpty_nil]
      · have active : mixedMask t m = [m] := if_neg h
        change detc F t (wire :: wires) m =
          ((wire :: wires).foldl (refineBuckets F t) (mixedMask t m)).isEmpty
        rw [active, List.foldl_cons]
        have refinement : refineBuckets F t [m] wire =
            mixedMask t (m &&& wire) ++ mixedMask t (m &&& (F ^^^ wire)) := by
          simp [refineBuckets]
        rw [refinement, foldRefineAppend, List.isEmpty_append, detc, ih, ih]
        all_goals rfl

theorem tryExtraOf (F t : ℕ) (earlier chosen buckets : List ℕ)
    (allowed : ∀ w ∈ chosen, w ∈ 0 :: earlier)
    (resolved : (chosen.foldl (refineBuckets F t) buckets).isEmpty = true) :
    tryExtra F t chosen.length earlier buckets = true := by
  induction chosen generalizing buckets with
  | nil => exact resolved
  | cons w chosen ih =>
      simp only [List.length_cons, tryExtra, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨w, allowed w (by simp),
        ih (refineBuckets F t buckets w) (fun a ha => allowed a (by simp [ha])) resolved⟩
