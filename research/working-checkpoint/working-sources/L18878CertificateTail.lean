inductive CoverCertificate where
  | permitted (term : BitVec 17)
  | rejected (row : BitVec 17)
  | split (index : Nat) (off on : CoverCertificate)

def terms : List (BitVec 17) := positivePairs ++ optionalTriples

def CoverCertificate.valid : CoverCertificate → BitVec 17 → BitVec 17 → Bool
  | .permitted t, yes, _ => terms.contains t && subset t yes
  | .rejected r, _, no => negatives.contains r && subset (~~~r) no
  | .split i off on, yes, no =>
    let b := BitVec.twoPow 17 i
    off.valid yes (no ||| b) && on.valid (yes ||| b) no

private theorem subset_iff_get {a b : BitVec 17} :
    subset a b = true ↔ ∀ i, i < 17 → a.getLsbD i = true → b.getLsbD i = true := by
  constructor
  · intro h i _ hi
    have e : a &&& b = a := beq_iff_eq.mp h
    have hh := congrArg (fun x : BitVec 17 => x.getLsbD i) e
    simpa [hi] using hh
  · intro h
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases hb : a.getLsbD i
    · simp [hb]
    · simp [hb, h i hi hb]

private theorem subset_trans {a b c : BitVec 17} :
    subset a b = true → subset b c = true → subset a c = true := by
  intro h₁ h₂
  exact subset_iff_get.mpr fun i hi hh => subset_iff_get.mp h₂ i hi (subset_iff_get.mp h₁ i hi hh)

private theorem subset_union {a b c : BitVec 17} :
    subset a c = true → subset b c = true → subset (a ||| b) c = true := by
  intro h₁ h₂
  apply subset_iff_get.mpr
  intro i hi h
  simp only [BitVec.getLsbD_or, Bool.or_eq_true] at h
  exact h.elim (subset_iff_get.mp h₁ i hi) (subset_iff_get.mp h₂ i hi)

private theorem subset_contravariant {a b : BitVec 17} :
    subset (~~~a) (~~~b) = true → subset b a = true := by
  intro h
  apply subset_iff_get.mpr
  intro i hi hb
  cases ha : a.getLsbD i
  · have hna : (~~~a).getLsbD i = true := by simp [hi, ha]
    have hnb := subset_iff_get.mp h i hi hna
    simp [hi, hb] at hnb
  · rfl

private theorem decide_bit (i : Nat) (s : BitVec 17) :
    subset (BitVec.twoPow 17 i) (~~~s) = true ∨ subset (BitVec.twoPow 17 i) s = true := by
  cases h : s.getLsbD i with
  | false =>
    left
    apply subset_iff_get.mpr
    intro j hj hb
    simp only [BitVec.getLsbD_twoPow, Bool.and_eq_true, decide_eq_true_eq] at hb
    subst j
    simp [h, hj]
  | true =>
    right
    apply subset_iff_get.mpr
    intro j _ hb
    simp only [BitVec.getLsbD_twoPow, Bool.and_eq_true, decide_eq_true_eq] at hb
    simpa only [← hb.2] using h

theorem CoverCertificate.sound (cert : CoverCertificate) (s yes no : BitVec 17)
    (checked : cert.valid yes no = true)
    (present : subset yes s = true) (absent : subset no (~~~s) = true) :
    (terms.any fun t => subset t s) = true ∨ (negatives.any fun r => subset s r) = true := by
  induction cert generalizing yes no with
  | permitted t =>
    simp only [CoverCertificate.valid, Bool.and_eq_true, List.contains_iff_mem] at checked
    exact Or.inl (List.any_eq_true.mpr ⟨t, checked.1, subset_trans checked.2 present⟩)
  | rejected r =>
    simp only [CoverCertificate.valid, Bool.and_eq_true, List.contains_iff_mem] at checked
    exact Or.inr (List.any_eq_true.mpr
      ⟨r, checked.1, subset_contravariant (subset_trans checked.2 absent)⟩)
  | split i l r lh rh =>
    simp only [CoverCertificate.valid, Bool.and_eq_true] at checked
    rcases decide_bit i s with left | right
    · exact lh yes (no ||| BitVec.twoPow 17 i) checked.1 present (subset_union absent left)
    · exact rh (yes ||| BitVec.twoPow 17 i) no checked.2 (subset_union present right) absent

theorem terms_disjoint :
    (terms.all fun t => negatives.all fun r => !(subset t r)) = true := by
  decide +kernel

theorem terms_antichain :
    terms.Nodup ∧ (terms.all fun t => terms.all fun u => t == u || !(subset t u)) = true := by
  decide +kernel

theorem avoiding_iff_contained (s : BitVec 17) :
    !(terms.any fun term => subset term s) =
      (negatives.any fun row => subset s row) := by
  have hd := certificate.sound s 0 0 certificate_checked (by simp [subset]) (by simp [subset])
  rcases hd with h | h
  · rw [h]
    cases hbad : negatives.any (fun row => subset s row)
    · rfl
    · obtain ⟨t, ht, hts⟩ := List.any_eq_true.mp h
      obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp hbad
      have disagree := List.all_eq_true.mp (List.all_eq_true.mp terms_disjoint t ht) r hr
      simp [subset_trans hts hsr] at disagree
  · rw [h]
    cases hexists : terms.any (fun t => subset t s)
    · rfl
    · obtain ⟨t, ht, hts⟩ := List.any_eq_true.mp hexists
      obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp h
      have disagree := List.all_eq_true.mp (List.all_eq_true.mp terms_disjoint t ht) r hr
      simp [subset_trans hts hsr] at disagree
