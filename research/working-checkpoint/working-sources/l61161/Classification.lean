namespace PEqualNP.Outside.L_meta_61161.Classification

open Base Grid

variable {n : Nat} {D E : Finset (Fin n × Fin n)}

noncomputable def profile (D : Finset (Fin n × Fin n)) (a b c : Nat) (z : Fin n × Fin n) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if Off D z then c else if Blank D z then a else b

noncomputable def twoProfile (D : Finset (Fin n × Fin n)) (a b : Nat) (z : Fin n × Fin n) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if Blank D z then a else b

theorem table (hn : 2 ≤ n) (hD : Rook D) {r M : Nat} (hd : D.card = r)
    (z : Fin n × Fin n) :
    cofactor M D z = profile D (avoid (n-1) r % M) (avoid (n-1) (r-1) % M)
      (avoid (n-1) (r-2) % M) z := by
  classical
  unfold cofactor
  rw [Normalize.raw_eq_avoid hn hD z]
  rw [← Finset.filter_congr_decidable D (fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2)
    (fun _ => Classical.propDecidable _), residual_card hD z, hd]
  by_cases h : Off D z <;> by_cases hb : Blank D z <;> simp [profile,h,hb]

private theorem no_blank_of_off {z : Fin n × Fin n} (h : Off D z) : ¬ Blank D z :=
  fun h' => h'.1 h.1

private theorem profile_two {a b c : Nat} (h : c = b ∨ D.card = 1)
    (z : Fin n × Fin n) : profile D a b c z = twoProfile D a b z := by
  classical
  by_cases ho : Off D z
  · rcases h with h | h
    · simp [profile,twoProfile,ho,no_blank_of_off ho,h]
    · have := off_card_ge z ho
      omega
  · simp [profile,twoProfile,ho]

private theorem profile_off {a b c : Nat} (h : c ≠ b) (ha : c ≠ a)
    (z : Fin n × Fin n) : profile D a b c z = c ↔ Off D z := by
  classical
  by_cases ho : Off D z <;> by_cases hb : Blank D z <;>
    simp [profile,ho,hb,h.symm,ha.symm]

private theorem profile_mask {a b c : Nat} (h : c ≠ b) (ha : a = c)
    (z : Fin n × Fin n) : profile D a b c z = c ↔ mask D z := by
  classical
  by_cases ho : Off D z <;> by_cases hb : Blank D z <;>
    simp [profile,mask,ho,hb,h.symm,ha]

private theorem twoProfile_iff_projection (hD : Rook D) (hE : Rook E) (hnd : D.card < n)
    (hne : E.card < n) {a b : Nat} (hab : a ≠ b) :
    (∀ z, twoProfile D a b z = twoProfile E a b z) ↔ rows D = rows E ∧ cols D = cols E := by
  classical
  have iff_blank {F : Finset (Fin n × Fin n)} (z : Fin n × Fin n) :
      twoProfile F a b z = a ↔ Blank F z := by
    by_cases hb : Blank F z <;> simp [twoProfile,hb,hab.symm]
  constructor
  · intro he
    apply projections_of_blank hD hE hnd hne
    intro z
    rw [← iff_blank (F:=D), ← iff_blank (F:=E), he z]
  · rintro ⟨hr,hc⟩ z
    have eq_blank : Blank D z ↔ Blank E z := by simp [Blank,hr,hc]
    by_cases h : Blank D z
    · simp [twoProfile,h,eq_blank.mp h]
    · simp [twoProfile,h,(not_congr eq_blank).mp h]

private theorem small_colors (M : Nat) (hm : 2 ≤ M) :
    avoid 2 2 % M ≠ avoid 2 0 % M := by
  rw [Recurrence.small.1,Recurrence.small.2]
  by_cases hc : M = 2
  · subst M
    decide
  · rw [Nat.mod_eq_of_lt (by omega : 1 < M),Nat.mod_eq_of_lt (by omega : 2 < M)]
    decide

def conclusion (r M : Nat) (D E : Finset (Fin n × Fin n)) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if ¬ M ∣ avoid (n-2) (r-2) then D = E
  else if ¬ M ∣ avoid (n-2) (r-1) then rows D = rows E ∧ cols D = cols E
  else True

theorem classify (r M : Nat) (hM : 2 ≤ M)
    (hD : Rook D) (hE : Rook E) (hd : D.card = r) (he : E.card = r) :
    (∀ z, cofactor M D z = cofactor M E z) ↔ conclusion r M D E := by
  classical
  by_cases trivial_case : n < 2 ∨ r = 0
  · have same : D = E := by
      rcases trivial_case with h | h
      · exact eq_small h (hd.trans he.symm)
      · rw [Finset.card_eq_zero.mp (hd.trans h),Finset.card_eq_zero.mp (he.trans h)]
    subst E
    by_cases hdv : M ∣ avoid (n-2) (r-2) <;> by_cases hdv' : M ∣ avoid (n-2) (r-1) <;>
      simp [conclusion,hdv,hdv']
  have hn : 2 ≤ n := by omega
  have pos : 0 < r := by omega
  have rle : r ≤ n := hd ▸ card_le hD
  let a := avoid (n-1) r % M
  let b := avoid (n-1) (r-1) % M
  let c := avoid (n-1) (r-2) % M
  simp only [table hn hD hd,table hn hE he]
  change (∀ z, profile D a b c z = profile E a b c z) ↔ conclusion r M D E
  have beta (hlt : r < n) : a = b ↔ M ∣ avoid (n-2) (r-1) := by
    have step := Recurrence.step (n-2) (r-1) (by omega)
    rw [show n-2+1 = n-1 by omega,show r-1+1 = r by omega] at step
    change avoid (n-1) r % M = avoid (n-1) (r-1) % M ↔ _
    rw [← step]
    exact eq_comm.trans (Recurrence.mod_eq_iff_dvd_add _ _ _)
  have gamma (hr : 2 ≤ r) : c = b ↔ M ∣ avoid (n-2) (r-2) := by
    have step := Recurrence.step (n-2) (r-2) (by omega)
    rw [show n-2+1 = n-1 by omega,show r-2+1 = r-1 by omega] at step
    change avoid (n-1) (r-2) % M = avoid (n-1) (r-1) % M ↔ _
    rw [← step]
    exact Recurrence.mod_eq_iff_dvd_add _ _ _
  have reduce_two (hc : c = b ∨ r = 1) :
      (∀ z, profile D a b c z = profile E a b c z) ↔
        ∀ z, twoProfile D a b z = twoProfile E a b z := by
    have dk : c = b ∨ D.card = 1 := hc.imp id (hd.trans ·)
    have ek : c = b ∨ E.card = 1 := hc.imp id (he.trans ·)
    simp only [profile_two dk,profile_two ek]
  by_cases hg : M ∣ avoid (n-2) (r-2)
  · by_cases full : r = n
    · have hDfull := full_projections hD (hd.trans full)
      have hEfull := full_projections hE (he.trans full)
      have hproj : rows D = rows E ∧ cols D = cols E :=
        ⟨hDfull.1.trans hEfull.1.symm,hDfull.2.trans hEfull.2.symm⟩
      have comp := (reduce_two (Or.inl ((gamma (by omega)).2 hg))).2 (fun z => by
        simp [twoProfile,Blank,hDfull.1,hEfull.1])
      by_cases hb : M ∣ avoid (n-2) (r-1) <;> simp [conclusion,hg,hb,comp,hproj]
    · have hlt : r < n := by omega
      have pass : c = b ∨ r = 1 := by
        by_cases hr : 2 ≤ r
        · exact Or.inl ((gamma hr).2 hg)
        · exact Or.inr (by omega)
      rw [reduce_two pass]
      by_cases hb : M ∣ avoid (n-2) (r-1)
      · have hab := (beta hlt).2 hb
        simp [conclusion,hg,hb,twoProfile,hab]
      · have hab : a ≠ b := fun h => hb ((beta hlt).1 h)
        simpa [conclusion,hg,hb] using
          (twoProfile_iff_projection hD hE (hd.trans_lt hlt) (he.trans_lt hlt) hab)
  · have finish : (∀ z, profile D a b c z = profile E a b c z) ↔ D = E := by
      by_cases one : r = 1
      · have hr : r < n := by omega
        have hb : ¬ M ∣ avoid (n-2) (r-1) := by simpa [one] using hg
        have hab : a ≠ b := fun h => hb ((beta hr).1 h)
        rw [reduce_two (Or.inr one),
          twoProfile_iff_projection hD hE (hd.trans_lt hr) (he.trans_lt hr) hab]
        exact ⟨eq_singletons (hd.trans one) (he.trans one),fun h => by simp [h]⟩
      · have hr : 2 ≤ r := by omega
        have hcb : c ≠ b := fun h => hg ((gamma hr).1 h)
        constructor
        · intro equality
          by_cases hac : a = c
          · have small_case : D.card ≠ 2 ∨ n ≠ 3 := by
              by_cases hs : n = 3
              · left
                intro ht
                have htwo : r = 2 := hd.symm.trans ht
                exact small_colors M hM (by simpa [a,c,hs,htwo] using hac)
              · exact Or.inr hs
            apply Collapsed.identify hD hE (hd.trans he.symm) (by omega) small_case
            intro z
            rw [← profile_mask (D:=D) hcb hac, ← profile_mask (D:=E) hcb hac, equality z]
          · apply eq_of_off hD hE (by omega) (by omega)
            intro z
            rw [← profile_off (D:=D) hcb (fun heq => hac heq.symm), ← profile_off (D:=E) hcb (fun heq => hac heq.symm), equality z]
        · rintro rfl z
          rfl
    simpa [conclusion,hg] using finish

end PEqualNP.Outside.L_meta_61161.Classification
