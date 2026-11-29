import PEqualNP.Defs

namespace PlaneQuadrangleTriples

abbrev Label := Fin 13

def offsets : Finset Label := {0, 1, 3, 9}

def On (p l : Label) : Prop := p - l ∈ offsets

instance (p l : Label) : Decidable (On p l) := by unfold On; infer_instance

def Collinear (a b c : Label) : Prop := ∃ l, On a l ∧ On b l ∧ On c l

def Concurrent (a b c : Label) : Prop := ∃ p, On p a ∧ On p b ∧ On p c

instance (a b c : Label) : Decidable (Collinear a b c) := by
  unfold Collinear
  infer_instance

instance (a b c : Label) : Decidable (Concurrent a b c) := by
  unfold Concurrent
  infer_instance

def Quadrangle (Q : Finset Label) : Prop :=
  Q.card = 4 ∧ ∀ l : Label, (Q.filter fun p => On p l).card ≤ 2

instance (Q : Finset Label) : Decidable (Quadrangle Q) := by
  unfold Quadrangle
  infer_instance

def Avoids (Q : Finset Label) (l : Label) : Prop := ∀ p ∈ Q, ¬On p l

private def shift (d : Label) : Label ↪ Label :=
  ⟨fun p => p + d, fun _ _ e => add_right_cancel e⟩

private def translate (Q : Finset Label) (d : Label) : Finset Label := Q.map (shift d)

private theorem on_shift (p l d : Label) : On (p + d) (l + d) ↔ On p l := by
  simp [On]

private theorem on_shift_left (p l d : Label) : On (p + d) l ↔ On p (l - d) := by
  conv_lhs => rw [← sub_add_cancel l d]
  exact on_shift p (l - d) d

private theorem mem_translate {Q : Finset Label} {p : Label} (h : p ∈ Q) (d : Label) :
    p + d ∈ translate Q d := Finset.mem_map.mpr ⟨p, h, rfl⟩

private theorem quad_translate {Q : Finset Label} (h : Quadrangle Q) (d : Label) :
    Quadrangle (translate Q d) := by
  refine ⟨by simpa [translate] using h.1, fun l => ?_⟩
  have eq : (translate Q d).filter (fun p => On p l) =
      translate (Q.filter fun p => On p (l - d)) d := by
    ext p
    simp only [translate, Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hx'⟩
      exact ⟨x, ⟨hx, (on_shift_left x l d).mp hx'⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (on_shift_left x l d).mpr hx'⟩
  rw [eq]
  simpa [translate] using h.2 (l - d)

private def available (a b c : Label) : Finset Label :=
  Finset.univ.filter fun p => ¬On p a ∧ ¬On p b ∧ ¬On p c

private theorem available_shift (a b c d : Label) :
    available (a + d) (b + d) (c + d) = translate (available a b c) d := by
  ext p
  simp only [available, translate, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h
    refine ⟨p - d, ?_, sub_add_cancel p d⟩
    simpa [← on_shift (p - d) a d, ← on_shift (p - d) b d, ← on_shift (p - d) c d] using h
  · rintro ⟨x, h, rfl⟩
    change ¬On (x + d) (a + d) ∧ ¬On (x + d) (b + d) ∧ ¬On (x + d) (c + d)
    simpa only [on_shift] using h

private def pointWitnessRows : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 39, 0, 83, 39, 71, 135, 275, 0, 1059, 2055, 4115,
   0, 39, 0, 29, 29, 39, 71, 135, 0, 533, 1037, 2055, 0,
   0, 0, 29, 0, 29, 105, 77, 141, 281, 0, 1037, 2073, 4137,
   0, 83, 29, 29, 0, 0, 83, 0, 275, 533, 1049, 2067, 4115,
   0, 39, 39, 105, 0, 0, 101, 0, 297, 549, 1059, 2083, 4131,
   0, 71, 71, 77, 83, 101, 0, 195, 329, 593, 0, 0, 4163,
   0, 135, 135, 141, 0, 0, 195, 0, 387, 897, 1155, 2181, 4233,
   0, 275, 0, 281, 275, 297, 329, 387, 0, 801, 1283, 2307, 0,
   0, 0, 533, 0, 533, 549, 593, 897, 801, 0, 1541, 2565, 4625,
   0, 1059, 1037, 1037, 1049, 1059, 0, 1155, 1283, 1541, 0, 0, 5123,
   0, 2055, 2055, 2073, 2067, 2083, 0, 2181, 2307, 2565, 0, 0, 6153,
   0, 4115, 0, 4137, 4115, 4131, 4163, 4233, 0, 4625, 5123, 6153, 0]

private def pointWitness (x y : Label) : Finset Label :=
  Finset.univ.filter fun p => (pointWitnessRows.getD (13 * x.val + y.val) 0).testBit p.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem normalizedPoints : ∀ x y : Label, 0 ≠ x → 0 ≠ y → x ≠ y →
    ¬Collinear 0 x y → Quadrangle (pointWitness x y) ∧
      0 ∈ pointWitness x y ∧ x ∈ pointWitness x y ∧ y ∈ pointWitness x y := by
  intro x
  fin_cases x <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem normalizedLines : ∀ x y : Label, 0 ≠ x → 0 ≠ y → x ≠ y →
    (Concurrent 0 x y → (available 0 x y).card ≤ 3) ∧
    (¬Concurrent 0 x y → Quadrangle (available 0 x y)) := by
  intro x
  fin_cases x <;> decide +kernel

private theorem normalizeDistinct {a b c : Label} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    0 ≠ b - a ∧ 0 ≠ c - a ∧ b - a ≠ c - a := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact ab (by simpa using congrArg (· + a) e)
  · intro e
    exact ac (by simpa using congrArg (· + a) e)
  · intro e
    exact bc (by simpa using congrArg (· + a) e)

/-- Three distinct point wires fit in a quadrangle test exactly when noncollinear. -/
theorem point_triple (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∃ Q, Quadrangle Q ∧ a ∈ Q ∧ b ∈ Q ∧ c ∈ Q) ↔ ¬Collinear a b c := by
  constructor
  · rintro ⟨Q, hQ, ha, hb, hc⟩ ⟨l, al, bl, cl⟩
    have sub : ({a, b, c} : Finset Label) ⊆ Q.filter (fun p => On p l) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha, al⟩
      · exact Finset.mem_filter.mpr ⟨hb, bl⟩
      · exact Finset.mem_filter.mpr ⟨hc, cl⟩
    have cap := (Finset.card_le_card sub).trans (hQ.2 l)
    have three : ({a, b, c} : Finset Label).card = 3 := by simp [ab, ac, bc]
    omega
  · intro noncol
    obtain ⟨ab', ac', bc'⟩ := normalizeDistinct ab ac bc
    have noncol' : ¬Collinear 0 (b-a) (c-a) := by
      rintro ⟨l, h0, h1, h2⟩
      exact noncol ⟨l+a, by simpa using (on_shift 0 l a).mpr h0,
        by simpa using (on_shift (b-a) l a).mpr h1,
        by simpa using (on_shift (c-a) l a).mpr h2⟩
    obtain ⟨valid, h0, h1, h2⟩ := normalizedPoints (b-a) (c-a) ab' ac' bc' noncol'
    exact ⟨_, quad_translate valid a, by simpa using mem_translate h0 a,
      by simpa using mem_translate h1 a, by simpa using mem_translate h2 a⟩

/-- Three distinct line wires fit in a quadrangle test exactly when nonconcurrent. -/
theorem line_triple (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∃ Q, Quadrangle Q ∧ Avoids Q a ∧ Avoids Q b ∧ Avoids Q c) ↔ ¬Concurrent a b c := by
  obtain ⟨ab', ac', bc'⟩ := normalizeDistinct ab ac bc
  obtain ⟨few, valid⟩ := normalizedLines (b-a) (c-a) ab' ac' bc'
  have eq : available a b c = translate (available 0 (b-a) (c-a)) a := by
    simpa using available_shift 0 (b-a) (c-a) a
  have conc : Concurrent a b c ↔ Concurrent 0 (b-a) (c-a) := by
    constructor
    · rintro ⟨p, ha, hb, hc⟩
      refine ⟨p-a, ?_, ?_, ?_⟩
      · apply (on_shift _ _ a).mp
        simpa using ha
      · apply (on_shift _ _ a).mp
        simpa using hb
      · apply (on_shift _ _ a).mp
        simpa using hc
    · rintro ⟨p, h0, h1, h2⟩
      exact ⟨p+a, by simpa using (on_shift p 0 a).mpr h0,
        by simpa using (on_shift p (b-a) a).mpr h1,
        by simpa using (on_shift p (c-a) a).mpr h2⟩
  constructor
  · rintro ⟨Q, hQ, ha, hb, hc⟩ hconc
    have sub : Q ⊆ available a b c := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, ha p hp, hb p hp, hc p hp⟩
    have cap := Finset.card_le_card sub
    have small := few (conc.mp hconc)
    rw [hQ.1, eq, translate, Finset.card_map] at cap
    omega
  · intro nonconc
    have hQ : Quadrangle (available a b c) := by
      rw [eq]
      exact quad_translate (valid (nonconc ∘ conc.mpr)) a
    have absent {p : Label} (hp : p ∈ available a b c) : ¬On p a ∧ ¬On p b ∧ ¬On p c :=
      (Finset.mem_filter.mp hp).2
    exact ⟨available a b c, hQ, fun _ hp => (absent hp).1, fun _ hp => (absent hp).2.1,
      fun _ hp => (absent hp).2.2⟩

open PEqualNP.HeptadCover

private theorem on_singer : ∀ p l : Label, On p l ↔ p ∈ singerLines3 l := by
  intro p
  fin_cases p <;> decide +kernel

private theorem quad_singer (Q : Finset Label) : Quadrangle Q ↔ IsQuadrangle singerLines3 Q := by
  have eq (l : Label) : Q.filter (fun p => On p l) = Q ∩ singerLines3 l := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter, on_singer]
  simp only [Quadrangle, IsQuadrangle, eq]

private theorem avoids_singer (Q : Finset Label) (l : Label) :
    Avoids Q l ↔ l ∈ missLines singerLines3 Q := by
  simp only [Avoids, missLines, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact h p hq ((on_singer p l).mpr hp)
  · intro h p hp hon
    exact Finset.disjoint_left.mp h ((on_singer _ _).mp hon) hp

theorem singer_point_triple (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∃ Q, IsQuadrangle singerLines3 Q ∧ a ∈ Q ∧ b ∈ Q ∧ c ∈ Q) ↔ ¬Collinear a b c := by
  simpa only [quad_singer] using point_triple a b c ab ac bc

theorem singer_line_triple (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∃ Q, IsQuadrangle singerLines3 Q ∧ a ∈ missLines singerLines3 Q ∧
      b ∈ missLines singerLines3 Q ∧ c ∈ missLines singerLines3 Q) ↔ ¬Concurrent a b c := by
  simpa only [quad_singer, avoids_singer] using line_triple a b c ab ac bc

end PlaneQuadrangleTriples

#print axioms PlaneQuadrangleTriples.singer_point_triple
#print axioms PlaneQuadrangleTriples.singer_line_triple
