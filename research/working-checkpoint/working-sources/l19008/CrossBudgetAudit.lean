import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19008.CrossBudget

def seed (i : Fin 11) : Nat :=
  ([2147418115, 663661903884, 34144976944, 728266375360, 21653750532,
    103293914128, 26322415680, 344922804352, 414195942664, 581968119809,
    1065151898146] : List Nat).getD i.val 0

def seeds : Finset Nat := (List.ofFn seed).toFinset

def negBit (w : Nat) (r : Fin 24) : Bool := w.testBit (16 + r.val)

/-- Four operands are jointly clean and accept an edge, but every triple accepts a nonedge. -/
def Productive (q : Fin 4 → Nat) : Prop :=
  (∃ p : Fin 16, ∀ j, (q j).testBit p.val = true) ∧
  (∀ r, ∃ j, negBit (q j) r = false) ∧
  (∀ j, ∃ r, negBit (q j) r = false ∧ ∀ i ≠ j, negBit (q i) r = true)

instance (q : Fin 4 → Nat) : Decidable (Productive q) := by
  unfold Productive
  infer_instance

/-- Every nonfree signature can be formed by OR from strictly smaller stock signatures. -/
def ORStock (S : Finset Nat) : Prop :=
  ∀ v ∈ S, ∃ a ∈ seeds ∪ S, ∃ b ∈ seeds ∪ S, a < v ∧ b < v ∧ v = a ||| b

private theorem mem_seeds {w : Nat} : w ∈ seeds ↔ ∃ i, seed i = w := by
  simp only [seeds, List.mem_toFinset, List.mem_ofFn]

private theorem privateRow {q : Fin 4 → Nat} (h : Productive q) {i j : Fin 4}
    (hne : i ≠ j) :
    ¬ ∀ r, negBit (q i) r = true → negBit (q j) r = true := by
  rintro absorb
  obtain ⟨r, hf, ht⟩ := h.2.2 j
  have impossible := absorb r (ht i hne)
  rw [hf] at impossible
  contradiction

private theorem injective {q : Fin 4 → Nat} (h : Productive q) :
    Function.Injective q := by
  intro i j hij
  by_contra hne
  exact privateRow h hne (by simp [hij])

private theorem rawPartner :
    ∀ (p : Fin 16) (u : Fin 11), (seed u).testBit p.val = true →
      ∃ v : Fin 11, v ≠ u ∧ (seed v).testBit p.val = true ∧
        ∀ i : Fin 11, (seed i).testBit p.val = true → i = u ∨ i = v := by
  decide +kernel

private theorem rawPairNoNeg :
    ∀ (p : Fin 16) (u v : Fin 11), u ≠ v →
      (seed u).testBit p.val = true → (seed v).testBit p.val = true →
      ∀ r : Fin 24, negBit (seed u) r = true → negBit (seed v) r = false := by
  decide +kernel

private theorem freshIndex : ∀ i j : Fin 4, ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
  decide +kernel

private theorem otherThree : ∀ o : Fin 4, ∃ i j k : Fin 4,
    i ≠ o ∧ j ≠ o ∧ k ≠ o ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ t : Fin 4, t = o ∨ t = i ∨ t = j ∨ t = k := by
  decide +kernel

private def negMask (u : Fin 11) : Nat := seed u >>> 16

private theorem negMask_bit (u : Fin 11) (r : Fin 24) :
    (negMask u).testBit r.val = negBit (seed u) r := by
  simp [negMask, negBit]

private theorem negMask_bound : ∀ u : Fin 11, negMask u < 2^24 := by
  decide +kernel

private theorem rawExtendMask (u : Fin 11) : ∀ x y z : Fin 11,
    negMask u &&& negMask x &&& negMask y ≠ 0 →
    negMask u &&& negMask x &&& negMask z ≠ 0 →
    negMask u &&& negMask y &&& negMask z ≠ 0 →
    negMask u &&& negMask x &&& negMask y &&& negMask z ≠ 0 := by
  fin_cases u <;> decide +kernel

private theorem nonzeroTriple (u x y : Fin 11)
    (h : ∃ r : Fin 24, negBit (seed u) r = true ∧ negBit (seed x) r = true ∧
      negBit (seed y) r = true) : negMask u &&& negMask x &&& negMask y ≠ 0 := by
  obtain ⟨r, hu, hx, hy⟩ := h
  intro zero
  have no := congrArg (fun w : Nat => w.testBit r.val) zero
  simp only [Nat.testBit_and, negMask_bit, hu, hx, hy, Bool.and_self, Nat.zero_testBit] at no
  contradiction

/-- If three pairs of vertices can accompany a fixed vertex in negative rows, so can their union. -/
private theorem rawExtend (u x y z : Fin 11)
    (hxy : ∃ r : Fin 24, negBit (seed u) r = true ∧ negBit (seed x) r = true ∧
      negBit (seed y) r = true)
    (hxz : ∃ r : Fin 24, negBit (seed u) r = true ∧ negBit (seed x) r = true ∧
      negBit (seed z) r = true)
    (hyz : ∃ r : Fin 24, negBit (seed u) r = true ∧ negBit (seed y) r = true ∧
      negBit (seed z) r = true) :
    ∃ r : Fin 24, negBit (seed u) r = true ∧ negBit (seed x) r = true ∧
      negBit (seed y) r = true ∧ negBit (seed z) r = true := by
  have ne := rawExtendMask u x y z (nonzeroTriple u x y hxy) (nonzeroTriple u x z hxz)
    (nonzeroTriple u y z hyz)
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero ne
  have upper : negMask u &&& negMask x &&& negMask y &&& negMask z < 2^24 :=
    lt_of_le_of_lt Nat.and_le_right (negMask_bound z)
  have ilt : i < 24 := by
    by_contra! large
    have pow : (2 : Nat)^24 ≤ 2^i := Nat.pow_le_pow_right (by decide) large
    have zero := Nat.testBit_lt_two_pow (upper.trans_le pow)
    rw [zero] at hi
    contradiction
  let r : Fin 24 := ⟨i, ilt⟩
  change (negMask u &&& negMask x &&& negMask y &&& negMask z).testBit r.val = true at hi
  simp only [Nat.testBit_and, negMask_bit, Bool.and_eq_true, and_assoc] at hi
  exact ⟨r, hi⟩

theorem noThree (S : Finset Nat) (small : S.card ≤ 3) (gen : ORStock S)
    (q : Fin 4 → Nat) (avail : ∀ i, q i ∈ seeds ∪ S) :
    ¬ Productive q := by
  intro h
  have inj := injective h
  obtain ⟨p, hp⟩ := h.1
  have oneRaw : ∃ i : Fin 4, q i ∈ seeds := by
    by_contra! none
    have sub : Finset.univ.image q ⊆ S := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_union.mp (avail i)).resolve_left (none i)
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at card
    omega
  obtain ⟨o, ho⟩ := oneRaw
  obtain ⟨u, hu⟩ := mem_seeds.mp ho
  have up : (seed u).testBit p.val = true := hu ▸ hp o
  obtain ⟨v, hvu, hvp, only⟩ := rawPartner p u up
  have vn {r : Fin 24} (hru : negBit (seed u) r = true) : negBit (seed v) r = false :=
    rawPairNoNeg p u v hvu.symm up hvp r hru
  have onlyRaw {i : Fin 4} (hi : i ≠ o) : q i ∉ seeds := by
    intro hir
    obtain ⟨t, ht⟩ := mem_seeds.mp hir
    have htu : t ≠ u := by
      intro e
      apply hi
      exact inj (ht.symm.trans (e ▸ hu))
    obtain ⟨j, hji, hjo⟩ := freshIndex i o
    obtain ⟨r, -, hr⟩ := h.2.2 j
    have neg := rawPairNoNeg p t u htu (show (seed t).testBit p.val = true by rw [ht]; exact hp i)
      up r (by rw [ht]; exact hr i hji.symm)
    rw [hu, hr o hjo.symm] at neg
    contradiction
  let other := (Finset.univ.erase o).image q
  have otherCard : other.card = 3 := by
    change ((Finset.univ.erase o).image q).card = 3
    rw [Finset.card_image_of_injective _ inj]
    simp
  have otherSub : other ⊆ S := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_union.mp (avail i)).resolve_left (onlyRaw (Finset.mem_erase.mp hi).1)
  have otherAll : other = S :=
    Finset.eq_of_subset_of_card_le otherSub (by omega)
  have rawOR {i : Fin 4} (hi : i ≠ o) : ∃ t, q i = seed v ||| seed t := by
    have his : q i ∈ S := (Finset.mem_union.mp (avail i)).resolve_left (onlyRaw hi)
    obtain ⟨a, ha, b, hb, halt, hblt, heq⟩ := gen (q i) his
    have rawSource {w : Nat} (hw : w ∈ seeds ∪ S) (hlt : w < q i)
        (hbit : ∀ r, negBit w r = true → negBit (q i) r = true) :
        ∃ t : Fin 11, t ≠ u ∧ seed t = w := by
      have hraw : w ∈ seeds := by
        rcases Finset.mem_union.mp hw with hr | hs
        · exact hr
        · rw [← otherAll] at hs
          obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hs
          have hji : j ≠ i := by
            rintro rfl
            omega
          exact (privateRow h hji (by simpa [hj] using hbit)).elim
      obtain ⟨t, ht⟩ := mem_seeds.mp hraw
      refine ⟨t, ?_, ht⟩
      rintro rfl
      exact privateRow h (Ne.symm hi) (by simpa [← ht, ← hu] using hbit)
    obtain ⟨x, hxu, hx⟩ := rawSource ha halt (by
      intro r hr
      simp only [heq, negBit, Nat.testBit_or, Bool.or_eq_true]
      exact Or.inl hr)
    obtain ⟨y, hyu, hy⟩ := rawSource hb hblt (by
      intro r hr
      simp only [heq, negBit, Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr hr)
    have bit : (seed x).testBit p.val = true ∨ (seed y).testBit p.val = true := by
      simpa [heq, ← hx, ← hy, Nat.testBit_or] using hp i
    rcases bit with hxP | hyP
    · have e := (only x hxP).resolve_left hxu
      exact ⟨y, by simpa [← hx, ← hy, e] using heq⟩
    · have e := (only y hyP).resolve_left hyu
      exact ⟨x, by simpa [← hx, ← hy, e, Nat.or_comm] using heq⟩
  obtain ⟨i, j, k, hio, hjo, hko, hij, hik, hjk, exhaust⟩ := otherThree o
  obtain ⟨x, hx⟩ := rawOR hio
  obtain ⟨y, hy⟩ := rawOR hjo
  obtain ⟨z, hz⟩ := rawOR hko
  have transport {idx : Fin 4} {t : Fin 11} (eq : q idx = seed v ||| seed t)
      {r : Fin 24} (hru : negBit (seed u) r = true) :
      negBit (q idx) r = negBit (seed t) r := by
    simp only [eq, negBit, Nat.testBit_or]
    change (negBit (seed v) r || negBit (seed t) r) = negBit (seed t) r
    simp [vn hru]
  have pair {a b c : Fin 4} {tx ty : Fin 11}
      (ha : a ≠ c) (hb : b ≠ c) (hc : o ≠ c)
      (ea : q a = seed v ||| seed tx) (eb : q b = seed v ||| seed ty) :
      ∃ r : Fin 24, negBit (seed u) r = true ∧ negBit (seed tx) r = true ∧
        negBit (seed ty) r = true := by
    obtain ⟨r, -, hr⟩ := h.2.2 c
    have ru : negBit (seed u) r = true := by simpa only [hu] using hr o hc
    exact ⟨r, ru, (transport ea ru).symm.trans (hr a ha),
      (transport eb ru).symm.trans (hr b hb)⟩
  obtain ⟨r, ru, rx, ry, rz⟩ := rawExtend u x y z
    (pair hik hjk hko.symm hx hy)
    (pair hij hjk.symm hjo.symm hx hz)
    (pair hij.symm hik.symm hio.symm hy hz)
  obtain ⟨idx, hm⟩ := h.2.1 r
  rcases exhaust idx with rfl | rfl | rfl | rfl
  · simp [← hu, ru] at hm
  · rw [transport hx ru, rx] at hm
    contradiction
  · rw [transport hy ru, ry] at hm
    contradiction
  · rw [transport hz ru, rz] at hm
    contradiction

def exampleFour (i : Fin 4) : Nat :=
  (![seed 9, seed 0 ||| seed 1, seed 0 ||| seed 2, (seed 0 ||| seed 4) ||| seed 10] :
    Fin 4 → Nat) i

theorem productiveFour : Productive exampleFour := by decide +kernel

theorem fourStock :
    ∃ S : Finset Nat, S.card = 4 ∧ ORStock S ∧ ∀ i, exampleFour i ∈ seeds ∪ S := by
  refine ⟨{665719865359, 34359672883, 23622255367, 1088774152999}, ?_, ?_, ?_⟩
  · decide +kernel
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨seed 0, by decide, seed 1, by decide, by decide, by decide, by decide⟩
    · exact ⟨seed 0, by decide, seed 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨seed 0, by decide, seed 4, by decide, by decide, by decide, by decide⟩
    · exact ⟨23622255367, by decide, seed 10, by decide, by decide, by decide, by decide⟩
  · decide +kernel

end PEqualNP.Outside.L_meta_19008.CrossBudget

#print axioms PEqualNP.Outside.L_meta_19008.CrossBudget.noThree
#print axioms PEqualNP.Outside.L_meta_19008.CrossBudget.productiveFour
#print axioms PEqualNP.Outside.L_meta_19008.CrossBudget.fourStock
