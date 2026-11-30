import BoardConnectivity

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple incident perfectCNF matchingFiber mem_matchingFiber)
open Polytope (point weightedScore)
open BinaryWeights (enabled oneTwoProbe)
open scoped BigOperators

def fresh (B : Finset Triple) : ℕ :=
  B.sup (fun t => (Finset.univ : Finset (Fin 3)).sup t) + 1

theorem old_lt_fresh {B : Finset Triple} {t : Triple} (mem : t ∈ B) (i : Fin 3) :
    t i < fresh B :=
  Nat.lt_succ_of_le ((Finset.le_sup (f := t) (Finset.mem_univ i)).trans (Finset.le_sup mem))

theorem port_lt_fresh {B : Finset Triple} {p : Label} (used : incident B p) : p.2 < fresh B := by
  obtain ⟨t, ht, same⟩ := used
  exact same ▸ old_lt_fresh ht p.1

def leftBank (a : Fin 3) : Fin 3 := a + 1
def rightBank (a : Fin 3) : Fin 3 := a + 2

theorem leftBank_ne (a : Fin 3) : leftBank a ≠ a := by fin_cases a <;> decide
theorem rightBank_ne (a : Fin 3) : rightBank a ≠ a := by fin_cases a <;> decide
theorem leftBank_ne_rightBank (a : Fin 3) : leftBank a ≠ rightBank a := by fin_cases a <;> decide

theorem bank_cases (a i : Fin 3) : i = a ∨ i = leftBank a ∨ i = rightBank a := by
  fin_cases a <;> fin_cases i <;> decide

private theorem exists_bank_away (a b : Fin 3) : ∃ i : Fin 3, i ≠ a ∧ i ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

def forcedRow (B : Finset Triple) (k : ℕ) : Triple := fun _ => fresh B + k

@[simp] theorem forcedRow_apply (B : Finset Triple) (k : ℕ) (i : Fin 3) :
    forcedRow B k i = fresh B + k := rfl

theorem forcedRow_injective (B : Finset Triple) : Function.Injective (forcedRow B) := by
  intro k l same
  exact Nat.add_left_cancel (congrFun same 0)

def connectorRow (B : Finset Triple) {c : ℕ} (port : Fin c → Label) (k : Fin c) : Triple :=
  fun i => if i = (port k).1 then (port k).2
    else if i = leftBank (port k).1 then fresh B + k.val else fresh B + k.val + 1

variable {c : ℕ} (B : Finset Triple) (port : Fin c → Label)

theorem connector_at_port (k : Fin c) : connectorRow B port k (port k).1 = (port k).2 := by
  simp [connectorRow]

theorem connector_at_left (k : Fin c) :
    connectorRow B port k (leftBank (port k).1) = fresh B + k.val := by
  simp [connectorRow, leftBank_ne]

theorem connector_at_right (k : Fin c) :
    connectorRow B port k (rightBank (port k).1) = fresh B + k.val + 1 := by
  simp [connectorRow, rightBank_ne, (leftBank_ne_rightBank _).symm]

theorem connector_lt_fresh_iff (occurs : ∀ k, incident B (port k)) (k : Fin c) (i : Fin 3) :
    connectorRow B port k i < fresh B ↔ i = (port k).1 := by
  rcases bank_cases (port k).1 i with rfl | rfl | rfl
  · rw [connector_at_port]
    exact ⟨fun _ => rfl, fun _ => port_lt_fresh (occurs k)⟩
  · rw [connector_at_left]
    simp only [leftBank_ne, iff_false]
    omega
  · rw [connector_at_right]
    simp only [rightBank_ne, iff_false]
    omega

theorem connector_coord_old_iff (occurs : ∀ k, incident B (port k)) (k : Fin c)
    (i : Fin 3) (j : ℕ) (low : j < fresh B) :
    connectorRow B port k i = j ↔ port k = (i,j) := by
  constructor
  · intro atLabel
    have small : connectorRow B port k i < fresh B := by rwa [atLabel]
    have bank : i = (port k).1 := (connector_lt_fresh_iff B port occurs k i).mp small
    subst i
    rw [connector_at_port] at atLabel
    exact Prod.ext rfl atLabel
  · intro hit
    have bank : (port k).1 = i := congrArg Prod.fst hit
    have label : (port k).2 = j := congrArg Prod.snd hit
    rw [← bank, connector_at_port, label]

theorem connector_coord_fresh_iff (occurs : ∀ k, incident B (port k)) (k : Fin c)
    (i : Fin 3) (a : ℕ) :
    connectorRow B port k i = fresh B + a ↔
      (i = leftBank (port k).1 ∧ k.val = a) ∨ (i = rightBank (port k).1 ∧ k.val + 1 = a) := by
  rcases bank_cases (port k).1 i with rfl | rfl | rfl
  · rw [connector_at_port]
    have low := port_lt_fresh (occurs k)
    have impossible : (port k).2 ≠ fresh B + a := by omega
    simp [impossible, (leftBank_ne _).symm, (rightBank_ne _).symm]
  · rw [connector_at_left]
    simp only [leftBank_ne_rightBank, false_and, or_false, true_and]
    omega
  · rw [connector_at_right]
    simp only [(leftBank_ne_rightBank _).symm, false_and, false_or, true_and]
    omega

theorem connectorRow_injective (occurs : ∀ k, incident B (port k)) :
    Function.Injective (connectorRow B port) := by
  intro k l same
  have low : connectorRow B port l (port k).1 < fresh B := by
    rw [← same, connector_at_port]
    exact port_lt_fresh (occurs k)
  have bank := (connector_lt_fresh_iff B port occurs l (port k).1).mp low
  have index := congrFun same (leftBank (port k).1)
  rw [connector_at_left B port k, bank, connector_at_left B port l] at index
  exact Fin.ext (Nat.add_left_cancel index)

theorem forcedRow_not_mem (k : ℕ) : forcedRow B k ∉ B := by
  intro mem
  have h := old_lt_fresh mem (0 : Fin 3)
  simp only [forcedRow_apply] at h
  omega

theorem connectorRow_not_mem (k : Fin c) : connectorRow B port k ∉ B := by
  intro mem
  have h := old_lt_fresh mem (leftBank (port k).1)
  rw [connector_at_left] at h
  omega

theorem connectorRow_ne_forcedRow (k : Fin c) (a : ℕ) :
    connectorRow B port k ≠ forcedRow B a := by
  intro same
  have hLeft := congrFun same (leftBank (port k).1)
  have hRight := congrFun same (rightBank (port k).1)
  rw [connector_at_left, forcedRow_apply] at hLeft
  rw [connector_at_right, forcedRow_apply] at hRight
  omega

noncomputable def forcedRows (c : ℕ) : Finset Triple := by
  classical
  exact Finset.univ.image (fun k : Fin (c+1) => forcedRow B k.val)

noncomputable def connectorRows : Finset Triple := by
  classical
  exact Finset.univ.image (connectorRow B port)

noncomputable def extendBoard : Finset Triple := by
  classical
  exact B ∪ forcedRows B c ∪ connectorRows B port

theorem mem_forcedRows {t : Triple} :
    t ∈ forcedRows B c ↔ ∃ k : Fin (c+1), t = forcedRow B k.val := by
  classical
  simp only [forcedRows, Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun _ => eq_comm

theorem mem_connectorRows {t : Triple} :
    t ∈ connectorRows B port ↔ ∃ k : Fin c, t = connectorRow B port k := by
  classical
  simp only [connectorRows, Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun _ => eq_comm

theorem mem_extendBoard {t : Triple} :
    t ∈ extendBoard B port ↔ t ∈ B ∨ (∃ k : Fin (c+1), t = forcedRow B k.val) ∨
      (∃ k : Fin c, t = connectorRow B port k) := by
  classical
  simp only [extendBoard, Finset.mem_union, mem_forcedRows, mem_connectorRows, or_assoc]

theorem old_subset_extend : B ⊆ extendBoard B port :=
  fun _ ht => (mem_extendBoard B port).mpr (.inl ht)

theorem forcedRow_mem_extend (k : Fin (c+1)) : forcedRow B k.val ∈ extendBoard B port :=
  (mem_extendBoard B port).mpr (.inr (.inl ⟨k, rfl⟩))

theorem connectorRow_mem_extend (k : Fin c) : connectorRow B port k ∈ extendBoard B port :=
  (mem_extendBoard B port).mpr (.inr (.inr ⟨k, rfl⟩))

private theorem old_forced_disjoint : Disjoint B (forcedRows B c) := by
  apply Finset.disjoint_left.mpr
  intro t old forced
  obtain ⟨k, rfl⟩ := (mem_forcedRows B).mp forced
  exact forcedRow_not_mem B k.val old

private theorem union_connector_disjoint :
    Disjoint (B ∪ forcedRows B c) (connectorRows B port) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t atOld link
  obtain ⟨k, rfl⟩ := (mem_connectorRows B port).mp link
  rcases Finset.mem_union.mp atOld with old | forced
  · exact connectorRow_not_mem B port k old
  · obtain ⟨a, same⟩ := (mem_forcedRows B).mp forced
    exact connectorRow_ne_forcedRow B port k a.val same

theorem forcedRows_card (c : ℕ) : (forcedRows B c).card = c + 1 := by
  classical
  unfold forcedRows
  have inj : Function.Injective (fun k : Fin (c+1) => forcedRow B k.val) :=
    (forcedRow_injective B).comp Fin.val_injective
  rw [Finset.card_image_of_injective _ inj]
  simp

theorem connectorRows_card (occurs : ∀ k, incident B (port k)) : (connectorRows B port).card = c := by
  classical
  unfold connectorRows
  rw [Finset.card_image_of_injective _ (connectorRow_injective B port occurs)]
  simp

theorem extendBoard_card (occurs : ∀ k, incident B (port k)) :
    (extendBoard B port).card = B.card + 2*c + 1 := by
  classical
  rw [extendBoard, Finset.card_union_of_disjoint (union_connector_disjoint B port),
    Finset.card_union_of_disjoint (old_forced_disjoint (c := c) B), forcedRows_card,
    connectorRows_card B port occurs]
  omega

theorem incident_extend_labels (occurs : ∀ k, incident B (port k)) (i : Fin 3) (j : ℕ) :
    incident (extendBoard B port) (i,j) ↔
      incident B (i,j) ∨ ∃ k : Fin (c+1), j = fresh B + k.val := by
  constructor
  · rintro ⟨t, ht, label⟩
    rcases (mem_extendBoard B port).mp ht with old | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact .inl ⟨t, old, label⟩
    · exact .inr ⟨k, label.symm⟩
    · change connectorRow B port k i = j at label
      rcases bank_cases (port k).1 i with rfl | rfl | rfl
      · rw [connector_at_port] at label
        have atPort : port k = ((port k).1, j) := Prod.ext rfl label
        exact .inl (atPort ▸ occurs k)
      · rw [connector_at_left] at label
        exact .inr ⟨k.castSucc, label.symm⟩
      · rw [connector_at_right] at label
        exact .inr ⟨k.succ, by simpa [Nat.add_assoc] using label.symm⟩
  · rintro (⟨t, ht, label⟩ | ⟨k, rfl⟩)
    · exact ⟨t, old_subset_extend B port ht, label⟩
    · exact ⟨forcedRow B k.val, forcedRow_mem_extend B port k, rfl⟩

private theorem degreeFiber_union (X Y : Finset Triple) (i : Fin 3) (j : ℕ) :
    degreeFiber (X ∪ Y) i j = degreeFiber X i j ∪ degreeFiber Y i j := by
  classical
  ext t
  simp only [mem_degreeFiber, Finset.mem_union]
  tauto

private theorem degree_forced_le_one (i : Fin 3) (j : ℕ) :
    (degreeFiber (forcedRows B c) i j).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro t ht u hu
  obtain ⟨tmem, tcoord⟩ := mem_degreeFiber.mp ht
  obtain ⟨umem, ucoord⟩ := mem_degreeFiber.mp hu
  obtain ⟨k, rfl⟩ := (mem_forcedRows B).mp tmem
  obtain ⟨l, rfl⟩ := (mem_forcedRows B).mp umem
  have same : k.val = l.val := Nat.add_left_cancel (tcoord.trans ucoord.symm)
  rw [same]

private theorem degree_connector_old_le_one (occurs : ∀ k, incident B (port k))
    (distinct : Function.Injective port) (i : Fin 3) (j : ℕ) (low : j < fresh B) :
    (degreeFiber (connectorRows B port) i j).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro t ht u hu
  obtain ⟨tmem, tcoord⟩ := mem_degreeFiber.mp ht
  obtain ⟨umem, ucoord⟩ := mem_degreeFiber.mp hu
  obtain ⟨k, rfl⟩ := (mem_connectorRows B port).mp tmem
  obtain ⟨l, rfl⟩ := (mem_connectorRows B port).mp umem
  exact congrArg (connectorRow B port) (distinct
    (((connector_coord_old_iff B port occurs k i j low).mp tcoord).trans
    ((connector_coord_old_iff B port occurs l i j low).mp ucoord).symm))

private theorem degree_connector_fresh_le_two (occurs : ∀ k, incident B (port k)) (i : Fin 3) (a : ℕ) :
    (degreeFiber (connectorRows B port) i (fresh B + a)).card ≤ 2 := by
  classical
  let left := (Finset.univ : Finset (Fin c)).filter (fun k => k.val = a)
  let right := (Finset.univ : Finset (Fin c)).filter (fun k => k.val + 1 = a)
  have leftCard : left.card ≤ 1 := Finset.card_le_one.mpr (by
    intro k hk l hl
    exact Fin.ext ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm))
  have rightCard : right.card ≤ 1 := Finset.card_le_one.mpr (by
    intro k hk l hl
    have kh := (Finset.mem_filter.mp hk).2
    have lh := (Finset.mem_filter.mp hl).2
    exact Fin.ext (by omega))
  have subset : degreeFiber (connectorRows B port) i (fresh B + a) ⊆
      (left ∪ right).image (connectorRow B port) := by
    intro t ht
    obtain ⟨mem, coord⟩ := mem_degreeFiber.mp ht
    obtain ⟨k, rfl⟩ := (mem_connectorRows B port).mp mem
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_union.mpr ?_, rfl⟩
    rcases (connector_coord_fresh_iff B port occurs k i a).mp coord with leftHit | rightHit
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, leftHit.2⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rightHit.2⟩)
  exact (Finset.card_le_card subset).trans (Finset.card_image_le.trans
    ((Finset.card_union_le left right).trans (Nat.add_le_add leftCard rightCard)))

theorem extendBoard_degree (occurs : ∀ k, incident B (port k)) (distinct : Function.Injective port)
    (slack : ∀ k, (degreeFiber B (port k).1 (port k).2).card ≤ 2)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (i : Fin 3) (j : ℕ) :
    (degreeFiber (extendBoard B port) i j).card ≤ 3 := by
  classical
  rw [extendBoard, degreeFiber_union, degreeFiber_union]
  by_cases low : j < fresh B
  · have forcedEmpty : degreeFiber (forcedRows B c) i j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨mem, coord⟩ := mem_degreeFiber.mp ht
      obtain ⟨k, rfl⟩ := (mem_forcedRows B).mp mem
      simp only [forcedRow_apply] at coord
      omega
    rw [forcedEmpty, Finset.union_empty]
    by_cases isPort : ∃ k, port k = (i,j)
    · obtain ⟨k, same⟩ := isPort
      have oldCap : (degreeFiber B i j).card ≤ 2 := by simpa only [same] using slack k
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add oldCap (degree_connector_old_le_one B port occurs distinct i j low))
    · have connectorEmpty : degreeFiber (connectorRows B port) i j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨mem, coord⟩ := mem_degreeFiber.mp ht
        obtain ⟨k, rfl⟩ := (mem_connectorRows B port).mp mem
        exact isPort ⟨k, (connector_coord_old_iff B port occurs k i j low).mp coord⟩
      rw [connectorEmpty, Finset.union_empty]
      exact degree i j
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt low)
    have oldEmpty : degreeFiber B i (fresh B + a) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨mem, coord⟩ := mem_degreeFiber.mp ht
      have h := old_lt_fresh mem i
      omega
    rw [oldEmpty, Finset.empty_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (degree_forced_le_one (c := c) B i (fresh B + a)) (degree_connector_fresh_le_two B port occurs i a))

theorem forced_has_private_bank (occurs : ∀ k, incident B (port k)) (k : Fin (c+1)) :
    ∃ i : Fin 3, ∀ t ∈ extendBoard B port, t i = fresh B + k.val → t = forcedRow B k.val := by
  let left : Fin 3 := if h : k.val < c then leftBank (port ⟨k.val,h⟩).1 else 0
  let right : Fin 3 := if h : k.val-1 < c then rightBank (port ⟨k.val-1,h⟩).1 else 0
  obtain ⟨i, awayL, awayR⟩ := exists_bank_away left right
  have excludesLeft (a : Fin c) (same : a.val = k.val) : i ≠ leftBank (port a).1 := by
    have bound : k.val < c := same ▸ a.isLt
    have atIndex : (⟨k.val,bound⟩ : Fin c) = a := Fin.ext same.symm
    simpa only [left, dite_eq_left bound, atIndex] using awayL
  have excludesRight (a : Fin c) (same : a.val+1 = k.val) : i ≠ rightBank (port a).1 := by
    have bound : k.val-1 < c := by have := a.isLt; omega
    have atIndex : (⟨k.val-1,bound⟩ : Fin c) = a := by
      apply Fin.ext
      change k.val-1 = a.val
      omega
    simpa only [right, dite_eq_left bound, atIndex] using awayR
  refine ⟨i, ?_⟩
  intro t present label
  rcases (mem_extendBoard B port).mp present with old | ⟨a,rfl⟩ | ⟨a,rfl⟩
  · have low := old_lt_fresh old i
    omega
  · exact congrArg (forcedRow B) (Nat.add_left_cancel label)
  · rcases (connector_coord_fresh_iff B port occurs a i k.val).mp label with h | h
    · exact (excludesLeft a h.2 h.1).elim
    · exact (excludesRight a h.2 h.1).elim

def oldRow : ↥B ↪ ↥(extendBoard B port) :=
  ⟨fun t => ⟨t.val, old_subset_extend B port t.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun t : ↥(extendBoard B port) => t.val) h)⟩

def forcedVar (k : Fin (c+1)) : ↥(extendBoard B port) :=
  ⟨forcedRow B k.val, forcedRow_mem_extend B port k⟩

def connectorVar (k : Fin c) : ↥(extendBoard B port) :=
  ⟨connectorRow B port k, connectorRow_mem_extend B port k⟩

def restrictFlags (flags : ↥(extendBoard B port) → Bool) : ↥B → Bool :=
  fun t => flags (oldRow B port t)

noncomputable def extendFlags (flags : ↥B → Bool) (t : ↥(extendBoard B port)) : Bool := by
  classical
  exact if ht : t.val ∈ B then flags ⟨t.val, ht⟩ else decide (t.val ∈ forcedRows B c)

@[simp] theorem extendFlags_old (flags : ↥B → Bool) (t : ↥B) :
    extendFlags B port flags (oldRow B port t) = flags t := by
  unfold extendFlags
  rw [dite_eq_left (show (oldRow B port t).val ∈ B from t.property)]
  rfl

theorem extendFlags_forced (flags : ↥B → Bool) (k : Fin (c+1)) :
    extendFlags B port flags (forcedVar B port k) = true := by
  unfold extendFlags
  rw [dite_eq_right (show (forcedVar B port k).val ∉ B from forcedRow_not_mem B k.val)]
  exact decide_eq_true ((mem_forcedRows B).mpr ⟨k,rfl⟩)

theorem extendFlags_connector (flags : ↥B → Bool) (k : Fin c) :
    extendFlags B port flags (connectorVar B port k) = false := by
  unfold extendFlags
  rw [dite_eq_right (show (connectorVar B port k).val ∉ B from connectorRow_not_mem B port k)]
  apply decide_eq_false
  intro mem
  obtain ⟨a, same⟩ := (mem_forcedRows B).mp mem
  exact connectorRow_ne_forcedRow B port k a.val same

@[simp] theorem restrictFlags_extendFlags (flags : ↥B → Bool) :
    restrictFlags B port (extendFlags B port flags) = flags := by
  funext t
  exact extendFlags_old B port flags t

private theorem perfect_iff_unique (flags : ↥B → Bool) :
    Satisfies flags (perfectCNF B) ↔ ∀ (i : Fin 3) (j : ℕ), incident B (i,j) →
      ∃! t : ↥B, t.val i = j ∧ flags t = true := by
  classical
  change Satisfies flags (coverCNF (matchingFiber B) (incident B)) ↔ _
  rw [satisfies_cover_iff]
  constructor
  · intro counts i j present
    have h := counts (i,j)
    rw [ite_eq_left present, Finset.card_eq_one_iff_existsUnique] at h
    simpa only [Finset.mem_filter, mem_matchingFiber] using h
  · intro counts p
    by_cases present : incident B p
    · rw [ite_eq_left present, Finset.card_eq_one_iff_existsUnique]
      rcases p with ⟨i,j⟩
      simpa only [Finset.mem_filter, mem_matchingFiber] using counts i j present
    · rw [ite_eq_right present, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact present ⟨t.val, t.property, mem_matchingFiber.mp (Finset.mem_filter.mp ht).1⟩

theorem forced_in_cover (occurs : ∀ k, incident B (port k))
    {flags : ↥(extendBoard B port) → Bool} (fit : Satisfies flags (perfectCNF (extendBoard B port)))
    (k : Fin (c+1)) : flags (forcedVar B port k) = true := by
  obtain ⟨i, privateBank⟩ := forced_has_private_bank B port occurs k
  have present : incident (extendBoard B port) (i, fresh B+k.val) :=
    ⟨forcedRow B k.val, forcedRow_mem_extend B port k, rfl⟩
  obtain ⟨t, hit, _⟩ := (perfect_iff_unique _ flags).mp fit i _ present
  have same : t = forcedVar B port k := Subtype.ext (privateBank t.val t.property hit.1)
  simpa only [same] using hit.2

theorem connector_out_of_cover (occurs : ∀ k, incident B (port k))
    {flags : ↥(extendBoard B port) → Bool} (fit : Satisfies flags (perfectCNF (extendBoard B port)))
    (k : Fin c) : flags (connectorVar B port k) = false := by
  let i := leftBank (port k).1
  have present : incident (extendBoard B port) (i, fresh B+k.val) :=
    ⟨forcedRow B k.val, forcedRow_mem_extend B port k.castSucc, rfl⟩
  obtain ⟨t, _, alone⟩ := (perfect_iff_unique _ flags).mp fit i _ present
  cases hit : flags (connectorVar B port k) with
  | false => rfl
  | true =>
    have connector := alone (connectorVar B port k) ⟨connector_at_left B port k, hit⟩
    have forced := alone (forcedVar B port k.castSucc) ⟨rfl, forced_in_cover B port occurs fit _⟩
    exact (connectorRow_ne_forcedRow B port k k.val
      (congrArg Subtype.val (connector.trans forced.symm))).elim

private theorem selected_old_mem (flags : ↥(extendBoard B port) → Bool)
    (links : ∀ k, flags (connectorVar B port k) = false) {t : ↥(extendBoard B port)}
    {i : Fin 3} {j : ℕ} (low : j < fresh B) (coord : t.val i = j) (chosen : flags t = true) :
    t.val ∈ B := by
  rcases (mem_extendBoard B port).mp t.property with old | ⟨a, same⟩ | ⟨a, same⟩
  · exact old
  · rw [same, forcedRow_apply] at coord
    omega
  · have eq : t = connectorVar B port a := Subtype.ext same
    rw [eq, links a] at chosen
    cases chosen

private theorem selected_fresh_unique (flags : ↥(extendBoard B port) → Bool)
    (links : ∀ k, flags (connectorVar B port k) = false) {t : ↥(extendBoard B port)}
    {i : Fin 3} (k : Fin (c+1)) (coord : t.val i = fresh B+k.val) (chosen : flags t = true) :
    t = forcedVar B port k := by
  rcases (mem_extendBoard B port).mp t.property with old | ⟨a, same⟩ | ⟨a, same⟩
  · have low := old_lt_fresh old i
    omega
  · rw [same, forcedRow_apply] at coord
    exact Subtype.ext (same.trans (congrArg (forcedRow B) (Nat.add_left_cancel coord)))
  · have eq : t = connectorVar B port a := Subtype.ext same
    rw [eq, links a] at chosen
    cases chosen

theorem satisfies_extendBoard_iff (occurs : ∀ k, incident B (port k))
    (flags : ↥(extendBoard B port) → Bool) :
    Satisfies flags (perfectCNF (extendBoard B port)) ↔
      Satisfies (restrictFlags B port flags) (perfectCNF B) ∧
      (∀ k, flags (forcedVar B port k) = true) ∧
      (∀ k, flags (connectorVar B port k) = false) := by
  constructor
  · intro fit
    have links := connector_out_of_cover B port occurs fit
    refine ⟨(perfect_iff_unique B _).mpr ?_, forced_in_cover B port occurs fit, links⟩
    intro i j present
    have inLarge : incident (extendBoard B port) (i,j) :=
      (incident_extend_labels B port occurs i j).mpr (.inl present)
    obtain ⟨t, ht, alone⟩ := (perfect_iff_unique _ flags).mp fit i j inLarge
    let u : ↥B := ⟨t.val, selected_old_mem B port flags links (port_lt_fresh present) ht.1 ht.2⟩
    have eq : oldRow B port u = t := Subtype.ext rfl
    refine ⟨u, ⟨ht.1, ?_⟩, ?_⟩
    · change flags (oldRow B port u) = true
      rw [eq]
      exact ht.2
    · intro r hr
      apply (oldRow B port).injective
      rw [eq]
      exact alone (oldRow B port r) hr
  · rintro ⟨fit, filled, links⟩
    apply (perfect_iff_unique _ flags).mpr
    intro i j present
    rcases (incident_extend_labels B port occurs i j).mp present with old | ⟨k,rfl⟩
    · obtain ⟨u, hu, alone⟩ := (perfect_iff_unique B _).mp fit i j old
      refine ⟨oldRow B port u, hu, ?_⟩
      intro t ht
      let r : ↥B := ⟨t.val, selected_old_mem B port flags links (port_lt_fresh old) ht.1 ht.2⟩
      have eq : oldRow B port r = t := Subtype.ext rfl
      have property : r.val i = j ∧ restrictFlags B port flags r = true := by
        refine ⟨ht.1, ?_⟩
        change flags (oldRow B port r) = true
        rw [eq]
        exact ht.2
      exact eq.symm.trans (congrArg (oldRow B port) (alone r property))
    · exact ⟨forcedVar B port k, ⟨rfl, filled k⟩,
        fun _ ht => selected_fresh_unique B port flags links k ht.1 ht.2⟩

theorem satisfies_restrictFlags (occurs : ∀ k, incident B (port k))
    {flags : ↥(extendBoard B port) → Bool} (fit : Satisfies flags (perfectCNF (extendBoard B port))) :
    Satisfies (restrictFlags B port flags) (perfectCNF B) :=
  ((satisfies_extendBoard_iff B port occurs flags).mp fit).1

theorem extendFlags_satisfies_iff (occurs : ∀ k, incident B (port k)) (flags : ↥B → Bool) :
    Satisfies (extendFlags B port flags) (perfectCNF (extendBoard B port)) ↔
      Satisfies flags (perfectCNF B) := by
  rw [satisfies_extendBoard_iff B port occurs, restrictFlags_extendFlags]
  exact ⟨fun fit => fit.1, fun fit =>
    ⟨fit, extendFlags_forced B port flags, extendFlags_connector B port flags⟩⟩

theorem extendFlags_restrictFlags (occurs : ∀ k, incident B (port k))
    {flags : ↥(extendBoard B port) → Bool} (fit : Satisfies flags (perfectCNF (extendBoard B port))) :
    extendFlags B port (restrictFlags B port flags) = flags := by
  funext t
  rcases (mem_extendBoard B port).mp t.property with old | ⟨k,same⟩ | ⟨k,same⟩
  · have eq : oldRow B port ⟨t.val,old⟩ = t := Subtype.ext rfl
    rw [← eq, extendFlags_old]
    rfl
  · have eq : t = forcedVar B port k := Subtype.ext same
    rw [eq, extendFlags_forced, forced_in_cover B port occurs fit]
  · have eq : t = connectorVar B port k := Subtype.ext same
    rw [eq, extendFlags_connector, connector_out_of_cover B port occurs fit]

theorem extendBoard_satisfiable_iff (occurs : ∀ k, incident B (port k)) :
    Satisfiable (perfectCNF (extendBoard B port)) ↔ Satisfiable (perfectCNF B) := by
  constructor
  · rintro ⟨flags, fit⟩
    exact ⟨restrictFlags B port flags, satisfies_restrictFlags B port occurs fit⟩
  · rintro ⟨flags, fit⟩
    exact ⟨extendFlags B port flags, (extendFlags_satisfies_iff B port occurs flags).mpr fit⟩

private noncomputable def extendValues {A : Type} (w : ↥B → A) (fill : A)
    (t : ↥(extendBoard B port)) : A := by
  classical
  exact if h : t.val ∈ B then w ⟨t.val,h⟩ else fill

noncomputable def extendWeight (w : ↥B → ℝ) : ↥(extendBoard B port) → ℝ :=
  extendValues B port w 1

noncomputable def extendWires {κ : Type} (wires : ↥B → Bool ⊕ κ) :
    ↥(extendBoard B port) → Bool ⊕ κ := extendValues B port wires (.inl false)

theorem extendWeight_probe {κ : Type} (wires : ↥B → Bool ⊕ κ) (x : κ → Bool) :
    extendWeight B port (oneTwoProbe wires x) = oneTwoProbe (extendWires B port wires) x := by
  classical
  funext t
  by_cases old : t.val ∈ B <;> simp [extendWeight, extendWires, extendValues, old, oneTwoProbe,
    point, enabled] <;> rfl

theorem score_extend (w : ↥B → ℝ) (flags : ↥B → Bool) :
    weightedScore (extendWeight B port w) (point (extendFlags B port flags)) =
      weightedScore w (point flags) + ((c+1 : ℕ) : ℝ) := by
  classical
  let contribution (t : Triple) : ℝ :=
    if old : t ∈ B then w ⟨t,old⟩ * point flags ⟨t,old⟩ else
      if t ∈ forcedRows B c then 1 else 0
  have term (t : ↥(extendBoard B port)) :
      extendWeight B port w t * point (extendFlags B port flags) t = contribution t.val := by
    by_cases old : t.val ∈ B
    · have flag : extendFlags B port flags t = flags ⟨t.val,old⟩ := by
        unfold extendFlags
        rw [dite_eq_left old]
      simp [extendWeight, extendValues, contribution, old, point, flag]
    · by_cases forced : t.val ∈ forcedRows B c <;>
        simp [extendWeight, extendValues, extendFlags, contribution, old, forced, point]
  have oldSum : (∑ t ∈ B, contribution t) = weightedScore w (point flags) := by
    rw [← Finset.sum_coe_sort]
    unfold weightedScore
    apply Finset.sum_congr rfl
    intro t _
    simp [contribution, t.property]
  have forcedSum : (∑ t ∈ forcedRows B c, contribution t) = ((c+1 : ℕ) : ℝ) := by
    calc
      _ = ∑ _t ∈ forcedRows B c, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro t ht
        have notOld : t ∉ B := fun old =>
          Finset.disjoint_left.mp (old_forced_disjoint (c := c) B) old ht
        simp [contribution, ht, notOld]
      _ = _ := by simp [forcedRows_card]
  have linkSum : (∑ t ∈ connectorRows B port, contribution t) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have disjoint := Finset.disjoint_left.mp (union_connector_disjoint B port)
    have notOld : t ∉ B := fun old => disjoint (Finset.mem_union.mpr (.inl old)) ht
    have notForced : t ∉ forcedRows B c := fun forced => disjoint (Finset.mem_union.mpr (.inr forced)) ht
    simp [contribution, notOld, notForced]
  calc
    _ = ∑ t : ↥(extendBoard B port), contribution t.val := Finset.sum_congr rfl (fun t _ => term t)
    _ = ∑ t ∈ extendBoard B port, contribution t := Finset.sum_coe_sort _ _
    _ = _ := by
      rw [extendBoard, Finset.sum_union (union_connector_disjoint B port),
        Finset.sum_union (old_forced_disjoint (c := c) B), oldSum, forcedSum, linkSum, add_zero]

theorem score_extend_probe {κ : Type} (wires : ↥B → Bool ⊕ κ) (x : κ → Bool) (flags : ↥B → Bool) :
    weightedScore (oneTwoProbe (extendWires B port wires) x) (point (extendFlags B port flags)) =
      weightedScore (oneTwoProbe wires x) (point flags) + ((c+1 : ℕ) : ℝ) := by
  rw [← extendWeight_probe]
  exact score_extend B port _ flags

end PEqualNP.ResolutionCover.ConnectedGap
