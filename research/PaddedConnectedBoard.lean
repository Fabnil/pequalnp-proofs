import BridgeGeometry
import ComponentPorts

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PerfectCover (Triple incident)

noncomputable def paddingRows (B : Finset Triple) (m : ℕ) : Finset Triple :=
  Finset.univ.image (fun k : Fin m => forcedRow B k.val)

noncomputable def padBoard (B : Finset Triple) (m : ℕ) : Finset Triple := B ∪ paddingRows B m

theorem mem_paddingRows (B : Finset Triple) (m : ℕ) {t : Triple} :
    t ∈ paddingRows B m ↔ ∃ k : Fin m, t = forcedRow B k.val := by
  classical
  simp only [paddingRows,Finset.mem_image,Finset.mem_univ,true_and]
  exact exists_congr fun _ => eq_comm

theorem mem_padBoard (B : Finset Triple) (m : ℕ) {t : Triple} :
    t ∈ padBoard B m ↔ t ∈ B ∨ ∃ k : Fin m, t = forcedRow B k.val := by
  rw [padBoard,Finset.mem_union,mem_paddingRows]

theorem old_subset_padBoard (B : Finset Triple) (m : ℕ) : B ⊆ padBoard B m :=
  fun _ ht => (mem_padBoard B m).mpr (.inl ht)

theorem paddingRow_mem (B : Finset Triple) (m : ℕ) (k : Fin m) :
    forcedRow B k.val ∈ padBoard B m :=
  (mem_padBoard B m).mpr (.inr ⟨k,rfl⟩)

theorem paddingRows_card (B : Finset Triple) (m : ℕ) : (paddingRows B m).card = m := by
  classical
  unfold paddingRows
  have injective : Function.Injective (fun k : Fin m => forcedRow B k.val) :=
    (forcedRow_injective B).comp Fin.val_injective
  rw [Finset.card_image_of_injective _ injective]
  simp

theorem padBoard_card (B : Finset Triple) (m : ℕ) : (padBoard B m).card = B.card+m := by
  have disjoint : Disjoint B (paddingRows B m) := by
    apply Finset.disjoint_left.mpr
    intro t old extra
    obtain ⟨k,rfl⟩ := (mem_paddingRows B m).mp extra
    exact forcedRow_not_mem B k.val old
  rw [padBoard,Finset.card_union_of_disjoint disjoint,paddingRows_card]

theorem padBoard_mem_old_of_low {B : Finset Triple} {m : ℕ} {t : Triple}
    (mem : t ∈ padBoard B m) {i : Fin 3} (low : t i < fresh B) : t ∈ B := by
  rcases (mem_padBoard B m).mp mem with old | ⟨k,rfl⟩
  · exact old
  · simp only [forcedRow_apply] at low
    omega

theorem padBoard_row_at_dummy {B : Finset Triple} {m : ℕ} {t : Triple}
    (mem : t ∈ padBoard B m) (k : Fin m) (i : Fin 3) (hit : t i = fresh B+k.val) :
    t = forcedRow B k.val := by
  rcases (mem_padBoard B m).mp mem with old | ⟨j,rfl⟩
  · have low := old_lt_fresh old i
    omega
  · exact congrArg (forcedRow B) (Nat.add_left_cancel hit)

theorem padBoard_added_isolated (B : Finset Triple) (m : ℕ)
    (t : ↥(padBoard B m)) (outside : t.val ∉ B) (i : Fin 3) (u : ↥(padBoard B m))
    (hit : u.val i = t.val i) : u = t := by
  rcases (mem_padBoard B m).mp t.property with old | ⟨k,eq⟩
  · exact (outside old).elim
  · apply Subtype.ext
    exact (padBoard_row_at_dummy u.property k i (hit.trans (congrFun eq i))).trans eq.symm

theorem degreeFiber_padBoard_old (B : Finset Triple) (m : ℕ) (i : Fin 3) (j : ℕ)
    (low : j < fresh B) : degreeFiber (padBoard B m) i j = degreeFiber B i j := by
  ext t
  constructor
  · intro present
    obtain ⟨mem,hit⟩ := mem_degreeFiber.mp present
    exact mem_degreeFiber.mpr ⟨padBoard_mem_old_of_low mem (hit.symm ▸ low),hit⟩
  · intro present
    obtain ⟨mem,hit⟩ := mem_degreeFiber.mp present
    exact mem_degreeFiber.mpr ⟨old_subset_padBoard B m mem,hit⟩

theorem degreeFiber_padBoard_dummy (B : Finset Triple) (m : ℕ) (k : Fin m) (i : Fin 3) :
    degreeFiber (padBoard B m) i (fresh B+k.val) = {forcedRow B k.val} := by
  classical
  ext t
  constructor
  · intro present
    obtain ⟨mem,hit⟩ := mem_degreeFiber.mp present
    exact Finset.mem_singleton.mpr (padBoard_row_at_dummy mem k i hit)
  · intro present
    obtain rfl := Finset.mem_singleton.mp present
    exact mem_degreeFiber.mpr ⟨paddingRow_mem B m k,rfl⟩

theorem padBoard_degree (B : Finset Triple) (m : ℕ)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) :
    ∀ i j, (degreeFiber (padBoard B m) i j).card ≤ 3 := by
  intro i j
  by_cases low : j < fresh B
  · rw [degreeFiber_padBoard_old B m i j low]
    exact degree i j
  · have small : (degreeFiber (padBoard B m) i j).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro t ht u hu
      obtain ⟨mem,hit⟩ := mem_degreeFiber.mp ht
      obtain ⟨umem,uhit⟩ := mem_degreeFiber.mp hu
      rcases (mem_padBoard B m).mp mem with old | ⟨k,rfl⟩
      · exact False.elim (low (hit ▸ old_lt_fresh old i))
      · exact (padBoard_row_at_dummy umem k i (uhit.trans hit.symm)).symm
    exact small.trans (by decide)

theorem padBoard_reach_old {B : Finset Triple} {m : ℕ} {x y : Triple}
    (old : x ∈ B) (path : RowReach (padBoard B m) x y) : y ∈ B ∧ RowReach B x y := by
  induction path with
  | refl => exact ⟨old,.refl⟩
  | tail _ step ih =>
    obtain ⟨_,next,i,shared⟩ := step
    have mem := padBoard_mem_old_of_low next (shared ▸ old_lt_fresh ih.1 i)
    exact ⟨mem,ih.2.tail ⟨ih.1,mem,i,shared⟩⟩

theorem padBoard_reach_dummy {B : Finset Triple} {m : ℕ} {y : Triple} (k : Fin m)
    (path : RowReach (padBoard B m) (forcedRow B k.val) y) : y = forcedRow B k.val := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨_,next,i,shared⟩ := step
    exact padBoard_row_at_dummy next k i (shared.symm.trans (congrFun ih i))

private theorem next_ne_self {l : ℕ} (j : Fin (l+2)) : j+1 ≠ j := by
  intro eq
  have one_eq_zero : (1 : Fin (l+2)) = 0 := add_left_cancel
    (show j+1=j+0 by rwa [add_zero])
  have value := congrArg Fin.val one_eq_zero
  change 1 % (l+2) = 0 at value
  rw [Nat.mod_eq_of_lt (show 1 < l+2 by omega)] at value
  omega

theorem padBoard_noShort (B : Finset Triple) (m : ℕ) {h : ℕ} (long : NoShort h B) :
    NoShort h (padBoard B m) := by
  intro l cap obstruction
  obtain ⟨e,a,rows,labels,cycle⟩ := obstruction
  apply long l cap
  refine ⟨e,a,rows,labels,fun j => ⟨?_,(cycle j).2⟩⟩
  rcases (mem_padBoard B m).mp (cycle j).1 with old | ⟨k,eq⟩
  · exact old
  · exfalso
    have shared : e (j+1) (a j).1 = fresh B+k.val := by
      rw [(cycle j).2.2,← (cycle j).2.1,eq,forcedRow_apply]
    have same := padBoard_row_at_dummy (cycle (j+1)).1 k (a j).1 shared
    exact next_ne_self j (rows (same.trans eq.symm))

/-- Append one port at bank zero for each isolated row. -/
def paddedPorts (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin c → Label) :
    Fin (c+m) → Label :=
  Fin.addCases port (fun j : Fin m => (0,fresh B+j.val))

@[simp] theorem paddedPorts_left (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin c → Label)
    (i : Fin c) : paddedPorts B m port (i.castAdd m) = port i := by
  simp [paddedPorts]

@[simp] theorem paddedPorts_right (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin c → Label)
    (i : Fin m) : paddedPorts B m port (Fin.natAdd c i) = (0,fresh B+i.val) := by
  simp [paddedPorts]

private theorem paddedPorts_occurs (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i)) : ∀ i, incident (padBoard B m) (paddedPorts B m port i) := by
  intro i
  refine Fin.addCases (motive := fun j => incident (padBoard B m) (paddedPorts B m port j)) ?_ ?_ i
  · intro j
    rw [paddedPorts_left]
    obtain ⟨t,ht,hit⟩ := occurs j
    exact ⟨t,old_subset_padBoard B m ht,hit⟩
  · intro j
    rw [paddedPorts_right]
    exact ⟨_,paddingRow_mem B m j,rfl⟩

private theorem paddedPorts_slack (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i))
    (slack : ∀ i, (degreeFiber B (port i).1 (port i).2).card ≤ 2) :
    ∀ i, (degreeFiber (padBoard B m) (paddedPorts B m port i).1 (paddedPorts B m port i).2).card ≤ 2 := by
  intro i
  refine Fin.addCases (motive := fun j =>
    (degreeFiber (padBoard B m) (paddedPorts B m port j).1 (paddedPorts B m port j).2).card ≤ 2) ?_ ?_ i
  · intro j
    rw [paddedPorts_left,degreeFiber_padBoard_old B m _ _ (port_lt_fresh (occurs j))]
    exact slack j
  · intro j
    rw [paddedPorts_right,degreeFiber_padBoard_dummy B m j 0,Finset.card_singleton]
    decide

private theorem paddedPorts_cover (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin c → Label)
    (covers : PortsCover B port) : PortsCover (padBoard B m) (paddedPorts B m port) := by
  intro x mem
  rcases (mem_padBoard B m).mp mem with old | ⟨j,rfl⟩
  · obtain ⟨j,y,hy,hit,path⟩ := covers x old
    exact ⟨j.castAdd m,y,old_subset_padBoard B m hy,by simpa only [paddedPorts_left] using hit,
      rowReach_mono (old_subset_padBoard B m) path⟩
  · exact ⟨Fin.natAdd c j,_,mem,by simp only [paddedPorts_right,forcedRow_apply],.refl⟩

private theorem paddedPort_fiber_cases (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i)) (x : Triple) (mem : x ∈ padBoard B m) (i : Fin (c+m))
    (hit : x (paddedPorts B m port i).1 = (paddedPorts B m port i).2) :
    (∃ k : Fin c, i = k.castAdd m ∧ x ∈ B ∧ x (port k).1 = (port k).2) ∨
      (∃ k : Fin m, i = Fin.natAdd c k ∧ x = forcedRow B k.val) := by
  revert hit
  refine Fin.addCases (motive := fun j =>
    x (paddedPorts B m port j).1 = (paddedPorts B m port j).2 →
      (∃ k : Fin c, j = k.castAdd m ∧ x ∈ B ∧ x (port k).1 = (port k).2) ∨
      (∃ k : Fin m, j = Fin.natAdd c k ∧ x = forcedRow B k.val)) ?_ ?_ i
  · intro k hit
    rw [paddedPorts_left] at hit
    exact .inl ⟨k,rfl,padBoard_mem_old_of_low mem (hit.symm ▸ port_lt_fresh (occurs k)),hit⟩
  · intro k hit
    rw [paddedPorts_right] at hit
    exact .inr ⟨k,rfl,padBoard_row_at_dummy mem k 0 hit⟩

private theorem paddedPorts_separated (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i)) (separated : PortsSeparated B port) :
    PortsSeparated (padBoard B m) (paddedPorts B m port) := by
  intro i j distinct x hx y hy first second path
  rcases paddedPort_fiber_cases B m port occurs x hx i first with ⟨k,rfl,oldX,oldFirst⟩ | ⟨k,rfl,rfl⟩
  · rcases paddedPort_fiber_cases B m port occurs y hy j second with ⟨l,rfl,oldY,oldSecond⟩ | ⟨l,rfl,rfl⟩
    · exact separated k l (fun eq => distinct (congrArg (Fin.castAdd m) eq))
        x oldX y oldY oldFirst oldSecond (padBoard_reach_old oldX path).2
    · exact forcedRow_not_mem B l.val (padBoard_reach_old oldX path).1
  · rcases paddedPort_fiber_cases B m port occurs y hy j second with ⟨l,rfl,oldY,_⟩ | ⟨l,rfl,rfl⟩
    · exact forcedRow_not_mem B k.val (padBoard_reach_old oldY (rowReach_symm path)).1
    · have same := forcedRow_injective B (padBoard_reach_dummy k path).symm
      exact distinct (congrArg (Fin.natAdd c) (Fin.ext same))

theorem padded_ports_properties (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i))
    (slack : ∀ i, (degreeFiber B (port i).1 (port i).2).card ≤ 2)
    (separated : PortsSeparated B port) (covers : PortsCover B port) :
    (∀ i, incident (padBoard B m) (paddedPorts B m port i)) ∧ Function.Injective (paddedPorts B m port) ∧
      (∀ i, (degreeFiber (padBoard B m) (paddedPorts B m port i).1 (paddedPorts B m port i).2).card ≤ 2) ∧
      PortsSeparated (padBoard B m) (paddedPorts B m port) ∧
      PortsCover (padBoard B m) (paddedPorts B m port) := by
  have present := paddedPorts_occurs B m port occurs
  have independent := paddedPorts_separated B m port occurs separated
  refine ⟨present,?_,paddedPorts_slack B m port occurs slack,independent,paddedPorts_cover B m port covers⟩
  intro i j eq
  by_contra distinct
  obtain ⟨x,hx,hit⟩ := present i
  have also : x (paddedPorts B m port j).1 = (paddedPorts B m port j).2 := by rwa [← eq]
  exact independent i j distinct x hx x hx hit also .refl

theorem exists_padded_ports (B : Finset Triple) (m : ℕ) (spare : HasSpareComponents B) :
    ∃ (c : ℕ) (port : Fin (c+m) → Label), c ≤ B.card ∧
      (∀ i, incident (padBoard B m) (port i)) ∧ Function.Injective port ∧
      (∀ i, (degreeFiber (padBoard B m) (port i).1 (port i).2).card ≤ 2) ∧
      PortsSeparated (padBoard B m) port ∧ PortsCover (padBoard B m) port := by
  obtain ⟨c,port,count,occurs,_,slack,separated,covers⟩ := component_ports_exists B spare
  exact ⟨c,paddedPorts B m port,count,padded_ports_properties B m port occurs slack separated covers⟩

theorem old_subset_paddedConnected (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin (c+m) → Label) :
    B ⊆ extendBoard (padBoard B m) port :=
  (old_subset_padBoard B m).trans (old_subset_extend (padBoard B m) port)

theorem paddedConnected_card (B : Finset Triple) (m : ℕ) {c : ℕ} (port : Fin (c+m) → Label)
    (occurs : ∀ i, incident (padBoard B m) (port i)) :
    (extendBoard (padBoard B m) port).card = B.card+2*c+1+3*m := by
  rw [extendBoard_card _ _ occurs,padBoard_card]
  omega

theorem paddedConnected_geometry (B : Finset Triple) (m : ℕ) {c h : ℕ} (port : Fin (c+m) → Label)
    (occurs : ∀ i, incident (padBoard B m) (port i)) (distinct : Function.Injective port)
    (slack : ∀ i, (degreeFiber (padBoard B m) (port i).1 (port i).2).card ≤ 2)
    (separated : PortsSeparated (padBoard B m) port) (covers : PortsCover (padBoard B m) port)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (long : NoShort h B) :
    BoardConnected (extendBoard (padBoard B m) port) ∧ NoShort h (extendBoard (padBoard B m) port) ∧
      (∀ i j, (degreeFiber (extendBoard (padBoard B m) port) i j).card ≤ 3) :=
  ⟨extendBoard_connected _ port covers,extendBoard_noShort _ port occurs separated (padBoard_noShort B m long),
    extendBoard_degree _ port occurs distinct slack (padBoard_degree B m degree)⟩

end PEqualNP.ResolutionCover.ConnectedGap
