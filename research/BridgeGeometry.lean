import BridgeRows

namespace PEqualNP.ResolutionCover.ConnectedGap

open PerfectCover (Triple incident)
open PEqualNP.Outside.L_meta_61145 (NoShort)

/-- Consecutive row steps give a path along any finite line of rows. -/
theorem rowReach_fin_line {B : Finset Triple} {n : ℕ} (row : Fin (n+1) → Triple)
    (next : ∀ i : Fin n, RowStep B (row i.castSucc) (row i.succ)) :
    ∀ i, RowReach B (row 0) (row i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact .refl
  | succ j ih => exact ih.tail (next j)

private theorem cyclic_next_ne {l : ℕ} (i : Fin (l+2)) : i+1 ≠ i := by
  intro h
  have eq : (1 : Fin (l+2)) = 0 := add_left_cancel
    (show i+1=i+0 by rwa [add_zero])
  have value := congrArg Fin.val eq
  change 1 % (l+2) = 0 at value
  rw [Nat.mod_eq_of_lt (show 1 < l+2 by omega)] at value
  omega

/-- The two edges of a simple incidence cycle at one row use different banks.
The rest of the cycle gives a path avoiding that row. -/
private theorem cycle_bypasses {B : Finset Triple} {r : Triple} {l : ℕ}
    (e : Fin (l+2) → Triple) (a : Fin (l+2) → Label)
    (rows : Function.Injective e) (labels : Function.Injective a)
    (cycle : ∀ j, e j ∈ B ∧ e j (a j).1 = (a j).2 ∧ e (j+1) (a j).1 = (a j).2)
    (visits : ∃ j, e j = r) :
    ∃ x y : Triple, ∃ i j : Fin 3, i ≠ j ∧ x ∈ B.erase r ∧ y ∈ B.erase r ∧
      r i = x i ∧ r j = y j ∧ RowReach (B.erase r) x y := by
  classical
  obtain ⟨start, hit⟩ := visits
  have other : ∃ j, e j ≠ r :=
    ⟨start+1, fun he => cyclic_next_ne start (rows (he.trans hit.symm))⟩
  obtain ⟨n,run,left,right,_,_,left_step,right_step,run_step,on_run,off_left,off_right,
    distinct⟩ := PEqualNP.Outside.L_meta_61145.CycleRun.extract (fun j => e j ≠ r)
      other ⟨start, fun err => err hit⟩
  let last := run (Fin.last n)
  have ends_left : e left = r := by
    by_contra err
    exact off_left err
  have ends_right : e right = r := by
    by_contra err
    exact off_right err
  have avoid (j : Fin (n+1)) : e (run j) ∈ B.erase r :=
    Finset.mem_erase.mpr ⟨on_run j, (cycle (run j)).1⟩
  have at_left : r (a left).1 = (a left).2 := by
    rw [← ends_left]
    exact (cycle left).2.1
  have at_right : r (a last).1 = (a last).2 := by
    rw [← ends_right, ← right_step]
    exact (cycle last).2.2
  have banks : (a left).1 ≠ (a last).1 := by
    intro eq
    apply distinct
    apply labels
    apply Prod.ext eq
    rw [← at_left, ← at_right, eq]
  have from_left : r (a left).1 = e (run 0) (a left).1 := by
    rw [at_left, ← left_step, (cycle left).2.2]
  have from_right : r (a last).1 = e last (a last).1 :=
    at_right.trans (cycle last).2.1.symm
  have along (j : Fin n) : RowStep (B.erase r) (e (run j.castSucc)) (e (run j.succ)) := by
    have h := cycle (run j.castSucc)
    refine ⟨avoid _, avoid _, (a (run j.castSucc)).1, ?_⟩
    rw [← run_step j]
    exact h.2.1.trans h.2.2.symm
  exact ⟨_, _, _, _, banks, avoid 0, avoid _, from_left, from_right,
    rowReach_fin_line (fun j => e (run j)) along (Fin.last n)⟩

/-- Inserting a row preserves the cycle bound when its distinct banks meet
different components. -/
theorem noShort_insert_of_separated {h : ℕ} {B : Finset Triple} {r : Triple}
    (long : NoShort h B) (new_row : r ∉ B)
    (separate : ∀ x∈B, ∀ y∈B, ∀ i j : Fin 3, i ≠ j →
      r i = x i → r j = y j → ¬ RowReach B x y) :
    NoShort h (insert r B) := by
  classical
  intro l cap obstruction
  obtain ⟨e,a,rows,labels,cycle⟩ := obstruction
  by_cases hit : ∃ j, e j = r
  · obtain ⟨x,y,i,j,distinct,hx,hy,xi,yj,path⟩ := cycle_bypasses e a rows labels cycle hit
    rw [Finset.erase_insert new_row] at hx hy path
    exact separate x hx y hy i j distinct xi yj path
  · apply long l cap
    refine ⟨e,a,rows,labels,fun k => ⟨?_,(cycle k).2⟩⟩
    rcases Finset.mem_insert.mp (cycle k).1 with eq | old
    · exact False.elim (hit ⟨k,eq⟩)
    · exact old

private theorem reach_connector_left (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (k : Fin c) : RowReach (extendBoard B port) (forcedRow B k.val) (connectorRow B port k) :=
  rowReach_of_shared (forcedRow_mem_extend B port k.castSucc) (connectorRow_mem_extend B port k)
    (connector_at_left B port k).symm

private theorem reach_connector_right (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (k : Fin c) : RowReach (extendBoard B port) (connectorRow B port k) (forcedRow B k.succ.val) :=
  rowReach_of_shared (connectorRow_mem_extend B port k) (forcedRow_mem_extend B port k.succ)
    (connector_at_right B port k)

private theorem reach_forced_rows (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (k : Fin (c+1)) : RowReach (extendBoard B port) (forcedRow B 0) (forcedRow B k.val) := by
  induction k using Fin.induction with
  | zero => exact .refl
  | succ k ih => exact ih.trans ((reach_connector_left B port k).trans (reach_connector_right B port k))

/-- One port from every old component suffices to make the extension connected. -/
theorem extendBoard_connected (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (covers : PortsCover B port) : BoardConnected (extendBoard B port) := by
  have from_start (x : Triple) (hx : x ∈ extendBoard B port) :
      RowReach (extendBoard B port) (forcedRow B 0) x := by
    rcases (mem_extendBoard (B := B) (port := port) (t := x)).mp hx with old | ⟨k,rfl⟩ | ⟨k,rfl⟩
    · obtain ⟨k,y,hy,hit,path⟩ := covers x old
      have from_port : RowReach (extendBoard B port) (connectorRow B port k) y :=
        rowReach_of_shared (connectorRow_mem_extend B port k) (old_subset_extend B port hy)
          ((connector_at_port B port k).trans hit.symm)
      exact (reach_forced_rows B port k.castSucc).trans
        ((reach_connector_left B port k).trans
          (from_port.trans (rowReach_mono (old_subset_extend B port) (rowReach_symm path))))
    · exact reach_forced_rows B port k
    · exact (reach_forced_rows B port k.castSucc).trans (reach_connector_left B port k)
  exact ⟨⟨forcedRow B 0,forcedRow_mem_extend B port (0 : Fin (c+1))⟩,
    fun x hx y hy => (rowReach_symm (from_start x hx)).trans (from_start y hy)⟩

private def labelReach (B : Finset Triple) (p q : Label) : Prop :=
  ∃ x∈B, ∃ y∈B, x p.1 = p.2 ∧ y q.1 = q.2 ∧ RowReach B x y

private theorem labelReach_same_row {B : Finset Triple} {x : Triple}
    (hx : x ∈ B) (i j : Fin 3) (q : Label) :
    labelReach B (i,x i) q ↔ labelReach B (j,x j) q := by
  have transport {u v : Fin 3} : labelReach B (u,x u) q → labelReach B (v,x v) q := by
    rintro ⟨y,hy,z,hz,hit,second,path⟩
    exact ⟨x,hx,z,hz,rfl,second,(rowReach_of_shared hx hy (i := u) hit.symm).trans path⟩
  exact ⟨transport,transport⟩

private theorem labelReach_ports_iff (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i)) (separated : PortsSeparated B port) (i j : Fin c) :
    labelReach B (port i) (port j) ↔ i = j := by
  constructor
  · rintro ⟨x,hx,y,hy,hxPort,hyPort,path⟩
    by_contra distinct
    exact separated i j distinct x hx y hy hxPort hyPort path
  · rintro rfl
    obtain ⟨x,hx,hit⟩ := occurs i
    exact ⟨x,hx,x,hx,hit,hit,.refl⟩

/-- After removing connector j, distinguish the left chain, j's component,
and the right chain by coloring their labels. -/
private noncomputable def bridgeColor (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (j : Fin c) (p : Label) : Fin 3 := by
  classical
  exact if p.2 < fresh B then
    if ∃ k : Fin c, k < j ∧ labelReach B p (port k) then 0
    else if labelReach B p (port j) then 1 else 2
  else if p.2 ≤ fresh B+j.val then 0 else 2

private theorem bridgeColor_old {B : Finset Triple} {c : ℕ} (port : Fin c → Label) (j : Fin c)
    {x : Triple} (hx : x ∈ B) (i k : Fin 3) :
    bridgeColor B port j (i,x i) = bridgeColor B port j (k,x k) := by
  classical
  have before : (∃ n : Fin c, n < j ∧ labelReach B (i,x i) (port n)) ↔
      (∃ n : Fin c, n < j ∧ labelReach B (k,x k) (port n)) :=
    exists_congr fun n => and_congr_right' (labelReach_same_row hx i k (port n))
  simp [bridgeColor,old_lt_fresh hx i,old_lt_fresh hx k,before,labelReach_same_row hx i k (port j)]

private theorem bridgeColor_port (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i)) (separated : PortsSeparated B port) (j k : Fin c) :
    bridgeColor B port j (port k) = if k < j then 0 else if k = j then 1 else 2 := by
  classical
  have old : (port k).2 < fresh B := port_lt_fresh (occurs k)
  have before : (∃ n : Fin c, n < j ∧ labelReach B (port k) (port n)) ↔ k < j := by
    simp only [labelReach_ports_iff B port occurs separated]
    exact ⟨fun ⟨n,hn,eq⟩ => eq.symm ▸ hn, fun hk => ⟨k,hk,rfl⟩⟩
  simp only [bridgeColor,old,ite_true,before]
  simp only [labelReach_ports_iff B port occurs separated]

private theorem bridgeColor_fresh (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (j : Fin c) (i : Fin 3) (n : ℕ) :
    bridgeColor B port j (i,fresh B+n) = if n ≤ j.val then 0 else 2 := by
  classical
  have high : ¬ fresh B+n < fresh B := by omega
  have side : fresh B+n ≤ fresh B+j.val ↔ n ≤ j.val := by omega
  simp [bridgeColor,high,side]

private theorem bridgeColor_at_port (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i)) (separated : PortsSeparated B port) (j k : Fin c) :
    bridgeColor B port j ((port k).1, connectorRow B port k (port k).1) =
      if k < j then 0 else if k = j then 1 else 2 := by
  rw [connector_at_port]
  exact bridgeColor_port B port occurs separated j k

private theorem bridgeColor_at_left (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (j k : Fin c) :
    bridgeColor B port j (leftBank (port k).1, connectorRow B port k (leftBank (port k).1)) =
      if k.val ≤ j.val then 0 else 2 := by
  rw [connector_at_left,bridgeColor_fresh]

private theorem bridgeColor_at_right (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (j k : Fin c) :
    bridgeColor B port j (rightBank (port k).1, connectorRow B port k (rightBank (port k).1)) =
      if k.val+1 ≤ j.val then 0 else 2 := by
  rw [connector_at_right,Nat.add_assoc,bridgeColor_fresh]

private theorem bridgeColor_other_connector (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i)) (separated : PortsSeparated B port)
    (j k : Fin c) (distinct : k ≠ j) (i : Fin 3) :
    bridgeColor B port j (i,connectorRow B port k i) = if k < j then 0 else 2 := by
  classical
  have unequal : k.val ≠ j.val := fun eq => distinct (Fin.ext eq)
  have left_before : k.val ≤ j.val ↔ k < j := by
    change k.val ≤ j.val ↔ k.val < j.val
    omega
  have right_before : k.val+1 ≤ j.val ↔ k < j := by
    change k.val+1 ≤ j.val ↔ k.val < j.val
    omega
  rcases bank_cases (port k).1 i with eq | eq | eq
  · simp only [eq,bridgeColor_at_port B port occurs separated,distinct,ite_false]
  · simp only [eq,bridgeColor_at_left,left_before]
  · simp only [eq,bridgeColor_at_right,right_before]

private theorem bridgeColor_connector_injective (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i)) (separated : PortsSeparated B port) (j : Fin c) :
    Function.Injective (fun i : Fin 3 => bridgeColor B port j (i,connectorRow B port j i)) := by
  have at_port : bridgeColor B port j ((port j).1,connectorRow B port j (port j).1) = 1 := by
    rw [bridgeColor_at_port B port occurs separated]
    simp
  have at_left : bridgeColor B port j
      (leftBank (port j).1,connectorRow B port j (leftBank (port j).1)) = 0 := by
    rw [bridgeColor_at_left]
    simp
  have at_right : bridgeColor B port j
      (rightBank (port j).1,connectorRow B port j (rightBank (port j).1)) = 2 := by
    rw [bridgeColor_at_right]
    simp
  intro i k eq
  change bridgeColor B port j (i,connectorRow B port j i) =
    bridgeColor B port j (k,connectorRow B port j k) at eq
  rcases bank_cases (port j).1 i with hi | hi | hi <;>
    rcases bank_cases (port j).1 k with hk | hk | hk <;>
    simp [hi,hk,at_port,at_left,at_right] at eq ⊢

private theorem bridgeColor_erase (B : Finset Triple) {c : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i)) (separated : PortsSeparated B port)
    (j : Fin c) (x : Triple) (hx : x ∈ (extendBoard B port).erase (connectorRow B port j))
    (i k : Fin 3) : bridgeColor B port j (i,x i) = bridgeColor B port j (k,x k) := by
  obtain ⟨distinct,mem⟩ := Finset.mem_erase.mp hx
  rcases (mem_extendBoard (B := B) (port := port) (t := x)).mp mem with old | ⟨u,rfl⟩ | ⟨u,rfl⟩
  · exact bridgeColor_old port j old i k
  · change bridgeColor B port j (i,fresh B+u.val) = bridgeColor B port j (k,fresh B+u.val)
    rw [bridgeColor_fresh,bridgeColor_fresh]
  · have different : u ≠ j := fun eq => distinct (congrArg (connectorRow B port) eq)
    rw [bridgeColor_other_connector B port occurs separated j u different,
      bridgeColor_other_connector B port occurs separated j u different]

private theorem reach_preserves_color {B : Finset Triple} (paint : Label → Fin 3)
    (mono : ∀ x∈B, ∀ i j : Fin 3, paint (i,x i) = paint (j,x j))
    {x y : Triple} (path : RowReach B x y) :
    paint (0,x 0) = paint (0,y 0) := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨hx,hy,k,eq⟩ := step
    exact ih.trans ((mono _ hx 0 k).trans
      ((congrArg (fun value : ℕ => paint (k,value)) eq).trans (mono _ hy k 0)))

/-- Each connector joins three sides that are disconnected after deleting
that connector. The extension preserves every short-cycle exclusion. -/
theorem extendBoard_noShort (B : Finset Triple) {c h : ℕ} (port : Fin c → Label)
    (occurs : ∀ i, incident B (port i)) (separated : PortsSeparated B port)
    (long : NoShort h B) : NoShort h (extendBoard B port) := by
  classical
  intro l cap obstruction
  obtain ⟨e,a,rows,labels,cycle⟩ := obstruction
  by_cases connector : ∃ i k, e i = connectorRow B port k
  · obtain ⟨v,k,eq⟩ := connector
    obtain ⟨x,y,i,j,banks,hx,hy,xi,yj,path⟩ :=
      cycle_bypasses e a rows labels cycle ⟨v,eq⟩
    let paint := bridgeColor B port k
    have mono := bridgeColor_erase B port occurs separated k
    have same : paint (i,x i) = paint (j,y j) :=
      (mono x hx i 0).trans ((reach_preserves_color paint mono path).trans (mono y hy 0 j))
    rw [← xi, ← yj] at same
    exact banks (bridgeColor_connector_injective B port occurs separated k same)
  · have old (i : Fin (l+2)) : e i ∈ B := by
      rcases (mem_extendBoard (B := B) (port := port) (t := e i)).mp (cycle i).1
        with old | ⟨k,eq⟩ | ⟨k,eq⟩
      · exact old
      · exfalso
        have edge := (cycle i).2.1.trans (cycle i).2.2.symm
        rcases (mem_extendBoard (B := B) (port := port) (t := e (i+1))).mp (cycle (i+1)).1
          with prev | ⟨j,eq'⟩ | ⟨j,eq'⟩
        · have bound := old_lt_fresh prev (a i).1
          rw [eq] at edge
          change fresh B+k.val = e (i+1) (a i).1 at edge
          omega
        · have edge' : fresh B+k.val = fresh B+j.val := by
            rw [eq,eq'] at edge
            exact edge
          have same : k = j := Fin.ext (by omega)
          apply cyclic_next_ne i
          apply rows
          rw [eq',eq,same]
        · exact connector ⟨i+1,j,eq'⟩
      · exact False.elim (connector ⟨i,k,eq⟩)
    exact long l cap ⟨e,a,rows,labels,fun i => ⟨old i,(cycle i).2⟩⟩

end PEqualNP.ResolutionCover.ConnectedGap
