import Mathlib

namespace AG25SixLineFacts

def masks : List ℕ :=
  [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852,
   83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192,
   276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098,
   539017476, 541132296, 545392688]

end AG25SixLineFacts

namespace AG25ArcMembership

open AG25SixLineFacts

abbrev Point := Fin 25
abbrev Line := Fin 30

def Incident (p : Point) (l : Line) : Prop :=
  (masks.getD p.val 0).testBit l.val = true

instance (p : Point) (l : Line) : Decidable (Incident p l) := by
  unfold Incident
  infer_instance

def linesThrough (p : Point) : Finset Line := Finset.univ.filter (Incident p)

def pointsOn (l : Line) : Finset Point := Finset.univ.filter (fun p => Incident p l)

def externalLines (A : Finset Point) : Finset Line :=
  Finset.univ.filter (fun l => ∀ p ∈ A, ¬ Incident p l)

def CoversAt (p : Point) (A B C : Finset Point) : Prop :=
  ∀ l, ¬ Incident p l →
    ((∀ a ∈ A, ¬ Incident a l) ∨ (∀ b ∈ B, ¬ Incident b l) ∨ ∀ c ∈ C, ¬ Incident c l)

def IsArc (A : Finset Point) : Prop :=
  ∀ l, (A.filter fun p => Incident p l).card ≤ 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sixLines : ∀ p : Point, (linesThrough p).card = 6 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fivePoints : ∀ l : Line, (pointsOn l).card = 5 := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem oneSharedLine : ∀ p q : Point, p ≠ q → (linesThrough p ∩ linesThrough q).card = 1 := by
  decide

theorem uniqueLine {p q : Point} (different : p ≠ q) :
    ∃ l, Incident p l ∧ Incident q l ∧
      ∀ k, Incident p k → Incident q k → k = l := by
  obtain ⟨l, hl⟩ := Finset.card_eq_one.mp (oneSharedLine p q different)
  have hmem : l ∈ linesThrough p ∩ linesThrough q := by rw [hl]; simp
  have hpq : Incident p l ∧ Incident q l := by
    simpa [linesThrough] using hmem
  refine ⟨l, hpq.1, hpq.2, fun k hp hq => ?_⟩
  have mem : k ∈ linesThrough p ∩ linesThrough q := by
    simp [linesThrough, hp, hq]
  simpa [hl] using mem

theorem someLineAvoids {p q : Point} (different : p ≠ q) :
    ∃ l, Incident q l ∧ ¬ Incident p l := by
  have sz := sixLines q
  have one := oneSharedLine p q different
  by_contra! fail
  have eq : linesThrough p ∩ linesThrough q = linesThrough q := by
    ext l
    simp only [linesThrough, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fail l h, h⟩⟩
  rw [eq, sz] at one
  omega

theorem coveredLine {p a b c : Point} {A B C : Finset Point} (cover : CoversAt p A B C)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) {l : Line}
    (ia : Incident a l) (ib : Incident b l) (ic : Incident c l) : Incident p l := by
  by_contra hn
  rcases cover l hn with ga | gb | gc
  · exact ga a ha ia
  · exact gb b hb ib
  · exact gc c hc ic

/-- If both of two row sets have another point, they must lie on one line to cover p. -/
theorem twoNonsingletonCollinear {p a b : Point} {A B : Finset Point}
    (cover : CoversAt p A A B) (pA : p ∈ A) (pB : p ∈ B)
    (aA : a ∈ A) (bB : b ∈ B) (aDifferent : a ≠ p) (bDifferent : b ≠ p) :
    ∃ l, Incident p l ∧ (∀ x ∈ A ∪ B, Incident x l) ∧ A ∩ B = {p} := by
  have intersection : A ∩ B = {p} := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨qA, qB⟩
      by_contra h
      obtain ⟨k, qk, notPk⟩ := someLineAvoids (Ne.symm h)
      exact notPk (coveredLine cover qA qA qB qk qk qk)
    · rintro rfl
      exact ⟨pA, pB⟩
  have cross {u v : Point} (uA : u ∈ A) (vB : v ∈ B) (different : u ≠ p) :
      ∃ l, Incident p l ∧ Incident u l ∧ Incident v l := by
    have uv : u ≠ v := by
      rintro rfl
      have inside : u ∈ A ∩ B := Finset.mem_inter.mpr ⟨uA, vB⟩
      exact different (by simpa [intersection] using inside)
    obtain ⟨l, ul, vl, _⟩ := uniqueLine uv
    exact ⟨l, coveredLine cover uA uA vB ul ul vl, ul, vl⟩
  obtain ⟨l, pl, al, bl⟩ := cross aA bB aDifferent
  obtain ⟨_, _, _, uniqueA⟩ := uniqueLine aDifferent
  obtain ⟨_, _, _, uniqueB⟩ := uniqueLine bDifferent
  refine ⟨l, pl, ?_, intersection⟩
  intro x hx
  by_cases hxp : x = p
  · simpa [hxp] using pl
  rcases Finset.mem_union.mp hx with xA | xB
  · obtain ⟨k, pk, xk, bk⟩ := cross xA bB hxp
    have equal := (uniqueB k bk pk).trans (uniqueB l bl pl).symm
    simpa [equal] using xk
  · obtain ⟨k, pk, ak, xk⟩ := cross aA xB aDifferent
    have equal := (uniqueA k ak pk).trans (uniqueA l al pl).symm
    simpa [equal] using xk

/-- If an additional rectangle shares p and q with the anchor, the other
rectangle at p can use only points on pq and cannot use q. -/
theorem sharedAnchorForcesCollinear {p q : Point} {A B C : Finset Point}
    (cover : CoversAt p A B C) (ha : q ∈ A) (hb : q ∈ B) (different : p ≠ q) :
    ∃ l, Incident p l ∧ Incident q l ∧
      (∀ r ∈ C, Incident r l) ∧ q ∉ C := by
  obtain ⟨l, hlp, hlq, unique⟩ := uniqueLine different
  have notC : q ∉ C := by
    intro hc
    obtain ⟨k, hk, avoids⟩ := someLineAvoids different
    exact avoids (coveredLine cover ha hb hc hk hk hk)
  refine ⟨l, hlp, hlq, fun r hr => ?_, notC⟩
  have dr : q ≠ r := fun e => notC (e ▸ hr)
  obtain ⟨k, kq, kr, _⟩ := uniqueLine dr
  have kp := coveredLine cover ha hb hr kq kq kr
  simpa [unique k kp kq] using kr

theorem externalCollinearCard {C : Finset Point} (nonempty : C.Nonempty) {l : Line}
    (on : ∀ r ∈ C, Incident r l) :
    (externalLines C).card = 29 - 5 * C.card := by
  classical
  let extras := C.biUnion fun r => (linesThrough r).erase l
  have pairwise : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      Disjoint ((linesThrough x).erase l) ((linesThrough y).erase l) := by
    intro x hx y hy different
    apply Finset.disjoint_left.mpr
    intro k kx ky
    obtain ⟨m, _, _, equal⟩ := uniqueLine different
    have km : k = m := equal k
      (by simpa [linesThrough] using Finset.mem_of_mem_erase kx)
      (by simpa [linesThrough] using Finset.mem_of_mem_erase ky)
    have lm : l = m := equal l (on x hx) (on y hy)
    exact Finset.ne_of_mem_erase kx (km.trans lm.symm)
  have extraCount : extras.card = C.card * 5 := by
    unfold extras
    rw [Finset.card_biUnion pairwise]
    apply Finset.sum_const_nat
    intro x hx
    have mem : l ∈ linesThrough x := by simp [linesThrough, on x hx]
    rw [Finset.card_erase_of_mem mem, sixLines]
  have notExtra : l ∉ extras := by simp [extras]
  have allLines : C.biUnion linesThrough = insert l extras := by
    ext k
    by_cases h : k = l
    · subst k
      obtain ⟨x, hx⟩ := nonempty
      have mem : l ∈ linesThrough x := by simp [linesThrough, on x hx]
      have yes := Finset.mem_biUnion.mpr ⟨x, hx, mem⟩
      simp [yes]
    · simp [extras, h, Finset.mem_biUnion]
  have eq : externalLines C = (C.biUnion linesThrough)ᶜ := by
    ext k
    simp [externalLines, linesThrough, Finset.mem_biUnion]
  rw [eq, Finset.card_compl, allLines, Finset.card_insert_of_notMem notExtra, extraCount]
  simp only [Fintype.card_fin]
  omega

/-- A second shared anchor point forces one of the other two rectangles to have area at most 42. -/
theorem otherAreaBound {p q : Point} {A B C : Finset Point}
    (cover : CoversAt p A B C) (ha : q ∈ A) (hb : q ∈ B) (different : p ≠ q) :
    C.card * (externalLines C).card ≤ 42 := by
  classical
  obtain ⟨l, _, qOn, allOn, qNotC⟩ :=
    sharedAnchorForcesCollinear cover ha hb different
  by_cases empty : C = ∅
  · simp [empty]
  · have pos : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    have sub : C ⊆ (pointsOn l).erase q := by
      intro r hr
      exact Finset.mem_erase.mpr ⟨fun h => qNotC (h ▸ hr),
        by simp [pointsOn, allOn r hr]⟩
    have mem : q ∈ pointsOn l := by simp [pointsOn, qOn]
    have card := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem mem, fivePoints] at card
    rw [externalCollinearCard pos allOn]
    interval_cases C.card <;> decide

theorem arcLineExactlyPair {A : Finset Point} {p q : Point} {l : Line}
    (arc : IsArc A) (hp : p ∈ A) (hq : q ∈ A) (different : p ≠ q)
    (ip : Incident p l) (iq : Incident q l) :
    A.filter (fun r => Incident r l) = {p,q} := by
  have pairIn : ({p,q} : Finset Point) ⊆ A.filter (fun r => Incident r l) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hp, ip⟩
    · exact Finset.mem_filter.mpr ⟨hq, iq⟩
  exact (Finset.eq_of_subset_of_card_le pairIn (by simpa [different] using arc l)).symm

section

attribute [local irreducible] Incident linesThrough externalLines

set_option maxHeartbeats 1000000 in
theorem externalThroughAtMostThree {A : Finset Point} (arc : IsArc A) (six : A.card = 6)
    (p : Point) : (linesThrough p ∩ externalLines A).card ≤ 3 := by
  classical
  by_cases hp : p ∈ A
  · have h : linesThrough p ∩ externalLines A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l both
      have hInc : Incident p l := by simpa [linesThrough] using (Finset.mem_inter.mp both).1
      have hExt : ∀ q ∈ A, ¬ Incident q l := by
        simpa [externalLines] using (Finset.mem_inter.mp both).2
      exact hExt p hp hInc
    simp [h]
  · let hits := linesThrough p \ externalLines A
    let block (l : Line) := A.filter (fun q => Incident q l)
    have contained : A ⊆ hits.biUnion block := by
      intro q hq
      have different : p ≠ q := by
        intro e
        exact hp (e.symm ▸ hq)
      have existsLine := @uniqueLine p q different
      rcases existsLine with ⟨l, ip, iq, _⟩
      have hl : l ∈ hits := by
        refine Finset.mem_sdiff.mpr ⟨by simp [linesThrough, ip], ?_⟩
        intro ext
        have avoids : ∀ r ∈ A, ¬ Incident r l := by simpa [externalLines] using ext
        exact avoids q hq iq
      exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_filter.mpr ⟨hq, iq⟩⟩
    have byArc : (hits.biUnion block).card ≤ hits.card * 2 :=
      Finset.card_biUnion_le_card_mul hits block 2 (fun l _ => arc l)
    have allCount : A.card ≤ (hits.biUnion block).card := Finset.card_le_card contained
    have need : A.card ≤ hits.card * 2 := Nat.le_trans allCount byArc
    have add := Finset.card_sdiff_add_card_inter (linesThrough p) (externalLines A)
    rw [six] at need
    rw [sixLines] at add
    change hits.card + (linesThrough p ∩ externalLines A).card = 6 at add
    omega

def newArea (A C : Finset Point) : ℕ :=
  C.card * (externalLines C).card -
    (A ∩ C).card * (externalLines A ∩ externalLines C).card

set_option maxHeartbeats 1000000 in
/-- The anchor overlap improves the partner's area bound to 39 usable entries. -/
theorem otherNewAreaBound {p q : Point} {A B C : Finset Point}
    (cover : CoversAt p A B C) (arc : IsArc A) (six : A.card = 6)
    (nine : (externalLines A).card = 9) (different : p ≠ q)
    (pA : p ∈ A) (qA : q ∈ A) (qB : q ∈ B) (pC : p ∈ C) :
    newArea A C ≤ 39 := by
  classical
  obtain ⟨l, pOn, qOn, allOn, qNotC⟩ :=
    sharedAnchorForcesCollinear cover qA qB different
  have sub : C ⊆ (pointsOn l).erase q := by
    intro r hr
    exact Finset.mem_erase.mpr ⟨fun h => qNotC (h ▸ hr),
      by simp [pointsOn, allOn r hr]⟩
  have mem : q ∈ pointsOn l := by simp [pointsOn, qOn]
  have atMostFour := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem mem, fivePoints] at atMostFour
  have col := externalCollinearCard ⟨p,pC⟩ allOn
  have together : A ∩ C = {p} := by
    ext r
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨ra, rc⟩
      have lineMem : r ∈ A.filter (fun r => Incident r l) :=
        Finset.mem_filter.mpr ⟨ra, allOn r rc⟩
      rw [arcLineExactlyPair arc pA qA different pOn qOn] at lineMem
      rcases (show r = p ∨ r = q from by simpa using lineMem) with h | rfl
      · exact h
      · exact (qNotC rc).elim
    · rintro rfl
      exact ⟨pA,pC⟩
  let lost := externalLines A \ externalLines C
  let block (r : Point) := linesThrough r ∩ externalLines A
  have lostCovered : lost ⊆ (C.erase p).biUnion block := by
    intro k hk
    have outer := (Finset.mem_sdiff.mp hk).1
    have lostC := (Finset.mem_sdiff.mp hk).2
    have hit : ∃ r ∈ C, Incident r k := by
      by_contra! no
      exact lostC (by simpa [externalLines] using no)
    obtain ⟨r,hr,irk⟩ := hit
    have avoids : ∀ x ∈ A, ¬ Incident x k := by simpa [externalLines] using outer
    have dr : r ≠ p := fun h => avoids p pA (h ▸ irk)
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_erase.mpr ⟨dr,hr⟩,
      Finset.mem_inter.mpr ⟨by simp [linesThrough, irk], outer⟩⟩
  have byThree : ((C.erase p).biUnion block).card ≤ (C.erase p).card * 3 :=
    Finset.card_biUnion_le_card_mul (C.erase p) block 3
      (fun r _ => externalThroughAtMostThree arc six r)
  have lossBound : lost.card ≤ (C.erase p).card * 3 :=
    (Finset.card_le_card lostCovered).trans byThree
  rw [Finset.card_erase_of_mem pC] at lossBound
  have overlap := Finset.card_sdiff_add_card_inter (externalLines A) (externalLines C)
  rw [nine] at overlap
  change lost.card + (externalLines A ∩ externalLines C).card = 9 at overlap
  unfold newArea
  rw [together, Finset.card_singleton, one_mul, col]
  interval_cases C.card <;> omega

end

def anchor : Finset Point := {0, 1, 5, 6, 13, 23}

def partner : Finset Point := {0, 1, 12, 14, 20, 21}

def collinearWitness : Finset Point := {0, 2, 4}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem areaBoundSharp :
    IsArc anchor ∧ anchor.card = 6 ∧ CoversAt 0 anchor partner collinearWitness ∧
      (0 : Point) ∈ anchor ∩ partner ∩ collinearWitness ∧
      (1 : Point) ∈ anchor ∩ partner ∧
      partner.card * (externalLines partner).card = 54 ∧
      collinearWitness.card * (externalLines collinearWitness).card = 42 := by
  unfold IsArc CoversAt
  decide

theorem newAreaBoundSharp : newArea anchor collinearWitness = 39 := by
  decide

end AG25ArcMembership

/-- If two of the three rectangles covering the nonincidences at \(p\) share
a second point on the anchor oval, their third partner contributes at most
39 entries beyond the full anchor rectangle. -/
theorem OG.S76e456438fde485c132724d9874a3ca1 :
    ∀ (p q : Fin 25) (A B C : Finset (Fin 25)),
      let M : List ℕ :=
        [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,
         83921032,68227344,138938625,142643714,151068708,135413832,136578192,
         276906113,285345026,269748740,271061032,272670800,553914433,538452098,
         539017476,541132296,545392688];
      let hit := fun (r : Fin 25) (l : Fin 30) => (M.getD r.val 0).testBit l.val = true;
      let ext := fun (R : Finset (Fin 25)) =>
        Finset.univ.filter (fun l : Fin 30 => ∀ r ∈ R, ¬ hit r l);
      (∀ l, ¬ hit p l → l ∈ ext A ∨ l ∈ ext B ∨ l ∈ ext C) →
      (∀ l, (A.filter (fun r => hit r l)).card ≤ 2) →
      A.card = 6 → (ext A).card = 9 → p ≠ q → p ∈ A → q ∈ A → q ∈ B → p ∈ C →
      C.card * (ext C).card - (A ∩ C).card * (ext A ∩ ext C).card ≤ 39 := by
  intro p q A B C M hit ext cover arc six nine different pA qA qB pC
  apply AG25ArcMembership.otherNewAreaBound (B := B) ?_ arc six nine different pA qA qB pC
  intro l avoids
  simpa only [ext, hit, M, AG25ArcMembership.Incident, AG25SixLineFacts.masks,
    Finset.mem_filter, Finset.mem_univ, true_and] using cover l avoids
