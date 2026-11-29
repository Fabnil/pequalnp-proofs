namespace PlaneDoubleMixed

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
open PlaneCoverReadSets PlaneMixedReadBounds AndCountTransfer

private theorem readPositions (C : AndCountCircuit 42) (sep : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (v : Fin 42) (a b : Fin C.size × Bool) (different : a ≠ b)
    (av : v ∈ side C a) (bv : v ∈ side C b)
    (count : {i : Fin C.size | v ∈ C.leftVars i ∨ v ∈ C.rightVars i}.ncard = 2) :
    Reads (side C) v = {a,b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | eq
    · simp [Reads,av]
    · rw [Finset.mem_singleton.mp eq]
      simp [Reads,bv]
  · change (Reads (operand C.leftVars C.rightVars) v).card ≤ _
    rw [operandReads sep, count, Finset.card_pair different]

private theorem sideAfter (C : AndCountCircuit 42) (computes : C.Computes planeGraph)
    (empty : C.outVars = ∅) (sep : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    {p l : Fin 42} (inc : planeGraph.Adj p l) (s t : Fin C.size × Bool)
    (pair : side C s = {p,l}) (different : s ≠ t) (hit : p ∈ side C t)
    (count : {i : Fin C.size | p ∈ C.leftVars i ∨ p ∈ C.rightVars i}.ncard = 2) :
    side C t ⊆ neighbors planeGraph.Adj l := by
  have hp : p ∈ side C s := by simp [pair]
  have eq := readPositions C sep p s t different hp hit count
  obtain ⟨w, different', pw, sub⟩ := secondSideAtTwoReads C computes empty sep s (planeBipartite _ _ inc) pair count
  have hw : w ∈ Reads (side C) p := by simp [Reads,pw]
  rw [eq] at hw
  have wt : w = t := Finset.mem_singleton.mp ((Finset.mem_insert.mp hw).resolve_left different')
  rw [wt] at sub
  have near : p ∈ neighbors planeGraph.Adj l := Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc.symm⟩
  simpa [Finset.insert_eq_of_mem near] using sub

set_option maxHeartbeats 1000000 in
private theorem crossingAtTwo (C : AndCountCircuit 42) (computes : C.Computes planeGraph)
    (empty : C.outVars = ∅) (sep : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (p l : Fin 42) (inc : planeGraph.Adj p l) (i : Fin C.size) (d : Bool)
    (pair : side C (i,d) = {p,l})
    (pCount : {j : Fin C.size | p ∈ C.leftVars j ∨ p ∈ C.rightVars j}.ncard = 2)
    (lCount : {j : Fin C.size | l ∈ C.leftVars j ∨ l ∈ C.rightVars j}.ncard = 2) :
    ∃ k : Fin C.size, ∃ b : Bool, k ≠ i ∧ p ∈ side C (k,b) ∧ l ∈ side C (k,!b) ∧
      side C (k,b) ⊆ neighbors planeGraph.Adj l ∧ side C (k,!b) ⊆ neighbors planeGraph.Adj p ∧
      ∀ j, j ≠ i → j ≠ k → ∀ a v, v ∈ bareVars C j a → v ∉ ({p,l} : Finset (Fin 42)) := by
  obtain ⟨k, crossing⟩ := PEqualNP.Outside.L_meta_8099 42 C planeGraph computes empty sep p l inc
  have chooseSide : ∃ b, p ∈ side C (k,b) ∧ l ∈ side C (k,!b) := by
    rcases crossing with sideL | sideR
    · exact ⟨true,sideL⟩
    · exact ⟨false,sideR.2,sideR.1⟩
  obtain ⟨b,hp,hl⟩ := chooseSide
  have hp₀ : p ∈ side C (i,d) := by simp [pair]
  have hl₀ : l ∈ side C (i,d) := by simp [pair]
  have ne : k ≠ i := by
    intro equal
    subst k
    cases b <;> cases d <;> simp [side, operand] at hp hl hp₀ hl₀
    · exact Finset.disjoint_left.mp (sep i) hl hl₀
    · exact Finset.disjoint_left.mp (sep i) hp₀ hp
    · exact Finset.disjoint_left.mp (sep i) hp hp₀
    · exact Finset.disjoint_left.mp (sep i) hl₀ hl
  have separateSlots (v : Bool) : (i,d) ≠ (k,v) := fun eq => ne (congrArg Prod.fst eq).symm
  have pAfter := sideAfter C computes empty sep inc (i,d) (k,b) pair (separateSlots b) hp pCount
  have lPair : side C (i,d) = {l,p} := by rw [pair, Finset.pair_comm]
  have lAfter := sideAfter C computes empty sep inc.symm (i,d) (k,!b) lPair (separateSlots (!b)) hl lCount
  have pReads := readPositions C sep p (i,d) (k,b) (separateSlots b) hp₀ hp pCount
  have lReads := readPositions C sep l (i,d) (k,!b) (separateSlots (!b)) hl₀ hl lCount
  refine ⟨k,b,ne,hp,hl,pAfter,lAfter,fun j different other a v hit mem => ?_⟩
  have excludes (t : Fin 42) (f : Bool) (ev : Reads (side C) t = {(i,d),(k,f)})
      (h : t ∈ side C (j,a)) : False := by
    have used : (j,a) ∈ Reads (side C) t := by simp [Reads,h]
    rw [ev, Finset.mem_insert, Finset.mem_singleton] at used
    exact used.elim (fun eq => different (congrArg Prod.fst eq)) (fun eq => other (congrArg Prod.fst eq))
  rcases Finset.mem_insert.mp mem with eq | one
  · subst v
    exact excludes p b pReads hit
  · have eq := Finset.mem_singleton.mp one
    subst v
    exact excludes l (!b) lReads hit

private theorem noSquare (P Q : Finset (Fin 42)) (pc : 1 < P.card) (qc : 1 < Q.card)
    (complete : ∀ p ∈ P, ∀ l ∈ Q, planeGraph.Adj p l) : False := by
  obtain ⟨p,q,hp,hq,ne⟩ := Finset.one_lt_card_iff.mp pc
  obtain ⟨l,m,hl,hm,diff⟩ := Finset.one_lt_card_iff.mp qc
  have common (z) (hz : z ∈ Q) : z ∈ neighbors planeGraph.Adj p ∩ neighbors planeGraph.Adj q := by
    simp [neighbors, complete p hp z hz, complete q hq z hz]
  exact diff (Finset.card_le_one.mp (planeThin p q ne) l (common l hl) m (common m hm))

private theorem oppositeHalo {p l x y : Fin 42} (inc : planeGraph.Adj p l)
    (xp : x ≠ p) (yl : y ≠ l) (xl : x ∈ neighbors planeGraph.Adj l)
    (yp : y ∈ neighbors planeGraph.Adj p) : ¬ planeGraph.Adj x y := by
  intro bad
  have nearL : l ∈ neighbors planeGraph.Adj p ∩ neighbors planeGraph.Adj x := by
    simp [neighbors, inc, (Finset.mem_filter.mp xl).2.symm]
  have nearY : y ∈ neighbors planeGraph.Adj p ∩ neighbors planeGraph.Adj x := by
    simp [neighbors, (Finset.mem_filter.mp yp).2, bad]
  exact yl (Finset.card_le_one.mp (planeThin p x xp.symm) y nearY l nearL)

set_option maxHeartbeats 3000000 in
theorem shortSecondOperand (C : AndCountCircuit 42) (computes : C.Computes planeGraph)
    (empty : C.outVars = ∅) (sep : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (p l q m : Fin 42) (i : Fin C.size)
    (pPoint : planeColor p = true) (lLine : planeColor l = false)
    (qPoint : planeColor q = true) (mLine : planeColor m = false)
    (incA : planeGraph.Adj p l) (incB : planeGraph.Adj q m)
    (left : C.leftVars i = {p,l}) (right : C.rightVars i = {q,m})
    (twice : ∀ v ∈ ({p,l,q,m} : Finset (Fin 42)),
      {j : Fin C.size | v ∈ C.leftVars j ∨ v ∈ C.rightVars j}.ncard = 2) :
    ∃ s : Fin C.size × Bool, s.1 ≠ i ∧ (side C s).card ≤ 2 ∧
      ((side C s) ∩ {p,l,q,m}).Nonempty := by
  obtain ⟨k,b,kne,hp,hl,Ap,Al,onlyA⟩ := crossingAtTwo C computes empty sep p l incA i true left
    (twice p (by simp)) (twice l (by simp))
  obtain ⟨h,c,hne,hq,hm,Bq,Bm,onlyB⟩ := crossingAtTwo C computes empty sep q m incB i false right
    (twice q (by simp)) (twice m (by simp))
  by_contra noShort
  have long (j : Fin C.size) (d : Bool) (v : Fin 42) (neq : j ≠ i)
      (hit : v ∈ side C (j,d)) (four : v ∈ ({p,l,q,m} : Finset (Fin 42))) :
      1 < ((side C (j,d)).erase v).card := by
    have ht : ¬ (side C (j,d)).card ≤ 2 := fun hc => noShort
      ⟨(j,d),neq,hc,v,Finset.mem_inter.mpr ⟨hit,four⟩⟩
    have eq := Finset.card_erase_add_one hit
    omega
  let P := (side C (k,b)).erase p
  let L := (side C (k,!b)).erase l
  let Q := (side C (h,c)).erase q
  let M := (side C (h,!c)).erase m
  have pLarge : 1 < P.card := long k b p kne hp (by simp)
  have lLarge : 1 < L.card := long k (!b) l kne hl (by simp)
  have qLarge : 1 < Q.card := long h c q hne hq (by simp)
  have mLarge : 1 < M.card := long h (!c) m hne hm (by simp)
  have colorNear {v w : Fin 42} {d : Bool} (eq : planeColor v = d)
      (near : w ∈ neighbors planeGraph.Adj v) : planeColor w = !d := by
    have different := planeBipartite v w (Finset.mem_filter.mp near).2
    rw [eq] at different
    cases d <;> cases hw : planeColor w <;> simp_all
  have colorP (x : Fin 42) (mem : x ∈ P ∪ Q) : planeColor x = true := by
    rcases Finset.mem_union.mp mem with hx | hx
    · exact colorNear lLine (Ap (Finset.mem_erase.mp hx).2)
    · exact colorNear mLine (Bq (Finset.mem_erase.mp hx).2)
  have colorL (y : Fin 42) (mem : y ∈ L ∪ M) : planeColor y = false := by
    rcases Finset.mem_union.mp mem with hy | hy
    · exact colorNear pPoint (Al (Finset.mem_erase.mp hy).2)
    · exact colorNear qPoint (Bm (Finset.mem_erase.mp hy).2)
  have silence (d : Bool) (v : Fin 42) (hv : v ∈ bareVars C i (!d)) : v ∉ bareVars C i d := by
    intro h
    cases d
    · exact Finset.disjoint_left.mp (sep i) hv h
    · exact Finset.disjoint_left.mp (sep i) h hv
  have cross (j : Fin C.size) (d : Bool) {v w : Fin 42}
      (x : v ∈ side C (j,d)) (y : w ∈ side C (j,!d)) : C.gateVal {v,w} j = true := by
    apply directlyOn
    intro a
    cases d <;> cases a
    · exact ⟨v,x,by simp⟩
    · exact ⟨w,y,by simp⟩
    · exact ⟨w,y,by simp⟩
    · exact ⟨v,x,by simp⟩
  have rect := rectangleForSharedGate C planeGraph computes empty planeColor planeBipartite
    {p,l} {q,m} P L Q M i k h onlyA onlyB
    (fun v hv hit => silence true v hv (show v ∈ C.leftVars i from left.symm ▸ hit))
    (fun v hv hit => silence false v hv (show v ∈ C.rightVars i from right.symm ▸ hit))
    ((computes _).mpr ⟨p,by simp,l,by simp,incA⟩)
    ((computes _).mpr ⟨q,by simp,m,by simp,incB⟩) colorP colorL
    (fun _ hx _ hy => oppositeHalo incA (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1
      (Ap (Finset.mem_erase.mp hx).2) (Al (Finset.mem_erase.mp hy).2))
    (fun _ hx _ hy => oppositeHalo incB (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1
      (Bq (Finset.mem_erase.mp hx).2) (Bm (Finset.mem_erase.mp hy).2))
    (fun _ hx _ hy => cross k b (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2)
    (fun _ hx _ hy => cross h c (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2)
  exact rect.elim (noSquare P M pLarge mLarge) (noSquare Q L qLarge lLarge)

end PlaneDoubleMixed

#print axioms PlaneDoubleMixed.shortSecondOperand
