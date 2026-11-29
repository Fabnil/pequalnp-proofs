namespace PEqualNP.Outside.L_meta_59565

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_10788.L11022RestrictSupport
open CircuitHelpers CircuitHelpers.Readers PetersenCutTrace Relation

private theorem singleton_off : ∀ v : Fin 8,
    target (fun i => decide (i = v)) = false := by decide +kernel

theorem peer_implies {gs : List Gate} {o : ℕ} (L : Least 8 target gs o)
    {v : Fin 8} (hv : v ∈ tight) {j a : ℕ} {g : Gate}
    (atJ : gs[j]? = some g) (tag : g.op = .or)
    (ports : g.inputs = [v.val,a] ∨ g.inputs = [a,v.val])
    (only : ∀ q, Reads gs q v.val → q = j)
    (empty : Push.wireSupport tight ⟨gs,o⟩ a = ∅)
    (x : Fin 8 → Bool) (value : vl gs x a = true) :
    target x = true := by
  cases hs : freeEdges x
  · obtain ⟨y,agree,low,high⟩ := free_pivotal v hv x hs
    let x0 := Function.update y v false
    let x1 := Function.update y v true
    let cut : Fin (8+gs.length) := ⟨8+j, by
      have hj := (List.getElem?_eq_some_iff.mp atJ).1
      omega⟩
    let out : Fin (8+gs.length) := ⟨o, Readers.output_valid L⟩
    have val (b : Bool) : vl gs (Function.update y v b) a = true := by
      have eq := Push.wire_eq_of_agree tight (⟨gs,o⟩ : Circuit) x (Function.update y v b) a
        (fun k hk => by
          have ne : k ≠ v := fun he => hk (he.symm ▸ hv)
          rw [Function.update_of_ne ne]
          exact agree k hk)
        (fun k hk => by rw [empty] at hk; simp at hk)
      exact eq.symm.trans value
    have same : vl gs x0 cut.val = vl gs x1 cut.val := by
      change vl gs x0 (8+j) = vl gs x1 (8+j)
      rw [vl_gate gs L.hcl x0 j g atJ, vl_gate gs L.hcl x1 j g atJ,tag]
      rcases ports with p | p <;> rw [p] <;> simp [GateOp.eval,x0,x1,val false,val true]
    have notRaw : out ≠ inputWire gs v := by
      intro eq
      have eo : o = v.val := congrArg Fin.val eq
      let z : Fin 8 → Bool := fun i => decide (i = v)
      have test := L.hev z
      rw [eo,vl_input gs z v.val v.isLt,show target z = false from singleton_off v] at test
      simp [z] at test
    have blocked (i : Fin 8) (hi : x0 i ≠ x1 i) :
        ¬ ReflTransGen (avoid (readEdge gs) cut) (inputWire gs i) out := by
      have iv : i = v := by
        by_contra ne
        exact hi (by simp [x0,x1,Function.update_of_ne ne])
      subst i
      intro chain
      rcases chain.cases_head with he | ⟨dst,first,_⟩
      · exact notRaw he.symm
      · obtain ⟨q,z,atQ,dstVal,used⟩ := first.1
        have qj : q = j := only q ⟨z,atQ,used⟩
        exact first.2.2 (Fin.ext (by simpa [cut,qj] using dstVal))
    have absurd := circuit_cut_agreement L.hcl cut out x0 x1 same blocked
    change vl gs x0 o = vl gs x1 o at absurd
    rw [L.hev,L.hev,show target x0 = false from low,show target x1 = true from high] at absurd
    cases absurd
  · exact freeEdges_imply_target x hs

private theorem target_nonconstant : ∃ x y : Fin 8 → Bool, target x ≠ target y :=
  dep_nc (Readers.dependent 0)

theorem output_has_tight {gs : List Gate} {o : ℕ} (L : Least 8 target gs o) :
    tight ⊆ Push.wireSupport tight ⟨gs,o⟩ o := by
  intro v hv
  by_contra missing
  obtain ⟨x,dep⟩ := target_essential v
  let y := Function.update x v (!x v)
  have eq := Push.wire_eq_of_agree tight (⟨gs,o⟩ : Circuit) x y o
    (fun k hk => by
      have ne : k ≠ v := fun e => hk (e.symm ▸ hv)
      simp [y,Function.update_of_ne ne])
    (fun k hk => by
      have ne : k ≠ v := fun e => missing (e ▸ hk)
      simp [y,Function.update_of_ne ne])
  change vl gs x o = vl gs y o at eq
  rw [L.hev,L.hev] at eq
  exact dep eq.symm

private theorem reads_back (C : Circuit) (clean : CleanL 8 C.gates) : NestedCover.ReadsBack 8 C := by
  intro j hj a ha
  have hit : C.gates[j]? = some (NestedCover.gateAt C j) := by
    rw [NestedCover.gateAt,List.getD_eq_getElem _ _ hj,List.getElem?_eq_getElem hj]
  exact (clean j _ hit).lt a ha

private theorem clean_from_forms (C D : Circuit) (clean : CleanL 8 C.gates)
    (back : NestedCover.ReadsBack 8 D)
    (forms : ∀ g ∈ D.gates, (g.op = .or ∧ g.inputs.length = 2) ∨
      ∃ g0 ∈ C.gates, g.op = g0.op ∧ g.inputs.length = g0.inputs.length) :
    CleanL 8 D.gates := by
  intro j g hit
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have eqGate : NestedCover.gateAt D j = g := by
    rw [NestedCover.gateAt,List.getD_eq_getElem _ _ hj,eq]
  have earlier (a : ℕ) (ha : a ∈ g.inputs) : a < 8+j :=
    back j hj a (eqGate.symm ▸ ha)
  have gmem : g ∈ D.gates := by
    rw [← eq]
    exact List.getElem_mem hj
  have arities : (g.op = .not ∧ g.inputs.length=1) ∨
      ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length=2) := by
    rcases forms g gmem with direct | ⟨old,mem,op,len⟩
    · exact Or.inr ⟨Or.inr direct.1,direct.2⟩
    · obtain ⟨k,hk,oldEq⟩ := List.mem_iff_getElem.mp mem
      have hitOld : C.gates[k]? = some old := by rw [List.getElem?_eq_getElem hk,oldEq]
      rcases clean k old hitOld with ⟨notOp,a,_,inputs⟩ | ⟨bin,a,b,_,_,inputs⟩
      · exact Or.inl ⟨op.trans notOp,by simp [len,inputs]⟩
      · exact Or.inr ⟨op ▸ bin,by simp [len,inputs]⟩
  rcases arities with ⟨notOp,h⟩ | ⟨bin,h⟩
  · cases eq : g.inputs with
    | nil => simp [eq] at h
    | cons a tail =>
      have ht : tail = [] := List.length_eq_zero_iff.mp (by simpa [eq] using h)
      have ports : g.inputs = [a] := by simp [eq, ht]
      exact Or.inl ⟨notOp,a,earlier a (by simp [ports]),ports⟩
  · obtain ⟨a,b,eq⟩ := List.length_eq_two.mp h
    exact Or.inr ⟨bin,a,b,earlier a (by simp [eq]),earlier b (by simp [eq]),eq⟩

theorem raise_score (C : Circuit) (L : Least 8 target C.gates C.output) (cap : C.size ≤ 14)
    (lower : Readers.CofactorLower) :
    ∃ D : Circuit, Least 8 target D.gates D.output ∧ D.size = C.size ∧ Push.score tight C < Push.score tight D := by
  classical
  let hits (j : ℕ) := ∃ v ∈ tight, Reads C.gates j v.val
  have hex : ∃ j, hits j := by
    obtain ⟨j,read,_⟩ := Readers.unique_reader L lower cap 0 (by decide)
    exact ⟨j,0,by decide,read⟩
  let j := Nat.find hex
  obtain ⟨v,hv,read⟩ := Nat.find_spec hex
  change Reads C.gates j v.val at read
  obtain ⟨r,g,a,atR,tag,ane,ports,onlyR⟩ := Readers.classify L lower cap v hv
  have jr : j = r := onlyR j read
  have atJ : C.gates[j]? = some g := by simpa [jr] using atR
  have only (k : ℕ) (hk : Reads C.gates k v.val) : k = j := (onlyR k hk).trans jr.symm
  obtain ⟨hj,asGate⟩ := List.getElem?_eq_some_iff.mp atJ
  have aIn : a ∈ g.inputs := by rcases ports with p | p <;> simp [p]
  have aEarly : a < 8+j := (L.hcl _ _ atJ).lt _ aIn
  have free (w : Fin 8) (hw : w ∈ tight) : a ≠ w.val := by
    intro eq
    have distinct : v ≠ w := fun e => ane (eq.trans (congrArg Fin.val e).symm)
    exact Readers.no_shared_reader L lower cap v w hv hw distinct read ⟨g,atJ,eq ▸ aIn⟩
  have before : ∀ h ∈ C.gates.take j, ∀ i ∈ h.inputs, ∀ w ∈ tight, i ≠ w.val := by
    intro z hz i hi w hw eq
    obtain ⟨k,hk,atK⟩ := List.mem_iff_getElem.mp hz
    have early : k < j := by
      have le : (C.gates.take j).length ≤ j := by simp
      omega
    have hit : (C.gates.take j)[k]? = some z := by rw [List.getElem?_eq_getElem hk,atK]
    have was : C.gates[k]? = some z := by simpa [List.getElem?_take,early] using hit
    have witness : hits k := ⟨w,hw,z,was,eq ▸ hi⟩
    exact (Nat.not_le_of_gt early) (Nat.find_min' hex witness)
  have empty := Push.empty_before tight C hj.le aEarly free before
  have shape : C.gates[j] = ⟨.or,[v.val,a]⟩ ∨ C.gates[j] = ⟨.or,[a,v.val]⟩ := by
    rw [asGate]
    cases g
    rcases ports with p | p
    · left
      congr
    · right
      congr
  have implies (x : Fin 8 → Bool) :
      (C.wires (List.ofFn x)).getD a false = true → C.eval (List.ofFn x) = true := by
    intro val
    change vl C.gates x C.output = true
    rw [L.hev]
    exact peer_implies L hv atJ tag ports only empty x val
  have sup := Finset.card_le_card (output_has_tight L)
  change tight.card ≤ (Push.wireSupport tight C C.output).card at sup
  have outputLarge : 2 ≤ (Push.wireSupport tight C C.output).card := by
    have h : tight.card = 4 := by decide
    omega
  obtain ⟨D,back,_,size,forms,_,equiv,score⟩ :=
    Push.move tight C (reads_back C L.hcl) (Readers.output_valid L) v hv j a hj aEarly shape empty implies outputLarge
  have clean := clean_from_forms C D L.hcl back forms
  have computes (x : Fin 8 → Bool) : vl D.gates x D.output = target x := (equiv x).trans (L.hev x)
  have min (gs : List Gate) (o : ℕ) (hgs : CleanL 8 gs)
      (hf : ∀ x : Fin 8 → Bool, vl gs x o = target x) : D.gates.length ≤ gs.length := by
    change D.gates.length = C.gates.length at size
    rw [size]
    exact L.hmin gs o hgs hf
  exact ⟨D,⟨clean,computes,min⟩,size,score⟩

theorem target_lower_fifteen {s : ℕ} (fit : HasCircuitSize 8 target s) : 15 ≤ s := by
  classical
  by_contra! small
  let feasible (d : ℕ) : Prop :=
    ∃ C : Circuit, Least 8 target C.gates C.output ∧ C.size ≤ 14 ∧ d = 112 - Push.score tight C
  have hex : ∃ d, feasible d := by
    obtain ⟨gs,o,least,budget⟩ := exists_least 8 target s target_nonconstant fit
    let C : Circuit := ⟨gs,o⟩
    have cap : C.size ≤ 14 := by change gs.length ≤ 14; omega
    exact ⟨_,C,least,cap,rfl⟩
  obtain ⟨C,least,cap,score⟩ := Nat.find_spec hex
  obtain ⟨D,next,sz,gain⟩ := raise_score C least cap pin_lower
  have capD : D.size ≤ 14 := sz.trans_le cap
  have bound : Push.score tight D ≤ 112 := by
    exact (Push.score_le_size tight D).trans (Nat.mul_le_mul_left 8 capD)
  have minimal : Nat.find hex ≤ 112 - Push.score tight D :=
    Nat.find_min' hex ⟨D,next,capD,rfl⟩
  omega

end PEqualNP.Outside.L_meta_59565
