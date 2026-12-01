import ZeroSinkTrace3CNF

namespace PEqualNP.ResolutionCover.SliceComparator.PairTrace3CNF

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open ParityWitnessGraph (CNF Holds)

private abbrev read {a b : ℕ} (room : a ≤ b) (x : LayeredWord b) : LayeredWord a :=
  x ∘ Fin.castLE room

private theorem read_surjective {a b : ℕ} (room : a ≤ b) :
    Function.Surjective (read room) := by
  intro y
  refine ⟨fun j => if h : j.val < a then y ⟨j.val,h⟩ else false, ?_⟩
  funext j
  simp [read,j.isLt]

private def padVerifier {n w r : ℕ} (dataRoom : n ≤ r) (witnessRoom : w ≤ r)
    (V : FiniteVerifier n w) : FiniteVerifier r r :=
  fun x u => V (read dataRoom x) (read witnessRoom u)

private theorem cb_padVerifier {n w r g : ℕ} (dataRoom : n ≤ r) (witnessRoom : w ≤ r)
    {V : FiniteVerifier n w} (compiled : Cb (Fin n ⊕ Fin w) g (verifierCircuit V)) :
    Cb (Fin r ⊕ Fin r) g (verifierCircuit (padVerifier dataRoom witnessRoom V)) :=
  Cmp.sel (Sum.map (Fin.castLE dataRoom) (Fin.castLE witnessRoom)) compiled

private theorem obtain_tape {r g : ℕ} {V : FiniteVerifier r r}
    (compiled : Cb (Fin r ⊕ Fin r) g (verifierCircuit V)) :
    ∃ C : Circuit, C.size ≤ g+1 ∧ ZeroSinkTrace3CNF.OutputLive r C ∧
      FanInTwo C ∧ ReadsBack (r+r) C ∧ ∀ y x, C.eval (List.ofFn (Fin.addCases y x)) = V y x := by
  let place : Fin r ⊕ Fin r → Fin (r+r) := Sum.elim (fun i => i.castAdd r) (fun i => i.natAdd r)
  have ord : Cb (Fin (r+r)) g
      (fun X => V (fun i => X (i.castAdd r)) (fun i => X (i.natAdd r))) := Cmp.sel place compiled
  obtain ⟨gs, out, fan, back, size, live, eval⟩ :=
    Cmp.extract ord (r+r) Fin.val (fun i => i.isLt.trans (Nat.lt_succ_self _))
  let C : Circuit := ⟨gs,out ()⟩
  refine ⟨C,size,live (),fan,back _,?_⟩
  intro y x
  let W : Fin (r+r) → Bool := Fin.addCases y x
  have rawValue (j : Fin (r+r)) : (List.ofFn W ++ [false]).getD j.val false = W j := by
    rw [List.getD_append _ _ _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD,j.isLt]
  have value := eval (out ()) (List.ofFn W) (by simp) ()
  change C.eval (List.ofFn W) = _ at value
  simpa only [rawValue,W,Fin.addCases_left,Fin.addCases_right] using value

private def rename {α β : Type} (f : α → β) (F : CNF α) : CNF β :=
  F.map (fun C => C.map (fun l => (f l.1,l.2)))

private theorem holds_rename {α β : Type} (f : α → β) (F : CNF α) (x : β → Bool) :
    Holds x (rename f F) ↔ Holds (x ∘ f) F := by
  constructor
  · intro good C member
    obtain ⟨l,hit,yes⟩ := good _ (List.mem_map.mpr ⟨C,member,rfl⟩)
    obtain ⟨k,inside,rfl⟩ := List.mem_map.mp hit
    exact ⟨k,inside,yes⟩
  · intro good C member
    obtain ⟨B,inside,rfl⟩ := List.mem_map.mp member
    obtain ⟨l,hit,yes⟩ := good B inside
    exact ⟨_,List.mem_map.mpr ⟨l,hit,rfl⟩,yes⟩

private theorem rename_width {α β : Type} (f : α → β) (F : CNF α)
    (small : ∀ C ∈ F, C.length ≤ 3) : ∀ C ∈ rename f F, C.length ≤ 3 := by
  intro C member
  obtain ⟨D,inside,rfl⟩ := List.mem_map.mp member
  simpa only [List.length_map] using small D inside

private structure Side {n w M : ℕ} (V : FiniteVerifier n w) (dataRoom : n ≤ M) (bound : ℕ) where
  edge : LayeredWord M → LayeredWord M → Bool
  clauses : CNF (Fin M ⊕ Fin M)
  formulas : ∀ X Y, edge X Y = true ↔ Holds (Sum.elim X Y) clauses
  width : ∀ C ∈ clauses, C.length ≤ 3
  count : clauses.length ≤ bound
  witnesses : ∀ Y, (∃ X, edge X Y = true) ↔ ∃ u, V (read dataRoom Y) u = true

private noncomputable def traceSide {n w r M : ℕ} (V : FiniteVerifier n w)
    (dataRoom : n ≤ r) (witnessRoom : w ≤ r) (C : Circuit)
    (out : ZeroSinkTrace3CNF.OutputLive r C) (room : r+C.size ≤ M)
    (fan : FanInTwo C) (back : ReadsBack (r+r) C)
    (correct : ∀ y x, C.eval (List.ofFn (Fin.addCases y x)) = padVerifier dataRoom witnessRoom V y x) :
    Side V (dataRoom.trans (Nat.le_add_right _ _ |>.trans room)) (max (3*C.size+1) r) := by
  let wire : (Fin (r+C.size) ⊕ Fin (r+C.size)) → (Fin M ⊕ Fin M) :=
    Sum.map (Fin.castLE room) (Fin.castLE room)
  let F := ZeroSinkTrace3CNF.edgeCNF C out 0
  refine ⟨fun X Y => (ZeroSinkTrace3CNF.graph C out).edge 0 (read room X) (read room Y),
    rename wire F,?_,rename_width wire F (ZeroSinkTrace3CNF.edgeCNF_width C out 0),
    ?_,?_⟩
  · intro X Y
    rw [ZeroSinkTrace3CNF.edge_true_iff, holds_rename]
    have same : Sum.elim X Y ∘ wire = Sum.elim (read room X) (read room Y) := by
      funext i
      cases i <;> rfl
    rw [same]
  · simpa only [rename,List.length_map,F] using ZeroSinkTrace3CNF.edgeCNF_count C out 0
  · intro Y
    have lift : (∃ X, (ZeroSinkTrace3CNF.graph C out).edge 0 (read room X) (read room Y) = true) ↔
        ∃ X, (ZeroSinkTrace3CNF.graph C out).edge 0 X (read room Y) = true := by
      constructor
      · rintro ⟨X,yes⟩
        exact ⟨read room X,yes⟩
      · rintro ⟨X,yes⟩
        obtain ⟨full,rfl⟩ := read_surjective room X
        exact ⟨full,yes⟩
    rw [lift,ZeroSinkTrace3CNF.edge_zero_has_witness_iff C out _ fan back correct]
    have data : read dataRoom (ZeroSinkTrace3CNF.raw C (read room Y)) =
        read (dataRoom.trans (Nat.le_add_right _ _ |>.trans room)) Y := by
      funext j
      rfl
    simp only [padVerifier,data]
    constructor
    · rintro ⟨u,yes⟩
      exact ⟨read witnessRoom u,yes⟩
    · rintro ⟨u,yes⟩
      obtain ⟨full,rfl⟩ := read_surjective witnessRoom u
      exact ⟨full,yes⟩

section Combine

variable {n a b M p q : ℕ} {U : FiniteVerifier n a} {V : FiniteVerifier n b}
variable {room : n ≤ M} (left : Side U room p) (right : Side V room q)

private def pairGraph : LayeredCutGraph M 2 where
  start := fun _ => true
  finish := fun _ => true
  edge i X Y := if i = 0 then left.edge X Y else right.edge Y X

private def pairCNF (i : Fin 2) : CNF (Fin M ⊕ Fin M) :=
  if i = 0 then left.clauses else rename Sum.swap right.clauses

private theorem pairCNF_correct (i : Fin 2) (X Y : LayeredWord M) :
    (pairGraph left right).edge i X Y = true ↔ Holds (Sum.elim X Y) (pairCNF left right i) := by
  by_cases first : i = 0
  · simpa only [pairGraph,pairCNF,ite_eq_left first] using left.formulas X Y
  · simp only [pairGraph,pairCNF,ite_eq_right first,holds_rename]
    have same : Sum.elim X Y ∘ Sum.swap = Sum.elim Y X := by
      funext j
      cases j <;> rfl
    rw [same]
    exact right.formulas Y X

private theorem pairCNF_width (i : Fin 2) : ∀ C ∈ pairCNF left right i, C.length ≤ 3 := by
  unfold pairCNF
  split
  · exact left.width
  · exact rename_width _ _ right.width

private theorem pairCNF_count (i : Fin 2) : (pairCNF left right i).length ≤ max p q := by
  unfold pairCNF
  split
  · exact left.count.trans (le_max_left _ _)
  · simpa only [rename,List.length_map] using right.count.trans (le_max_right p q)

private theorem pairGraph_safe : ¬ (pairGraph left right).HasFullPath ↔ VerifiersDisjoint U V := by
  constructor
  · intro safe y u v yes no
    obtain ⟨Z,rfl⟩ := read_surjective room y
    obtain ⟨X,ex⟩ := (left.witnesses Z).mpr ⟨u,yes⟩
    obtain ⟨Y,ey⟩ := (right.witnesses Z).mpr ⟨v,no⟩
    let path : Fin 3 → LayeredWord M := ![X,Z,Y]
    refine safe ⟨path,⟨rfl,rfl,?_⟩⟩
    intro i
    fin_cases i
    · exact ex
    · exact ey
  · rintro disjoint ⟨path,valid⟩
    have ex : left.edge (path 0) (path 1) = true := valid.edges 0
    have ey : right.edge (path 2) (path 1) = true := valid.edges 1
    obtain ⟨u,yes⟩ := (left.witnesses (path 1)).mp ⟨path 0,ex⟩
    obtain ⟨v,no⟩ := (right.witnesses (path 1)).mp ⟨path 2,ey⟩
    exact disjoint _ u v yes no

private def sectionWire (anchor : Fin n) (j : Fin M) : Fin n :=
  if h : j.val < n then ⟨j.val,h⟩ else anchor

private theorem sectionWord_read (anchor : Fin n) (x : LayeredWord n) :
    read room (x ∘ sectionWire anchor) = x := by
  funext j
  simp [read,sectionWire,j.isLt]

private def extendSeparator (room : n ≤ M) (S : LayeredWord n → Bool)
    (i : Fin 3) (X : LayeredWord M) : Bool :=
  match i.val with
  | 0 => true
  | 1 => S (read room X)
  | _ => false

private theorem extendSeparator_valid {S : LayeredWord n → Bool} (sep : VerifierSeparator U V S) :
    LayeredGraphCut (pairGraph left right) (extendSeparator room S) := by
  constructor
  · intros
    rfl
  · intros
    rfl
  · intro i X Y edge
    fin_cases i
    · have hit : left.edge X Y = true := edge
      obtain ⟨u,yes⟩ := (left.witnesses Y).mp ⟨X,hit⟩
      exact Bool.le_iff_imp.mpr (fun _ => sep.1 _ u yes)
    · have hit : right.edge Y X = true := edge
      obtain ⟨v,no⟩ := (right.witnesses X).mp ⟨Y,hit⟩
      change S (read room X) ≤ false
      rw [sep.2 _ v no]

private theorem middle_is_separator (anchor : Fin n) {c : Fin 3 → LayeredWord M → Bool}
    (cut : LayeredGraphCut (pairGraph left right) c) :
    VerifierSeparator U V (fun y => c 1 (y ∘ sectionWire anchor)) := by
  constructor
  · intro y u yes
    let Z : LayeredWord M := y ∘ sectionWire anchor
    obtain ⟨X,edge⟩ := (left.witnesses Z).mpr ⟨u,by rwa [sectionWord_read]⟩
    exact Bool.le_iff_imp.mp (cut.step 0 edge) (cut.accepts X rfl)
  · intro y v no
    let Z : LayeredWord M := y ∘ sectionWire anchor
    obtain ⟨Y,edge⟩ := (right.witnesses Z).mpr ⟨v,by rwa [sectionWord_read]⟩
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    have later := Bool.le_iff_imp.mp (cut.step 1 edge) accepted
    exact Bool.false_ne_true ((cut.rejects Y rfl).symm.trans later)

private theorem compiledCut_iff {s : ℕ} (positive : 1 ≤ s) :
    (∃ c, LayeredGraphCut (pairGraph left right) c ∧ ∀ i, Cb (Fin M) s (c i)) ↔
      ∃ S, VerifierSeparator U V S ∧ Cb (Fin n) s S := by
  constructor
  · rintro ⟨c,cut,fit⟩
    by_cases hasInput : 0 < n
    · let anchor : Fin n := ⟨0,hasInput⟩
      exact ⟨_,middle_is_separator left right anchor cut,Cmp.sel (sectionWire anchor) (fit 1)⟩
    · have singleton (x y : LayeredWord n) : x = y := by
        funext i
        have inside := i.isLt
        omega
      have disjoint := (pairGraph_safe left right).mp cut.no_fullPath
      by_cases hasPositive : ∃ x u, U x u = true
      · obtain ⟨x,u,yes⟩ := hasPositive
        refine ⟨fun _ => true,⟨fun _ _ _ => rfl,?_⟩,(Cb.const true).mono positive⟩
        intro y v no
        have impossible := disjoint x u v yes (by simpa only [singleton x y] using no)
        exact impossible.elim
      · refine ⟨fun _ => false,⟨?_,fun _ _ _ => rfl⟩,(Cb.const false).mono positive⟩
        intro x u yes
        exact (hasPositive ⟨x,u,yes⟩).elim
  · rintro ⟨S,sep,fit⟩
    refine ⟨extendSeparator room S,extendSeparator_valid left right sep,?_⟩
    intro i
    fin_cases i
    · exact (Cb.const true).mono positive
    · exact Cmp.sel (Fin.castLE room) fit
    · exact (Cb.const false).mono positive

end Combine

/-- The first and last states carry the two private traces. The same
middle data bits are read in both formulas and by the separator. -/
theorem exists_graph_of_cb {n a b g h : ℕ}
    (U : FiniteVerifier n a) (V : FiniteVerifier n b)
    (first : Cb (Fin n ⊕ Fin a) g (verifierCircuit U))
    (last : Cb (Fin n ⊕ Fin b) h (verifierCircuit V)) :
    ∃ (M : ℕ) (G : LayeredCutGraph M 2) (F : Fin 2 → CNF (Fin M ⊕ Fin M)),
      M ≤ max n (max a b)+max g h+1 ∧
      (∀ i, (F i).length ≤ max (3*(max g h+1)+1) (max n (max a b))) ∧
      (∀ i C, C ∈ F i → C.length ≤ 3) ∧
      (∀ i X Y, G.edge i X Y = true ↔ Holds (Sum.elim X Y) (F i)) ∧
      (∀ X, G.start X = true) ∧ (∀ X, G.finish X = true) ∧
      ((¬ G.HasFullPath) ↔ VerifiersDisjoint U V) ∧
      ∀ s, 1 ≤ s →
        ((∃ c, LayeredGraphCut G c ∧ ∀ i, Cb (Fin M) s (c i)) ↔
         ∃ S, VerifierSeparator U V S ∧ Cb (Fin n) s S) := by
  let r := max n (max a b)
  have nRoom : n ≤ r := le_max_left _ _
  have aRoom : a ≤ r := (le_max_left a b).trans (le_max_right _ _)
  have bRoom : b ≤ r := (le_max_right a b).trans (le_max_right _ _)
  obtain ⟨C,cSize,cOut,cFan,cBack,cCorrect⟩ := obtain_tape (cb_padVerifier nRoom aRoom first)
  obtain ⟨D,dSize,dOut,dFan,dBack,dCorrect⟩ := obtain_tape (cb_padVerifier nRoom bRoom last)
  let M := r + max C.size D.size
  have cRoom : r+C.size ≤ M := Nat.add_le_add_left (le_max_left _ _) _
  have dRoom : r+D.size ≤ M := Nat.add_le_add_left (le_max_right _ _) _
  have both : max C.size D.size ≤ max g h+1 := by
    have cg : g ≤ max g h := le_max_left _ _
    have dh : h ≤ max g h := le_max_right _ _
    exact max_le (by omega) (by omega)
  let mmRoom : n ≤ M := nRoom.trans (Nat.le_add_right _ _)
  let left : Side U mmRoom (max (3*C.size+1) r) :=
    traceSide U nRoom aRoom C cOut cRoom cFan cBack cCorrect
  let right : Side V mmRoom (max (3*D.size+1) r) :=
    traceSide V nRoom bRoom D dOut dRoom dFan dBack dCorrect
  refine ⟨M,pairGraph left right,pairCNF left right,by dsimp [M,r]; omega,?_ ,
    pairCNF_width left right,pairCNF_correct left right,fun _ => rfl,fun _ => rfl,
    pairGraph_safe left right,?_⟩
  · intro i
    have cAt := le_max_left C.size D.size
    have dAt := le_max_right C.size D.size
    have cBound : max (3*C.size+1) r ≤ max (3*(max g h+1)+1) r := max_le_max (by omega) le_rfl
    have dBound : max (3*D.size+1) r ≤ max (3*(max g h+1)+1) r := max_le_max (by omega) le_rfl
    exact (pairCNF_count left right i).trans (max_le cBound dBound)
  · intro s budget
    exact compiledCut_iff left right budget

end PEqualNP.ResolutionCover.SliceComparator.PairTrace3CNF
