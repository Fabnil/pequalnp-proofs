namespace PEqualNP.Outside.L_meta_59565.Push

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

private def evaluate {α : Type*} (fallback : α) (f : GateOp → List α → α)
    (wires : List α) (g : Gate) : α := f g.op (g.inputs.map fun i => wires.getD i fallback)

private def replay {α : Type*} (fallback : α) (f : GateOp → List α → α)
    (gs : List Gate) (wires : List α) : List α :=
  gs.foldl (fun w g => w ++ [evaluate fallback f w g]) wires

private theorem replay_append {α : Type*} (d : α) (f : GateOp → List α → α)
    (l r : List Gate) (w : List α) : replay d f (l ++ r) w = replay d f r (replay d f l w) := by
  simp only [replay, List.foldl_append]

private theorem replay_prefix {α : Type*} (d : α) (f : GateOp → List α → α)
    (gs : List Gate) (w : List α) : ∃ z, replay d f gs w = w ++ z ∧ z.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp [replay], rfl⟩
  | cons g gs ih =>
    let a := evaluate d f w g
    obtain ⟨z, hz, hlen⟩ := ih (w ++ [a])
    refine ⟨a :: z, ?_, by simp [hlen]⟩
    change replay d f gs (w ++ [a]) = _
    simpa only [List.append_assoc, List.singleton_append] using hz

private theorem replay_length {α : Type*} (d : α) (f : GateOp → List α → α)
    (gs : List Gate) (w : List α) : (replay d f gs w).length = w.length + gs.length := by
  obtain ⟨z, hz, hlen⟩ := replay_prefix d f gs w
  simp [hz, hlen]

private theorem replay_read {α : Type*} (d : α) (f : GateOp → List α → α)
    (gs : List Gate) (w : List α) {i : Nat} (hi : i < w.length) :
    (replay d f gs w).getD i d = w.getD i d := by
  obtain ⟨z, hz, _⟩ := replay_prefix d f gs w
  rw [hz, List.getD_append _ _ _ _ hi]

private theorem read_snoc {α : Type*} (w : List α) (a d : α) :
    (w ++ [a]).getD w.length d = a := by simp [List.getD]

private def rewire (k v i : Nat) : Nat := if i < k then i else if i = k then v else i - 1

private def mapGate (k v : Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map (rewire k v)⟩

private def bypass (n : Nat) (C : Circuit) (j v : Nat) : Circuit :=
  ⟨C.gates.take j ++ (C.gates.drop (j+1)).map (mapGate (n+j) v), rewire (n+j) v C.output⟩

private theorem circuit_split (C : Circuit) (j : Nat) (hj : j < C.gates.length) :
    C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j+1) := by
  have both := List.take_append_drop j C.gates
  rw [List.drop_eq_getElem_cons hj] at both
  simpa only [List.append_assoc, List.singleton_append] using both.symm

private theorem bypass_length (n : Nat) (C : Circuit) (j v : Nat) (hj : j < C.gates.length) :
    (bypass n C j v).gates.length + 1 = C.gates.length := by
  simp only [bypass, List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

private theorem rewire_lt {k v i m : Nat} (hvk : v < k) (hkm : k ≤ m) (hi : i < m+1) :
    rewire k v i < m := by
  unfold rewire
  split_ifs <;> omega

private theorem rewire_ge {k v i m : Nat} (hkm : k ≤ m) (hi : m+1 ≤ i) :
    m ≤ rewire k v i := by
  unfold rewire
  split_ifs <;> omega

private theorem rewire_next {k v m : Nat} (hkm : k ≤ m) : rewire k v (m+1) = m := by
  unfold rewire
  split_ifs <;> omega

private theorem rewire_replay {α : Type*} (d : α) (f : GateOp → List α → α)
    (k v : Nat) (hvk : v < k) (gs : List Gate) {long short : List α}
    (lengths : long.length = short.length+1) (hkm : k ≤ short.length)
    (agree : ∀ i < long.length, short.getD (rewire k v i) d = long.getD i d) :
    ∃ suffix, replay d f gs long = long ++ suffix ∧
      replay d f (gs.map (mapGate k v)) short = short ++ suffix ∧
      ∀ i < (replay d f gs long).length,
        (replay d f (gs.map (mapGate k v)) short).getD (rewire k v i) d =
          (replay d f gs long).getD i d := by
  induction gs generalizing long short with
  | nil => exact ⟨[], by simp [replay], by simp [replay], agree⟩
  | cons g gs ih =>
    let a := evaluate d f long g
    have reads : evaluate d f short (mapGate k v g) = a := by
      unfold a evaluate mapGate
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      change short.getD (rewire k v i) d = long.getD i d
      by_cases hi : i < long.length
      · exact agree i hi
      · rw [List.getD_eq_default _ _ (rewire_ge hkm (by omega)),
          List.getD_eq_default _ _ (by omega)]
    have more (i : Nat) (hi : i < (long ++ [a]).length) :
        (short ++ [a]).getD (rewire k v i) d = (long ++ [a]).getD i d := by
      by_cases before : i < long.length
      · rw [List.getD_append _ _ _ _ (rewire_lt hvk hkm (by omega)),
          List.getD_append _ _ _ _ before]
        exact agree i before
      · have eq : i = long.length := by simp at hi; omega
        have newIndex : rewire k v i = short.length := by rw [eq, lengths, rewire_next hkm]
        rw [eq, show rewire k v long.length = short.length from eq ▸ newIndex]
        rw [read_snoc, read_snoc]
    obtain ⟨t, oldValue, newValue, all⟩ := ih (long := long ++ [a]) (short := short ++ [a])
      (by simp; omega) (by simp; omega) more
    refine ⟨a :: t, ?_, ?_, ?_⟩
    · change replay d f gs (long ++ [a]) = long ++ a :: t
      simpa only [List.append_assoc, List.singleton_append] using oldValue
    · change replay d f (gs.map (mapGate k v)) (short ++ [evaluate d f short (mapGate k v g)]) = _
      rw [reads, newValue, List.append_assoc, List.singleton_append]
    · change ∀ i < (replay d f gs (long ++ [a])).length,
        (replay d f (gs.map (mapGate k v)) (short ++ [evaluate d f short (mapGate k v g)])).getD
          (rewire k v i) d = (replay d f gs (long ++ [a])).getD i d
      rw [reads]
      exact all

private theorem pivot_read {α : Type*} (d : α) (f : GateOp → List α → α)
    (C : Circuit) (j : Nat) (hj : j < C.gates.length) (w : List α) :
    let pre := replay d f (C.gates.take j) w
    (replay d f C.gates w).getD pre.length d = evaluate d f pre C.gates[j] := by
  dsimp only
  let pre := replay d f (C.gates.take j) w
  let z := evaluate d f pre C.gates[j]
  have split : replay d f C.gates w = replay d f (C.gates.drop (j+1)) (pre ++ [z]) := by
    conv_lhs => rw [circuit_split C j hj, replay_append, replay_append]
    rfl
  change (replay d f C.gates w).getD pre.length d = z
  rw [split, replay_read _ _ _ _ (by simp), read_snoc]

private theorem bypass_replay {α : Type*} (d : α) (f : GateOp → List α → α)
    (n : Nat) (C : Circuit) (j v : Nat) (hj : j < C.gates.length) (hv : v < n+j)
    (w : List α) (hw : w.length = n)
    (matchValue : (replay d f C.gates w).getD (n+j) d = (replay d f C.gates w).getD v d) :
    let pre := replay d f (C.gates.take j) w
    ∃ t, replay d f C.gates w = pre ++ [(replay d f C.gates w).getD (n+j) d] ++ t ∧
      replay d f (bypass n C j v).gates w = pre ++ t ∧
      ∀ i < n + C.gates.length, (replay d f (bypass n C j v).gates w).getD (rewire (n+j) v i) d =
        (replay d f C.gates w).getD i d := by
  dsimp only
  let pre := replay d f (C.gates.take j) w
  let z := evaluate d f pre C.gates[j]
  have lengthPre : pre.length = n+j := by
    rw [replay_length, hw, List.length_take, Nat.min_eq_left hj.le]
  have split : replay d f C.gates w = replay d f (C.gates.drop (j+1)) (pre ++ [z]) := by
    conv_lhs => rw [circuit_split C j hj, replay_append, replay_append]
    rfl
  have vp : (replay d f C.gates w).getD (n+j) d = z := by
    rw [← lengthPre]
    exact pivot_read d f C j hj w
  have preV : (replay d f C.gates w).getD v d = pre.getD v d := by
    rw [split, replay_read _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by omega)]
  have eqValue : z = pre.getD v d := vp.symm.trans (matchValue.trans preV)
  have agree (i : Nat) (hi : i < (pre ++ [z]).length) :
      pre.getD (rewire (n+j) v i) d = (pre ++ [z]).getD i d := by
    by_cases before : i < n+j
    · simp only [rewire, before, ite_true]
      rw [List.getD_append _ _ _ _ (by omega)]
    · have eq : i = n+j := by simp at hi; omega
      subst i
      simp only [rewire, lt_irrefl, ite_false, ite_true]
      rw [← lengthPre, read_snoc, eqValue]
  obtain ⟨t, old, reduced, read⟩ := rewire_replay d f (n+j) v hv (C.gates.drop (j+1))
    (long := pre ++ [z]) (short := pre) (by simp) (by omega) agree
  have newSplit : replay d f (bypass n C j v).gates w =
      replay d f ((C.gates.drop (j+1)).map (mapGate (n+j) v)) pre :=
    replay_append d f _ _ _
  refine ⟨t, split.trans (by simpa only [vp] using old), newSplit.trans reduced, ?_⟩
  intro i hi
  rw [newSplit, split]
  apply read
  rw [replay_length, List.length_append, List.length_singleton, List.length_drop, lengthPre]
  omega

private theorem early_read {α : Type*} (d : α) (f : GateOp → List α → α)
    (C : Circuit) (j : Nat) (w : List α) {i : Nat}
    (before : i < (replay d f (C.gates.take j) w).length) :
    (replay d f C.gates w).getD i d = (replay d f (C.gates.take j) w).getD i d := by
  conv_lhs => rw [← List.take_append_drop j C.gates, replay_append]
  exact replay_read _ _ _ _ before

private theorem read_snoc_other {α : Type*} (w : List α) (a d : α) (j : Nat) (h : j ≠ w.length) :
    (w ++ [a]).getD j d = w.getD j d := by
  by_cases before : j < w.length
  · exact List.getD_append _ _ _ _ before
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private def inputSupport {n : Nat} (S : Finset (Fin n)) : List (Finset (Fin n)) :=
  List.ofFn fun i => if i ∈ S then {i} else ∅

private def combineSupport {n : Nat} (_ : GateOp) (p : List (Finset (Fin n))) : Finset (Fin n) :=
  p.foldr (· ∪ ·) ∅

private def supports {n : Nat} (S : Finset (Fin n)) (C : Circuit) : List (Finset (Fin n)) :=
  replay ∅ combineSupport C.gates (inputSupport S)

def wireSupport {n : Nat} (S : Finset (Fin n)) (C : Circuit) (i : Nat) : Finset (Fin n) :=
  (supports S C).getD i ∅

def score {n : Nat} (S : Finset (Fin n)) (C : Circuit) : Nat :=
  (((supports S C).drop n).map Finset.card).sum

theorem score_le_size {n : Nat} (S : Finset (Fin n)) (C : Circuit) : score S C ≤ n*C.size := by
  have bound (l : List (Finset (Fin n))) : (l.map Finset.card).sum ≤ n*l.length := by
    induction l with
    | nil => simp
    | cons r rs ih =>
      have cap : r.card ≤ n := by simpa using Finset.card_le_univ r
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  calc
    score S C ≤ n*((supports S C).drop n).length := bound _
    _ = n*C.size := by simp [supports,replay_length,inputSupport,Circuit.size]

private theorem readInputSupport {n : Nat} (S : Finset (Fin n)) (i : Nat) (hi : i < n) :
    (inputSupport S).getD i ∅ = if (⟨i,hi⟩ : Fin n) ∈ S then {⟨i,hi⟩} else ∅ := by
  rw [List.getD_eq_getElem _ _ (by simpa [inputSupport] using hi)]
  simp [inputSupport]

theorem wireSupport_input {n : Nat} (S : Finset (Fin n)) (C : Circuit) (i : Fin n) :
    wireSupport S C i.val = if i ∈ S then {i} else ∅ := by
  unfold wireSupport supports
  rw [replay_read _ _ _ _ (by simp [inputSupport]), readInputSupport S i.val i.isLt]

private theorem mem_gate_support {n : Nat} (L : List (Finset (Fin n))) (g : Gate) (k : Fin n) :
    k ∈ evaluate ∅ combineSupport L g ↔ ∃ i ∈ g.inputs, k ∈ L.getD i ∅ := by
  rcases g with ⟨op, ins⟩
  induction ins with
  | nil => simp [evaluate, combineSupport]
  | cons i rest ih =>
    simp only [evaluate, combineSupport, List.map_cons, List.foldr_cons, Finset.mem_union,
      List.mem_cons, exists_eq_or_imp] at ih ⊢
    rw [ih]

private theorem replay_agreement {n : Nat} (x y : Fin n → Bool) (gs : List Gate)
    {L : List (Finset (Fin n))} {w w' : List Bool} (hL : L.length = w.length) (hw : w.length = w'.length)
    (agree : ∀ j, (∀ k ∈ L.getD j ∅, x k = y k) → w.getD j false = w'.getD j false) (j : Nat)
    (sel : ∀ k ∈ (replay ∅ combineSupport gs L).getD j ∅, x k = y k) :
    (replay false GateOp.eval gs w).getD j false = (replay false GateOp.eval gs w').getD j false := by
  induction gs generalizing L w w' with
  | nil => exact agree j sel
  | cons g gs ih =>
    let p := evaluate ∅ combineSupport L g
    let b := evaluate false GateOp.eval w g
    let b' := evaluate false GateOp.eval w' g
    apply ih (L := L ++ [p]) (w := w ++ [b]) (w' := w' ++ [b']) (by simp [hL]) (by simp [hw])
    · intro i h
      by_cases eq : i = L.length
      · subst i
        rw [read_snoc] at h
        rw [hL, read_snoc, hw, read_snoc]
        unfold b b' evaluate
        congr 1
        apply List.map_congr_left
        intro a ha
        exact agree a (fun k hk => h k ((mem_gate_support L g k).mpr ⟨a, ha, hk⟩))
      · rw [read_snoc_other _ _ _ _ eq] at h
        rw [read_snoc_other _ _ _ _ (by omega), read_snoc_other _ _ _ _ (by omega)]
        exact agree i h
    · exact sel

theorem wire_eq_of_agree {n : Nat} (S : Finset (Fin n)) (C : Circuit)
    (x y : Fin n → Bool) (j : Nat) (outside : ∀ k ∉ S, x k = y k)
    (inside : ∀ k ∈ wireSupport S C j, x k = y k) :
    (C.wires (List.ofFn x)).getD j false = (C.wires (List.ofFn y)).getD j false := by
  apply replay_agreement x y C.gates (L := inputSupport S) (by simp [inputSupport]) (by simp) _ j inside
  intro i agree
  by_cases hi : i < n
  · let k : Fin n := ⟨i,hi⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn]
    change x k = y k
    by_cases active : k ∈ S
    · apply agree k
      rw [readInputSupport S i hi]
      simp [k, active]
    · exact outside k active
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]

private theorem idle_reads {n : Nat} (S : Finset (Fin n)) (gs : List Gate) {L : List (Finset (Fin n))}
    (long : n ≤ L.length) (h : ∀ g ∈ gs, ∀ a ∈ g.inputs, ∀ k ∈ S, a ≠ k.val)
    (empty : ∀ a, (∀ k ∈ S, a ≠ k.val) → L.getD a ∅ = ∅) (a : Nat)
    (free : ∀ k ∈ S, a ≠ k.val) : (replay ∅ combineSupport gs L).getD a ∅ = ∅ := by
  induction gs generalizing L with
  | nil => exact empty a free
  | cons g gs ih =>
    let Z := evaluate ∅ combineSupport L g
    apply ih (L := L ++ [Z]) (by simp; omega)
      (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    · intro i hi
      by_cases eq : i = L.length
      · subst i
        rw [read_snoc]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨p, hp, kp⟩ := (mem_gate_support L g k).mp hk
        rw [empty p (h g List.mem_cons_self p hp)] at kp
        exact Finset.notMem_empty k kp
      · rw [read_snoc_other _ _ _ _ eq]
        exact empty i hi

theorem empty_before {n : Nat} (S : Finset (Fin n)) (C : Circuit) {j a : Nat}
    (hj : j ≤ C.gates.length) (ha : a < n+j) (free : ∀ k ∈ S, a ≠ k.val)
    (before : ∀ g ∈ C.gates.take j, ∀ i ∈ g.inputs, ∀ k ∈ S, i ≠ k.val) :
    wireSupport S C a = ∅ := by
  unfold wireSupport supports
  rw [early_read _ _ _ j _ (by simpa [replay_length, inputSupport, List.length_take, hj] using ha)]
  apply idle_reads S _ (by simp [inputSupport]) before _ a free
  intro i none
  by_cases hi : i < n
  · rw [readInputSupport S i hi, ite_eq_right (fun hit => none ⟨i,hi⟩ hit rfl)]
  · exact List.getD_eq_default _ _ (by simpa [inputSupport] using Nat.le_of_not_gt hi)

private theorem back_get {n : Nat} {C : Circuit} (h : ReadsBack n C) {j : Nat}
    (hj : j < C.gates.length) {a : Nat} (ha : a ∈ C.gates[j].inputs) : a < n+j :=
  h j hj a (by simpa only [gateAt, List.getD_eq_getElem _ _ hj] using ha)

private theorem bypass_back {n : Nat} {C : Circuit} (back : ReadsBack n C) (j v : Nat)
    (hj : j < C.gates.length) (hv : v < n+j) : ReadsBack n (bypass n C j v) := by
  intro t ht a ha
  let O := bypass n C j v
  have len : O.gates.length+1 = C.gates.length := bypass_length n C j v hj
  let first := C.gates.take j
  let rest := (C.gates.drop (j+1)).map (mapGate (n+j) v)
  let deflt : Gate := ⟨.or,[]⟩
  have leftLen : first.length = j := by simp [first,Nat.min_eq_left hj.le]
  have htOriginal : t < O.gates.length := ht
  change t < (first ++ rest).length at ht
  change a ∈ ((first ++ rest).getD t deflt).inputs at ha
  by_cases before : t < j
  · have bound : t < first.length := by rwa [leftLen]
    rw [List.getD_append _ _ _ _ bound, List.getD_eq_getElem _ _ bound] at ha
    dsimp only [first] at ha
    rw [List.getElem_take] at ha
    exact back_get back (by omega) ha
  · have bound : t-first.length < rest.length := by
      rw [List.length_append] at ht
      omega
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem _ _ bound] at ha
    dsimp only [rest] at ha
    rw [List.getElem_map, List.getElem_drop] at ha
    have eq : j+1+(t-first.length)=t+1 := by rw [leftLen]; omega
    have old : C.gates[j+1+(t-first.length)]'(by omega) = C.gates[t+1]'(by omega) :=
      congrArg (fun i : Fin C.gates.length => C.gates[i.val]'i.isLt)
        (Fin.ext (a := ⟨j+1+(t-first.length),by omega⟩) (b := ⟨t+1,by omega⟩) eq)
    rw [old] at ha
    change a ∈ (C.gates[t+1]'(by omega)).inputs.map (rewire (n+j) v) at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have bBefore : b < n+(t+1) := back_get back (by omega) hb
    exact rewire_lt hv (by omega) (by omega)

private theorem append_back {n : Nat} {C : Circuit} (back : ReadsBack n C) (a b : Nat)
    (ha : a < n+C.gates.length) (hb : b < n+C.gates.length) :
    ReadsBack n ⟨C.gates ++ [⟨GateOp.or,[a,b]⟩],n+C.gates.length⟩ := by
  intro j hj i hi
  change j < (C.gates ++ [(⟨GateOp.or,[a,b]⟩ : Gate)]).length at hj
  simp only [List.length_append, List.length_singleton] at hj
  by_cases before : j < C.gates.length
  · have same : (C.gates ++ [(⟨GateOp.or,[a,b]⟩ : Gate)]).getD j ⟨.or,[]⟩ = gateAt C j :=
      List.getD_append _ _ _ _ before
    apply back j before i
    rw [← same]
    exact hi
  · have eq : j = C.gates.length := by omega
    subst j
    change i ∈ ((C.gates ++ [(⟨GateOp.or,[a,b]⟩ : Gate)]).getD C.gates.length ⟨.or,[]⟩).inputs at hi
    rw [read_snoc] at hi
    have one : i=a ∨ i=b := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hi
    exact one.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

private theorem pivot_value {α : Type*} (d : α) (f : GateOp → List α → α)
    {n : Nat} {C : Circuit} (back : ReadsBack n C) (j : Nat) (hj : j < C.gates.length)
    (w : List α) (hw : w.length = n) :
    (replay d f C.gates w).getD (n+j) d = evaluate d f (replay d f C.gates w) C.gates[j] := by
  let pre := replay d f (C.gates.take j) w
  have len : pre.length = n+j := by rw [replay_length, hw, List.length_take, Nat.min_eq_left hj.le]
  rw [← len]
  change (replay d f C.gates w).getD pre.length d = _
  rw [pivot_read d f C j hj w]
  unfold evaluate
  congr 1
  apply List.map_congr_left
  intro i hi
  have earlier := back_get back hj hi
  rw [← len] at earlier
  exact (early_read d f C j w earlier).symm

private theorem bypass_before {α : Type*} (d : α) (f : GateOp → List α → α)
    (n : Nat) (C : Circuit) (j v a : Nat) (hj : j < C.gates.length) (ha : a < n+j)
    (w : List α) (hw : w.length = n) :
    (replay d f (bypass n C j v).gates w).getD a d = (replay d f C.gates w).getD a d := by
  have h : a < (replay d f (C.gates.take j) w).length := by
    rwa [replay_length, hw, List.length_take, Nat.min_eq_left hj.le]
  have op := early_read d f C j w h
  change (replay d f (C.gates.take j ++ (C.gates.drop (j+1)).map (mapGate (n+j) v)) w).getD a d = _
  rw [replay_append, replay_read _ _ _ _ h, op]

private def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

def notCount (C : Circuit) : Nat := C.gates.countP isNot

theorem move {n : Nat} (S : Finset (Fin n)) (C : Circuit) (back : ReadsBack n C)
    (outputOK : C.output < n+C.size) (v : Fin n) (hv : v ∈ S) (j a : Nat)
    (hj : j < C.gates.length) (ha : a < n+j)
    (hGate : C.gates[j] = ⟨.or,[v.val,a]⟩ ∨ C.gates[j] = ⟨.or,[a,v.val]⟩)
    (hEmpty : wireSupport S C a = ∅)
    (hImp : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD a false = true → C.eval (List.ofFn x) = true)
    (hSome : 2 ≤ (wireSupport S C C.output).card) :
    ∃ D : Circuit, ReadsBack n D ∧ D.output < n+D.size ∧ D.size = C.size ∧
      (∀ g ∈ D.gates, (g.op = .or ∧ g.inputs.length = 2) ∨
        ∃ g0 ∈ C.gates, g.op = g0.op ∧ g.inputs.length = g0.inputs.length) ∧
      notCount D = notCount C ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧ score S C < score S D := by
  let O := bypass n C j v.val
  let D : Circuit := ⟨O.gates ++ [⟨.or,[a,O.output]⟩],n+O.gates.length⟩
  have hvk : v.val < n+j := by have := v.isLt; omega
  have sizes : O.gates.length+1=C.gates.length := bypass_length n C j v.val hj
  have validA : a < n+O.gates.length := by omega
  have validOut : O.output < n+O.gates.length :=
    rewire_lt hvk (by omega) (by simpa only [Circuit.size, ← sizes, Nat.add_assoc] using outputOK)
  have outBack : ReadsBack n D := append_back (bypass_back back j v.val hj hvk) a O.output validA validOut
  have forms (g : Gate) (hg : g ∈ D.gates) : (g.op = .or ∧ g.inputs.length=2) ∨
      ∃ g0 ∈ C.gates, g.op = g0.op ∧ g.inputs.length=g0.inputs.length := by
    change g ∈ (C.gates.take j ++ (C.gates.drop (j+1)).map (mapGate (n+j) v.val)) ++
      [⟨.or,[a,O.output]⟩] at hg
    rcases List.mem_append.mp hg with old | last
    · right
      rcases List.mem_append.mp old with early | later
      · exact ⟨g,List.mem_of_mem_take early,rfl,rfl⟩
      · obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp later
        exact ⟨g0,List.mem_of_mem_drop hg0,rfl,by simp [mapGate]⟩
    · obtain rfl := List.mem_singleton.mp last
      exact Or.inl ⟨rfl,rfl⟩
  have number : notCount D = notCount C := by
    have oldNot : [C.gates[j]].countP isNot = 0 := by rcases hGate with h|h <;> rw [h] <;> rfl
    have added : [(⟨.or,[a,O.output]⟩ : Gate)].countP isNot = 0 := rfl
    have mapped : isNot ∘ mapGate (n+j) v.val = isNot := rfl
    calc
      notCount D = (C.gates.take j).countP isNot + (C.gates.drop (j+1)).countP isNot := by
        change ((C.gates.take j ++ (C.gates.drop (j+1)).map (mapGate (n+j) v.val)) ++
          [(⟨.or,[a,O.output]⟩ : Gate)]).countP isNot = _
        simp only [List.countP_append, List.countP_map, mapped, added, Nat.add_zero]
      _ = (((C.gates.take j) ++ [C.gates[j]]) ++ (C.gates.drop (j+1))).countP isNot := by
        simp only [List.countP_append, oldNot, Nat.add_zero]
      _ = notCount C := congrArg (List.countP isNot) (circuit_split C j hj).symm
  refine ⟨D,outBack,by simp [D,Circuit.size], by simp [D,Circuit.size,sizes],forms,number,?_,?_⟩
  · intro x
    let w := List.ofFn x
    have hw : w.length = n := by simp [w]
    have aval : (O.wires w).getD a false = (C.wires w).getD a false :=
      bypass_before false GateOp.eval n C j v.val a hj ha w hw
    have result : D.eval w = ((O.wires w).getD a false || (O.wires w).getD O.output false) := by
      change (replay false GateOp.eval (O.gates ++ [⟨.or,[a,O.output]⟩]) w).getD (n+O.gates.length) false = _
      rw [replay_append]
      have len : (replay false GateOp.eval O.gates w).length = n+O.gates.length := by rw [replay_length,hw]
      rw [← len]
      change ((replay false GateOp.eval O.gates w) ++ [evaluate false GateOp.eval
        (replay false GateOp.eval O.gates w) ⟨.or,[a,O.output]⟩]).getD _ false = _
      rw [read_snoc]
      simp [Circuit.wires, replay, evaluate, GateOp.eval]
    by_cases trueA : (C.wires w).getD a false = true
    · rw [result,aval,trueA,hImp x trueA]
      rfl
    · have falseA : (replay false GateOp.eval C.gates w).getD a false = false := by
        change (C.wires w).getD a false = false
        cases eq : (C.wires w).getD a false
        · rfl
        · exact (trueA eq).elim
      have same : (replay false GateOp.eval C.gates w).getD (n+j) false =
          (replay false GateOp.eval C.gates w).getD v.val false := by
        rw [pivot_value false GateOp.eval back j hj w hw]
        rcases hGate with g|g <;> rw [g] <;>
          simp only [evaluate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
            List.any_nil, id_eq, falseA, Bool.or_false, Bool.false_or]
      obtain ⟨_,_,_,reads⟩ := bypass_replay false GateOp.eval n C j v.val hj hvk w hw same
      have outValue : (O.wires w).getD O.output false = C.eval w := reads C.output outputOK
      rw [result,aval,outValue]
      change ((replay false GateOp.eval C.gates w).getD a false || _) = _
      rw [falseA]
      rfl
  · let w := inputSupport S
    have hw : w.length=n := by simp [w,inputSupport]
    have same : (replay ∅ combineSupport C.gates w).getD (n+j) ∅ =
        (replay ∅ combineSupport C.gates w).getD v.val ∅ := by
      rw [pivot_value ∅ combineSupport back j hj w hw]
      have empty : (replay ∅ combineSupport C.gates w).getD a ∅ = ∅ := hEmpty
      rcases hGate with g|g <;> rw [g] <;>
        simp only [evaluate, combineSupport, List.map_cons, List.map_nil, List.foldr_cons,
          List.foldr_nil, empty, Finset.union_empty, Finset.empty_union]
    have singleton : (replay ∅ combineSupport C.gates w).getD (n+j) ∅ = {v} := by
      rw [same]
      exact (wireSupport_input S C v).trans (ite_eq_left hv)
    obtain ⟨t,oldSum,newSum,reads⟩ := bypass_replay ∅ combineSupport n C j v.val hj hvk w hw same
    let pre := replay ∅ combineSupport (C.gates.take j) w
    have lengthPre : n ≤ pre.length := by rw [replay_length, hw]; omega
    have inputA : (supports S O).getD a ∅ = ∅ :=
      (bypass_before ∅ combineSupport n C j v.val a hj ha w hw).trans hEmpty
    have oldOut : (supports S O).getD O.output ∅ = wireSupport S C C.output := reads C.output outputOK
    have finalSupport : supports S D = pre ++ t ++ [wireSupport S C C.output] := by
      change replay ∅ combineSupport (O.gates ++ [⟨.or,[a,O.output]⟩]) w = _
      rw [replay_append]
      change supports S O ++ [evaluate ∅ combineSupport (supports S O) ⟨.or,[a,O.output]⟩] = _
      have eq : evaluate ∅ combineSupport (supports S O) ⟨.or,[a,O.output]⟩ =
          wireSupport S C C.output := by
        simp only [evaluate, combineSupport, List.map_cons, List.map_nil, List.foldr_cons,
          List.foldr_nil, inputA, oldOut, Finset.union_empty, Finset.empty_union]
      rw [eq, show supports S O = pre ++ t from newSum]
    have fullSupport : supports S C = pre ++ [{v}] ++ t := by
      change replay ∅ combineSupport C.gates w = _
      rw [oldSum,singleton]
    rw [score,score,fullSupport,finalSupport]
    simp only [List.append_assoc, List.drop_append_of_le_length lengthPre, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton]
    omega

end PEqualNP.Outside.L_meta_59565.Push
