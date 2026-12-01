import ParityWitnessGraph

namespace PEqualNP.ResolutionCover.SliceComparator.ReadTwiceProjection

open ParityWitnessGraph (CNF Holds)

variable {V : Type} [DecidableEq V]

/-- Count occurrences, including duplicates within one clause. -/
def occurrences (F : CNF V) (v : V) : ℕ :=
  F.flatten.countP (fun l => decide (l.1 = v))

theorem occurrences_append (F G : CNF V) (v : V) :
    occurrences (F ++ G) v = occurrences F v + occurrences G v := by
  simp only [occurrences, List.flatten_append, List.countP_append]

theorem occurrences_pos_iff (F : CNF V) (v : V) :
    0 < occurrences F v ↔ ∃ b : Bool, (v,b) ∈ F.flatten := by
  simp only [occurrences, List.countP_pos_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w,b⟩, member, rfl⟩
    exact ⟨b,member⟩
  · rintro ⟨b,member⟩
    exact ⟨(v,b),member,rfl⟩

private def clean (v : V) (F : CNF V) : CNF V :=
  F.filter fun C => decide ((v, true) ∉ C ∧ (v, false) ∉ C)

private def positive (v : V) (F : CNF V) : CNF V :=
  F.filter fun C => decide ((v, true) ∈ C ∧ (v, false) ∉ C)

private def negative (v : V) (F : CNF V) : CNF V :=
  F.filter fun C => decide ((v, false) ∈ C ∧ (v, true) ∉ C)

private def strip (v : V) (C : List (V × Bool)) : List (V × Bool) :=
  C.filter fun l => decide (l.1 ≠ v)

/-- One Davis–Putnam step. Clauses containing both signs of the eliminated
variable are tautologies. Pure occurrences simply disappear. -/
def eliminate (v : V) (F : CNF V) : CNF V :=
  clean v F ++ (positive v F).flatMap (fun C => (negative v F).map (fun D => strip v C ++ strip v D))

private abbrev ClauseHolds (X : V → Bool) (C : List (V × Bool)) : Prop :=
  ∃ l ∈ C, X l.1 = l.2

private theorem mem_clean {v : V} {F : CNF V} {C : List (V × Bool)} :
    C ∈ clean v F ↔ C ∈ F ∧ (v, true) ∉ C ∧ (v, false) ∉ C := by
  simp [clean]

private theorem mem_positive {v : V} {F : CNF V} {C : List (V × Bool)} :
    C ∈ positive v F ↔ C ∈ F ∧ (v, true) ∈ C ∧ (v, false) ∉ C := by
  simp [positive]

private theorem mem_negative {v : V} {F : CNF V} {C : List (V × Bool)} :
    C ∈ negative v F ↔ C ∈ F ∧ (v, false) ∈ C ∧ (v, true) ∉ C := by
  simp [negative]

private theorem mem_strip {v : V} {l : V × Bool} {C : List (V × Bool)} :
    l ∈ strip v C ↔ l ∈ C ∧ l.1 ≠ v := by
  simp [strip]

omit [DecidableEq V] in
private theorem no_target {v : V} {l : V × Bool} {C : List (V × Bool)}
    (hp : (v,true) ∉ C) (hn : (v,false) ∉ C) (member : l ∈ C) : l.1 ≠ v := by
  rcases l with ⟨w,b⟩
  change w ≠ v
  rintro rfl
  cases b
  · exact hn member
  · exact hp member

private theorem keep_hit {v : V} {X Y : V → Bool} {C : List (V × Bool)}
    (agree : ∀ w ≠ v, Y w = X w) (hit : ClauseHolds X (strip v C)) : ClauseHolds Y C := by
  obtain ⟨l, member, yes⟩ := hit
  obtain ⟨inside, different⟩ := mem_strip.mp member
  exact ⟨l, inside, (agree _ different).trans yes⟩

private theorem outside_hit {v : V} {X Y : V → Bool} {C : List (V × Bool)}
    (agree : ∀ w ≠ v, Y w = X w) (absent : (v,Y v) ∉ C)
    (hit : ClauseHolds Y C) : ClauseHolds X (strip v C) := by
  obtain ⟨⟨w,b⟩, member, yes⟩ := hit
  change Y w = b at yes
  have different : w ≠ v := by
    rintro rfl
    exact absent (by simpa only [yes] using member)
  exact ⟨(w,b), mem_strip.mpr ⟨member, different⟩, (agree _ different).symm.trans yes⟩

/-- Exact semantics for the elimination step, with no occurrence hypothesis. -/
theorem holds_eliminate_iff (v : V) (F : CNF V) (X : V → Bool) :
    Holds X (eliminate v F) ↔ ∃ Y : V → Bool, (∀ w ≠ v, Y w = X w) ∧ Holds Y F := by
  classical
  constructor
  · intro accepted
    have keep (C) (member : C ∈ clean v F) : ClauseHolds X C :=
      accepted _ (List.mem_append_left _ member)
    have resolve (C D) (hc : C ∈ positive v F) (hd : D ∈ negative v F) :
        ClauseHolds X (strip v C) ∨ ClauseHolds X (strip v D) := by
      have inRes : strip v C ++ strip v D ∈ eliminate v F :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨C, hc, List.mem_map.mpr ⟨D, hd, rfl⟩⟩)
      obtain ⟨l, location, yes⟩ := accepted _ inRes
      rcases List.mem_append.mp location with first | second
      · exact Or.inl ⟨l, first, yes⟩
      · exact Or.inr ⟨l, second, yes⟩
    have chooseValue : ∃ b : Bool,
        (∀ C ∈ positive v F, b = true ∨ ClauseHolds X (strip v C)) ∧
        (∀ D ∈ negative v F, b = false ∨ ClauseHolds X (strip v D)) := by
      by_cases all : ∀ C ∈ positive v F, ClauseHolds X (strip v C)
      · exact ⟨false, fun C hc => Or.inr (all C hc), fun _ _ => Or.inl rfl⟩
      · push Not at all
        obtain ⟨C, hc, bad⟩ := all
        have miss : ¬ClauseHolds X (strip v C) := by
          rintro ⟨l, inside, yes⟩
          exact bad l inside yes
        exact ⟨true, fun _ _ => Or.inl rfl, fun D hd => Or.inr ((resolve C D hc hd).resolve_left miss)⟩
    obtain ⟨b, posChoice, negChoice⟩ := chooseValue
    let Y := Function.update X v b
    have vval : Y v = b := Function.update_self v b X
    have agree : ∀ w ≠ v, Y w = X w := fun w different => Function.update_of_ne different ..
    refine ⟨Y, agree, ?_⟩
    intro C member
    by_cases hp : (v,true) ∈ C <;> by_cases hn : (v,false) ∈ C
    · cases b
      · exact ⟨(v,false), hn, vval⟩
      · exact ⟨(v,true), hp, vval⟩
    · rcases posChoice C (mem_positive.mpr ⟨member,hp,hn⟩) with value | hit
      · exact ⟨(v,true), hp, vval.trans value⟩
      · exact keep_hit agree hit
    · rcases negChoice C (mem_negative.mpr ⟨member,hn,hp⟩) with value | hit
      · exact ⟨(v,false), hn, vval.trans value⟩
      · exact keep_hit agree hit
    · obtain ⟨l,inside,yes⟩ := keep C (mem_clean.mpr ⟨member,hp,hn⟩)
      exact ⟨l,inside,(agree _ (no_target hp hn inside)).trans yes⟩
  · rintro ⟨Y, agree, satisfies⟩ C membership
    rcases List.mem_append.mp membership with plain | produced
    · obtain ⟨inside,hp,hn⟩ := mem_clean.mp plain
      obtain ⟨l, hit, yes⟩ := satisfies C inside
      exact ⟨l, hit, (agree _ (no_target hp hn hit)).symm.trans yes⟩
    · obtain ⟨P,hp,fromP⟩ := List.mem_flatMap.mp produced
      obtain ⟨N,hn,rfl⟩ := List.mem_map.mp fromP
      obtain ⟨inP,_,notNeg⟩ := mem_positive.mp hp
      obtain ⟨inN,_,notPos⟩ := mem_negative.mp hn
      cases value : Y v
      · obtain ⟨l, hit, yes⟩ := outside_hit agree (by simpa only [value] using notNeg) (satisfies P inP)
        exact ⟨l,List.mem_append_left _ hit,yes⟩
      · obtain ⟨l, hit, yes⟩ := outside_hit agree (by simpa only [value] using notPos) (satisfies N inN)
        exact ⟨l,List.mem_append_right _ hit,yes⟩

private theorem step_removed (v : V) (F : CNF V) :
    occurrences (eliminate v F) v = 0 := by
  apply List.countP_eq_zero.mpr
  intro l member
  obtain ⟨C, parent, inside⟩ := List.mem_flatten.mp member
  have absent : l.1 ≠ v := by
    rcases List.mem_append.mp parent with plain | produced
    · obtain ⟨_,hp,hn⟩ := mem_clean.mp plain
      exact no_target hp hn inside
    · obtain ⟨P,_,fromP⟩ := List.mem_flatMap.mp produced
      obtain ⟨N,_,rfl⟩ := List.mem_map.mp fromP
      rcases List.mem_append.mp inside with first | second
      · exact (mem_strip.mp first).2
      · exact (mem_strip.mp second).2
  simpa using absent

private theorem count_parts (v : V) (q : V × Bool → Bool) (F : CNF V) :
    (clean v F).flatten.countP q + (positive v F).flatten.countP q +
      (negative v F).flatten.countP q ≤ F.flatten.countP q := by
  induction F with
  | nil => exact le_rfl
  | cons C F ih =>
    by_cases hp : (v,true) ∈ C <;> by_cases hn : (v,false) ∈ C <;>
      simp [clean, positive, negative, hp, hn] at ih ⊢ <;> omega

private theorem count_incident (v : V) (F : CNF V) :
    (positive v F).length + (negative v F).length ≤ occurrences F v := by
  induction F with
  | nil => exact le_rfl
  | cons C F ih =>
    let q : V × Bool → Bool := fun l => decide (l.1 = v)
    have hit (b : Bool) (member : (v,b) ∈ C) : 0 < C.countP q :=
      List.countP_pos_iff.mpr ⟨(v,b), member, by simp [q]⟩
    by_cases hp : (v,true) ∈ C <;> by_cases hn : (v,false) ∈ C
    · simp [positive, negative, hp, hn, occurrences] at ih ⊢
      omega
    · have here := hit true hp
      simp [positive, negative, hp, hn, occurrences] at ih ⊢
      dsimp [q] at here
      omega
    · have here := hit false hn
      simp [positive, negative, hp, hn, occurrences] at ih ⊢
      dsimp [q] at here
      omega
    · simp [positive, negative, hp, hn, occurrences] at ih ⊢
      omega

private theorem step_count (v : V) (F : CNF V) (bounded : occurrences F v ≤ 2)
    (q : V × Bool → Bool) : (eliminate v F).flatten.countP q ≤ F.flatten.countP q := by
  have parts := count_parts v q F
  have total := count_incident v F
  cases left : positive v F with
  | nil =>
    simp only [left, List.flatten_nil, List.countP_nil, Nat.add_zero] at parts
    have cut : eliminate v F = clean v F := by simp [eliminate,left]
    rw [cut]
    omega
  | cons C Cs =>
    cases right : negative v F with
    | nil =>
      have cut : eliminate v F = clean v F := by simp [eliminate,left,right]
      rw [cut]
      omega
    | cons D Ds =>
      simp only [left,right,List.length_cons] at total
      have ec : Cs = [] := List.length_eq_zero_iff.mp (by omega)
      have ed : Ds = [] := List.length_eq_zero_iff.mp (by omega)
      have left' : positive v F = [C] := by simpa only [ec] using left
      have right' : negative v F = [D] := by simpa only [ed] using right
      have cBound : (strip v C).countP q ≤ C.countP q := List.filter_sublist.countP_le
      have dBound : (strip v D).countP q ≤ D.countP q := List.filter_sublist.countP_le
      simp only [left', right', List.flatten_cons, List.flatten_nil, List.append_nil] at parts
      simp only [eliminate, left', right', List.flatMap_cons, List.flatMap_nil, List.map_cons,
        List.map_nil, List.append_nil, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.countP_append]
      omega

/-- A variable used at most twice can be removed without increasing any literal count. -/
theorem eliminate_count_le (v : V) (F : CNF V) (bounded : occurrences F v ≤ 2) (w : V) :
    occurrences (eliminate v F) w ≤ occurrences F w :=
  step_count v F bounded (fun l => decide (l.1 = w))

/-- Arbitrary finite projection, performed in the supplied order. -/
def project : List V → CNF V → CNF V
  | [], F => F
  | v :: vs, F => project vs (eliminate v F)

theorem holds_project_iff (hidden : List V) (F : CNF V) (X : V → Bool) :
    Holds X (project hidden F) ↔
      ∃ Y : V → Bool, (∀ w ∉ hidden, Y w = X w) ∧ Holds Y F := by
  induction hidden generalizing F with
  | nil =>
    constructor
    · intro accepted
      exact ⟨X,fun _ _ => rfl,accepted⟩
    · rintro ⟨Y,agree,accepted⟩
      have fixed : Y = X := funext fun w => agree w (by simp)
      simpa only [project, fixed] using accepted
  | cons v rest ih =>
    rw [project, ih]
    constructor
    · rintro ⟨Y, fixed, accepted⟩
      obtain ⟨Z, changeOne, original⟩ := (holds_eliminate_iff v F Y).mp accepted
      refine ⟨Z, ?_, original⟩
      intro w outside
      have wne : w ≠ v := fun equal => outside (List.mem_cons.mpr (Or.inl equal))
      have wout : w ∉ rest := fun member => outside (List.mem_cons.mpr (Or.inr member))
      exact (changeOne w wne).trans (fixed w wout)
    · rintro ⟨Z, fixed, accepted⟩
      let Y := Function.update Z v (X v)
      have changeOne (w) (wne : w ≠ v) : Z w = Y w := (Function.update_of_ne wne ..).symm
      refine ⟨Y, ?_, (holds_eliminate_iff v F Y).mpr ⟨Z,changeOne,accepted⟩⟩
      intro w outside
      by_cases equal : w = v
      · subst w
        exact Function.update_self v (X v) Z
      · exact (changeOne w equal).symm.trans (fixed w (by simp [equal,outside]))

theorem project_countP_le (hidden : List V) (F : CNF V)
    (bounded : ∀ v ∈ hidden, occurrences F v ≤ 2) (q : V × Bool → Bool) :
    (project hidden F).flatten.countP q ≤ F.flatten.countP q := by
  induction hidden generalizing F with
  | nil => exact le_rfl
  | cons v rest ih =>
    have vBound := bounded v (by simp)
    have next := eliminate_count_le v F vBound
    have cap (j) (inside : j ∈ rest) : occurrences (eliminate v F) j ≤ 2 :=
      (next j).trans (bounded j (by simp [inside]))
    exact (ih (eliminate v F) cap).trans (step_count v F vBound q)

theorem project_counts (hidden : List V) (F : CNF V)
    (bounded : ∀ v ∈ hidden, occurrences F v ≤ 2) (w : V) :
    occurrences (project hidden F) w ≤ occurrences F w :=
  project_countP_le hidden F bounded (fun l => decide (l.1 = w))

theorem project_literals_le (hidden : List V) (F : CNF V)
    (bounded : ∀ v ∈ hidden, occurrences F v ≤ 2) :
    (project hidden F).flatten.length ≤ F.flatten.length := by
  simpa using project_countP_le hidden F bounded (fun _ => true)

theorem project_removed (hidden : List V) (F : CNF V)
    (bounded : ∀ v ∈ hidden, occurrences F v ≤ 2) :
    ∀ v ∈ hidden, occurrences (project hidden F) v = 0 := by
  induction hidden generalizing F with
  | nil => simp
  | cons v rest ih =>
    have vBound := bounded v (by simp)
    have next := eliminate_count_le v F vBound
    have cap (j) (inside : j ∈ rest) : occurrences (eliminate v F) j ≤ 2 :=
      (next j).trans (bounded j (by simp [inside]))
    intro w member
    rcases List.mem_cons.mp member with equal | deeper
    · subst w
      exact Nat.eq_zero_of_le_zero ((project_counts rest (eliminate v F) cap v).trans_eq
        (step_removed v F))
    · exact ih (eliminate v F) cap w deeper

/-- Existentially eliminating a finite set of read-twice variables preserves
all constraints on the remaining assignments and never increases their counts. -/
theorem exists_projection (hidden : Finset V) (F : CNF V)
    (bounded : ∀ v ∈ hidden, occurrences F v ≤ 2) :
    ∃ out : CNF V, (∀ v ∈ hidden, occurrences out v = 0) ∧
      (∀ v, occurrences out v ≤ occurrences F v) ∧
      ∀ X : V → Bool, Holds X out ↔
        ∃ Y : V → Bool, (∀ w ∉ hidden, Y w = X w) ∧ Holds Y F := by
  have cap : ∀ v ∈ hidden.toList, occurrences F v ≤ 2 := by simpa using bounded
  refine ⟨project hidden.toList F, ?_, project_counts hidden.toList F cap, ?_⟩
  · simpa using project_removed hidden.toList F cap
  · intro X
    simpa using holds_project_iff hidden.toList F X

end PEqualNP.ResolutionCover.SliceComparator.ReadTwiceProjection
