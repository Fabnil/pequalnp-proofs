"""Specialize the binary-circuit checker to certified state references."""


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new, 1)


def from_checker(core, strict_bounds=False, prefer_bounds=False):
    """Reuse the original induction with a semantic contract for references."""
    _, all_nodes = core.split("\ntheorem dagAllNodes ", 1)
    all_nodes, lower = ("theorem dagAllNodes " + all_nodes).split("\ntheorem lowerDag ", 1)
    lower, _ = ("theorem lowerDag " + lower).split("\ndef unpack ", 1)

    all_nodes = replace_once(all_nodes, "theorem dagAllNodes", "theorem dagAllNodesRef")
    all_nodes = replace_once(all_nodes, "{bounds : List (Nat × List Nat × Nat × Nat)}",
                             "{boundsFor : Nat → List (Nat × List Nat × Nat × Nat)}")
    all_nodes = replace_once(all_nodes, "{links : Nat → Nat → Option Nat}",
                             "{ref : Nat → Nat → DagState → Bool}")
    all_nodes = replace_once(all_nodes, "(hknown : KnownBin bounds)",
                             "(hknown : ∀ i, KnownBin (boundsFor i))")
    all_nodes = replace_once(all_nodes, "(hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)",
                             "(hsub : ∀ i, ∀ b ∈ boundsFor i, mask &&& b.1 = b.1) (snd : stock.Nodup)\n"
                             "    (good : RefSound mask goal count (dagTrace mask stock fuel forest) ref)")
    all_nodes = replace_once(all_nodes, "dagCheckNode mask goal bounds count\n      (dagTrace mask stock fuel forest) links i",
                             "checkNodeVia mask goal (boundsFor i)\n      (dagTrace mask stock fuel forest) ref i")
    all_nodes = replace_once(all_nodes, "unfold dagCheckNode at hchk", "unfold checkNodeVia at hchk")
    all_nodes = replace_once(all_nodes, "hgm hknown hsub hnd'", "hgm (hknown i) (hsub i) hnd'")
    all_nodes, last = all_nodes.split("          · unfold dagRef at href", 1)
    assert "hwEq ▸ hlive'" in last
    all_nodes += """          · obtain ⟨dest, saved, hdest, htr', heq, moved⟩ :=
              good (i + 1) (makeToken a b op keep) _ href
            exact ih (rem - 1) (by omega) dest saved hdest htr' heq k' (by omega) (moved k' hlive')
"""

    lower = replace_once(lower, "theorem lowerDag", "theorem lowerDagRef")
    lower = replace_once(lower, "{forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}",
                         "{boundsFor : Nat → List (Nat × List Nat × Nat × Nat)}\n"
                         "    {forest : Nat → Nat × Nat} {ref : Nat → Nat → DagState → Bool}")
    lower = replace_once(lower, "(dagRef count (dagTrace mask stock fuel forest) links 0)", "(ref 0)")
    lower = replace_once(lower, "(hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count\n"
                                "      (dagTrace mask stock fuel forest) links i = true)",
                         "(hknownFor : ∀ i, KnownBin (boundsFor i))\n"
                         "    (hsubFor : ∀ i, ∀ b ∈ boundsFor i, mask &&& b.1 = b.1)\n"
                         "    (good : RefSound mask goal count (dagTrace mask stock fuel forest) ref)\n"
                         "    (hnodes : ∀ i, 0 ≤ i → i < count → checkNodeVia mask goal (boundsFor i)\n"
                         "      (dagTrace mask stock fuel forest) ref i = true)")
    lower, last = lower.split("  · unfold dagRef at href", 1)
    assert "hwEq ▸ hlive'" in last
    lower += """  · obtain ⟨dest, saved, hdest, htr, heq, moved⟩ := good 0 tok _ href
    exact dagAllNodesRef hgm hknownFor hsubFor snd good hnodes fuel dest saved hdest htr heq k
      (by omega) (moved k hlive')
"""
    fast_rule = force_bound_selection() if strict_bounds else FAST_RULE
    if prefer_bounds:
        fast_rule = prefer_bound_selection(fast_rule)
    return CONTRACT + "\n" + all_nodes + "\n" + lower + fast_rule


CONTRACT = """
abbrev DagState := Nat × List Nat × List (Nat × Nat × Nat)

def RefSound (mask goal count : Nat) (states : Nat → Option DagState)
    (ref : Nat → Nat → DagState → Bool) : Prop :=
  ∀ parent tok st, ref parent tok st = true →
    ∃ dest saved, dest < count ∧ states dest = some saved ∧ saved.1 = st.1 ∧
      ∀ k, LiveBin mask goal k st.2.1.toFinset → LiveBin mask goal k saved.2.1.toFinset

def checkNodeVia (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option DagState) (ref : Nat → Nat → DagState → Bool) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (ref (i + 1)) st
"""


FAST_RULE = """
def chooseBounds : List (Nat × List Nat × Nat × Nat) → Nat → List (Nat × List Nat × Nat × Nat)
  | [], _ => []
  | b :: bs, bits =>
    let rest := chooseBounds bs (Nat.shiftRight bits 1)
    Bool.rec rest (b :: rest) (Nat.testBit bits 0)

theorem chooseBounds_mem {bs : List (Nat × List Nat × Nat × Nat)} (bits : Nat)
    {b : Nat × List Nat × Nat × Nat} (h : b ∈ chooseBounds bs bits) : b ∈ bs := by
  induction bs generalizing bits with
  | nil => simp [chooseBounds] at h
  | cons a tail ih =>
    cases e : Nat.testBit bits 0
    · simp only [chooseBounds, e] at h
      exact List.mem_cons_of_mem _ (ih _ h)
    · simp only [chooseBounds, e] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ h)

def checkNodeViaF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option DagState) (ref : Nat → Nat → DagState → Bool) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (ref (Nat.add i 1)) st

theorem checkNodeViaF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (states : Nat → Option DagState) (ref : Nat → Nat → DagState → Bool) (i : Nat) :
    checkNodeViaF mask goal bounds states ref i = checkNodeVia mask goal bounds states ref i := by
  unfold checkNodeViaF checkNodeVia
  cases states i with
  | none => rfl
  | some st => exact dagCheckChildrenF_eq hgoals _ st

theorem lowerDagRefF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)} {profile : Nat → Nat}
    {forest : Nat → Nat × Nat} {ref : Nat → Nat → DagState → Bool}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true) (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (good : RefSound mask goal count (dagTraceF mask stock fuel forest) ref)
    (hroots : dagCheckRootsF mask goal bounds (ref 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → checkNodeViaF mask goal (chooseBounds bounds (profile i))
      (dagTraceF mask stock fuel forest) ref i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at good hnodes
  rw [dagCheckRootsF_eq hgoals] at hroots
  have mem i b (hb : b ∈ chooseBounds bounds (profile i)) := chooseBounds_mem (profile i) hb
  refine lowerDagRef hgm hgnz hcs snd hknown hsub hroots
    (boundsFor := fun i => chooseBounds bounds (profile i))
    (fun i b hb => hknown b (mem i b hb)) (fun i b hb => hsub b (mem i b hb)) good ?_
  intro i hlo hhi
  have h := hnodes i hlo hhi
  rwa [checkNodeViaF_eq (fun b hb => hgoals b (mem i b hb))] at h
"""


def force_bound_selection():
    strict = """
def forceBoundList (bs : List (Nat × List Nat × Nat × Nat))
    (fn : List (Nat × List Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × List Nat × Nat × Nat) → Bool) → Bool)
    (fun k => k []) (fun b _ next k => next (fun tail => k (b :: tail))) bs) fn

theorem forceBoundList_eq (bs : List (Nat × List Nat × Nat × Nat))
    (fn : List (Nat × List Nat × Nat × Nat) → Bool) : forceBoundList bs fn = fn bs := by
  induction bs generalizing fn with
  | nil => rfl
  | cons b bs ih =>
    change forceBoundList bs (fun tail => fn (b :: tail)) = fn (b :: bs)
    exact ih _

"""
    source = replace_once(FAST_RULE, "def checkNodeViaF", strict + "def checkNodeViaF")
    source = replace_once(source, "| some st => dagCheckChildrenF mask goal bounds (ref (Nat.add i 1)) st",
                          "| some st => forceBoundList bounds (fun checked =>\n"
                          "      dagCheckChildrenF mask goal checked (ref (Nat.add i 1)) st)")
    source = replace_once(source, "| some st => exact dagCheckChildrenF_eq hgoals _ st",
                          "| some st => exact (forceBoundList_eq bounds _).trans (dagCheckChildrenF_eq hgoals _ st)")
    return source


def prefer_bound_selection(rule):
    preferred = """
def preferBoundIdx (i : Nat) (bs : List (Nat × List Nat × Nat × Nat)) :=
  if Nat.beq i 15 then bs
  else match bs[i]? with
  | none => bs
  | some b => b :: bs.eraseIdx i

theorem preferBoundIdx_mem {i : Nat} {bs : List (Nat × List Nat × Nat × Nat)}
    {b : Nat × List Nat × Nat × Nat} (hb : b ∈ preferBoundIdx i bs) : b ∈ bs := by
  unfold preferBoundIdx at hb
  split at hb
  · exact hb
  · split at hb
    · exact hb
    · rename_i a h
      rcases List.mem_cons.mp hb with rfl | ht
      · exact List.mem_of_getElem? h
      · exact List.mem_of_mem_eraseIdx ht

def profileBounds (bs : List (Nat × List Nat × Nat × Nat)) (profile : Nat) :=
  let first := Nat.land profile 15
  let second := Nat.land (Nat.shiftRight profile 4) 15
  let first' := if Nat.blt first second && Nat.blt second 15 then Nat.add first 1 else first
  preferBoundIdx first' (preferBoundIdx second (chooseBounds bs (Nat.shiftRight profile 8)))

theorem profileBounds_mem {bs : List (Nat × List Nat × Nat × Nat)} (profile : Nat)
    {b : Nat × List Nat × Nat × Nat} (hb : b ∈ profileBounds bs profile) : b ∈ bs := by
  unfold profileBounds at hb
  exact chooseBounds_mem _ (preferBoundIdx_mem (preferBoundIdx_mem hb))

"""
    rule = replace_once(rule, "theorem lowerDagRefF", preferred + "theorem lowerDagRefF")
    rule = rule.replace("chooseBounds bounds (profile i)", "profileBounds bounds (profile i)")
    return replace_once(rule, "chooseBounds_mem (profile i) hb", "profileBounds_mem (profile i) hb")


SYMMETRIC_REFS = """
def unpackPaged (pages : List Nat) (width pageBits i : Nat) : Nat :=
  unpackF (getDN pages (Nat.shiftRight i pageBits)) width
    (Nat.land i (Nat.sub (Nat.shiftLeft 1 pageBits) 1))

def unpackPagedWidths (pages : List (Nat × Nat)) (pageBits i : Nat) : Nat :=
  let page := pages.getD (Nat.shiftRight i pageBits) (0, 0)
  unpackF page.2 page.1 (Nat.land i (Nat.sub (Nat.shiftLeft 1 pageBits) 1))

def unpackForestPaged (row : Nat → Nat) (tBits : Nat) : Nat → Nat × Nat := fun i =>
  let code := row i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackForestRelative (row : Nat → Nat) (tBits : Nat) : Nat → Nat × Nat := fun i =>
  let code := row i
  let distance := Nat.shiftRight code tBits
  (Bool.rec (Nat.sub (Nat.add i 1) distance) 0 (Nat.beq distance 0),
    Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackLinksPaged (index entry : Nat → Nat) (sizeBits tokBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let start := index parent
    let sz := Nat.land start (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight start sizeBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := entry mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)

abbrev TableSymmetry (mask goal : Nat) :=
  {p : Equiv.Perm (Fin 64) // rowPull p mask = mask ∧ rowCanon p mask goal = goal}

def rowSort (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | w :: ws => insertSortedF (f w) (rowSort f ws)

theorem rowSort_mem (f : Nat → Nat) (ws : List Nat) (w : Nat) :
    w ∈ rowSort f ws ↔ w ∈ ws.map f := by
  induction ws with
  | nil => rfl
  | cons a as ih => simp only [rowSort, List.map_cons, insertSortedF_eq, insertSorted_mem, List.mem_cons, ih]

theorem rowSort_finset (f : Nat → Nat) (ws : List Nat) :
    (rowSort f ws).toFinset = ws.toFinset.image f := by
  ext w
  simp only [List.mem_toFinset, rowSort_mem, List.mem_map, Finset.mem_image]

def refMatches (mask goal : Nat) (syms : List (TableSymmetry mask goal))
    (sym : Nat) (saved st : DagState) : Bool :=
  if Nat.beq sym 0 then eqListN st.2.1 saved.2.1
  else match syms[sym]? with
  | none => false
  | some p => st.2.1.all (fun w => Nat.beq (canonF mask w) w) &&
      eqListN (rowSort (rowCanon p.val mask) st.2.1) saved.2.1

theorem refMatches_sound {mask goal : Nat} (hm : mask < 2 ^ 64)
    (syms : List (TableSymmetry mask goal)) (sym : Nat) (saved st : DagState)
    (hc : refMatches mask goal syms sym saved st = true) (k : Nat)
    (live : LiveBin mask goal k st.2.1.toFinset) : LiveBin mask goal k saved.2.1.toFinset := by
  unfold refMatches at hc
  split at hc
  · simp only [eqListN_eq, beq_iff_eq] at hc
    exact hc ▸ live
  · split at hc
    · contradiction
    · rename_i p hp
      simp only [Bool.and_eq_true, eqListN_eq, beq_iff_eq] at hc
      have hcanonical : ∀ w ∈ st.2.1.toFinset, canon mask w = w := by
        intro w hw
        have h := Nat.beq_eq.mp (List.all_eq_true.mp hc.1 w (List.mem_toFinset.mp hw))
        rwa [canonF_eq] at h
      have moved := liveBin_rowSymmetry p.val hm p.property.1 p.property.2 live hcanonical
      rw [← rowSort_finset, hc.2] at moved
      exact moved

def symDagRef (mask goal count bits : Nat) (syms : List (TableSymmetry mask goal))
    (states : Nat → Option DagState) (links : Nat → Nat → Option Nat)
    (parent tok : Nat) (st : DagState) : Bool :=
  match links parent tok with
  | none => false
  | some code =>
    let dest := Nat.shiftRight code bits
    let sym := Nat.land code (Nat.sub (Nat.shiftLeft 1 bits) 1)
    Nat.blt dest count &&
      (match states dest with
      | none => false
      | some saved => Nat.beq saved.1 st.1 && refMatches mask goal syms sym saved st)

theorem symDagRef_sound {mask goal count bits : Nat} (hm : mask < 2 ^ 64)
    (syms : List (TableSymmetry mask goal)) (states : Nat → Option DagState)
    (links : Nat → Nat → Option Nat) : RefSound mask goal count states
      (symDagRef mask goal count bits syms states links) := by
  intro parent tok st h
  unfold symDagRef at h
  split at h
  · contradiction
  · rename_i code heq
    simp only [Bool.and_eq_true] at h
    obtain ⟨hd, hmoves⟩ := h
    split at hmoves
    · contradiction
    · rename_i saved hstate
      simp only [Bool.and_eq_true] at hmoves
      obtain ⟨hf, hmatch⟩ := hmoves
      exact ⟨_, saved, Nat.blt_eq.mp hd, hstate, Nat.beq_eq.mp hf,
        refMatches_sound hm syms _ saved st hmatch⟩
"""


def fast_references():
    source = replace_once(SYMMETRIC_REFS,
                          "{p : Equiv.Perm (Fin 64) // rowPull p mask = mask ∧ rowCanon p mask goal = goal}",
                          "{s : ({p : Equiv.Perm (Fin 64) // rowPull p mask = mask ∧\n"
                          "      rowCanon p mask goal = goal}) × (Nat → Nat) //\n"
                          "    ∀ w, s.2 w = rowCanon s.1.val mask w}")
    source = replace_once(source, "eqListN (rowSort (rowCanon p.val mask) st.2.1) saved.2.1",
                          "eqListN (rowSort p.val.2 st.2.1) saved.2.1")
    source = replace_once(source, "have moved := liveBin_rowSymmetry p.val hm p.property.1 p.property.2 live hcanonical\n"
                          "      rw [← rowSort_finset, hc.2] at moved",
                          "have moved := liveBin_rowSymmetry p.val.1.val hm p.val.1.property.1 p.val.1.property.2 live hcanonical\n"
                          "      have haction : p.val.2 = rowCanon p.val.1.val mask := funext p.property\n"
                          "      rw [← haction, ← rowSort_finset, hc.2] at moved")
    return source
