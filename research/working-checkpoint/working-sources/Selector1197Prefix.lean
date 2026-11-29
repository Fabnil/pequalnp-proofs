import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1197_aux

-- The copy-cycle construction follows the one in L_lib_1193.
inductive Node (n k : Nat) where
  | base (u : Fin n)
  | outCopy (e : Fin k)
  | inCopy (e : Fin k)
  | arcSlot (e : Fin k)
  deriving DecidableEq

def nodeToFin {n k : Nat} : Node n k → Fin (n + 3 * k)
  | .base u => ⟨u.val, by omega⟩
  | .outCopy e => ⟨n + e.val, by omega⟩
  | .inCopy e => ⟨n + k + e.val, by omega⟩
  | .arcSlot e => ⟨n + 2 * k + e.val, by omega⟩

def finToNode {n k : Nat} (i : Fin (n + 3 * k)) : Node n k :=
  if h1 : i.val < n then .base ⟨i.val, h1⟩
  else if h2 : i.val < n + k then .outCopy ⟨i.val - n, by omega⟩
  else if h3 : i.val < n + 2 * k then .inCopy ⟨i.val - (n + k), by omega⟩
  else .arcSlot ⟨i.val - (n + 2 * k), by omega⟩

def nodeEquiv (n k : Nat) : Node n k ≃ Fin (n + 3 * k) where
  toFun := nodeToFin
  invFun := finToNode
  left_inv := by
    intro p
    cases p with
    | base u =>
      dsimp only [nodeToFin, finToNode]
      rw [dite_eq_left u.isLt]
    | outCopy e =>
      have := e.isLt
      dsimp only [nodeToFin, finToNode]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; apply Fin.ext; change n + e.val - n = e.val; omega
    | inCopy e =>
      have := e.isLt
      dsimp only [nodeToFin, finToNode]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; apply Fin.ext; change n + k + e.val - (n + k) = e.val; omega
    | arcSlot e =>
      have := e.isLt
      dsimp only [nodeToFin, finToNode]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 1; apply Fin.ext; change n + 2 * k + e.val - (n + 2 * k) = e.val; omega
  right_inv := by
    intro i
    have := i.isLt
    dsimp only [finToNode]
    split_ifs <;> apply Fin.ext <;> dsimp only [nodeToFin] <;> omega

def owner {n k : Nat} (src dst : Fin k → Fin n) : Node n k → Option (Fin n)
  | .base w => some w
  | .outCopy e => some (src e)
  | .inCopy e => some (dst e)
  | .arcSlot _ => none

def ringList {n k : Nat} (src dst : Fin k → Fin n) (w : Fin n) : List (Node n k) :=
  [.base w] ++
  ((List.finRange k).filter (fun e => decide (src e = w))).map Node.outCopy ++
  ((List.finRange k).filter (fun e => decide (dst e = w))).map Node.inCopy

lemma mem_ringList_iff {n k : Nat} (src dst : Fin k → Fin n)
    (w : Fin n) (p : Node n k) :
    p ∈ ringList src dst w ↔ owner src dst p = some w := by
  cases p <;> simp [ringList, owner]

lemma ringList_nodup {n k : Nat} (src dst : Fin k → Fin n) (w : Fin n) :
    (ringList src dst w).Nodup := by
  have hnd1 : (((List.finRange k).filter (fun e => decide (src e = w))).map (@Node.outCopy n k)).Nodup :=
    ((List.nodup_finRange k).filter _).map (fun _ _ h => by cases h; rfl)
  have hnd2 : (((List.finRange k).filter (fun e => decide (dst e = w))).map (@Node.inCopy n k)).Nodup :=
    ((List.nodup_finRange k).filter _).map (fun _ _ h => by cases h; rfl)
  dsimp only [ringList]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by simp, hnd1, ?_⟩, hnd2, ?_⟩
  · intro p hp q hq
    rcases List.mem_map.mp hq with ⟨e, _, rfl⟩
    simp at hp
    subst p
    intro h
    cases h
  · intro p hp q hq
    rcases List.mem_map.mp hq with ⟨e, _, rfl⟩
    rcases List.mem_append.mp hp with hp | hp
    · simp at hp
      subst p
      intro h
      cases h
    · rcases List.mem_map.mp hp with ⟨e', _, rfl⟩
      intro h
      cases h

def listNext {α : Type*} [DecidableEq α] (L : List α) (p : α) : Option α :=
  if h2 : 2 ≤ L.length then
    if hmem : p ∈ L then
      let idx := L.idxOf p
      some (L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)))
    else none
  else none

def listPrev {α : Type*} [DecidableEq α] (L : List α) (p : α) : Option α :=
  if h2 : 2 ≤ L.length then
    if hmem : p ∈ L then
      let idx := L.idxOf p
      some (L[(idx + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)))
    else none
  else none

lemma listNext_iff_listPrev {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup) (p q : α) :
    listNext L p = some q ↔ listPrev L q = some p := by
  dsimp only [listNext, listPrev]
  by_cases h2 : 2 ≤ L.length
  · rw [dite_eq_left h2, dite_eq_left h2]
    constructor
    · intro h
      by_cases hp : p ∈ L
      · rw [dite_eq_left hp] at h
        have hq_eq : L[(L.idxOf p + 1) % L.length]'(Nat.mod_lt _ (by omega)) = q :=
          Option.some.inj h
        have hq : q ∈ L := hq_eq ▸ List.getElem_mem _
        rw [dite_eq_left hq]
        congr 1
        have hp_idx : L.idxOf p < L.length := List.idxOf_lt_length_of_mem hp
        have hq_idx : L.idxOf q = (L.idxOf p + 1) % L.length := by
          rw [← hq_eq]
          exact List.Nodup.idxOf_getElem hnd _ (Nat.mod_lt _ (by omega))
        have hmod : ((L.idxOf p + 1) % L.length + L.length - 1) % L.length = L.idxOf p := by
          by_cases hlast : L.idxOf p + 1 = L.length
          · rw [hlast, Nat.mod_self, zero_add]
            have : L.length - 1 < L.length := by omega
            rw [Nat.mod_eq_of_lt this]; omega
          · have hlt : L.idxOf p + 1 < L.length := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have heq : L.idxOf p + 1 + L.length - 1 = L.idxOf p + L.length := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hp_idx]
        have hget : L[(L.idxOf q + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) =
            L[L.idxOf p]'hp_idx := by
          simp only [hq_idx, hmod]
        rw [hget]
        exact List.getElem_idxOf hp_idx
      · rw [dite_eq_right hp] at h; cases h
    · intro h
      by_cases hq : q ∈ L
      · rw [dite_eq_left hq] at h
        have hp_eq : L[(L.idxOf q + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) = p :=
          Option.some.inj h
        have hp : p ∈ L := hp_eq ▸ List.getElem_mem _
        rw [dite_eq_left hp]
        congr 1
        have hq_idx : L.idxOf q < L.length := List.idxOf_lt_length_of_mem hq
        have hp_idx : L.idxOf p = (L.idxOf q + L.length - 1) % L.length := by
          rw [← hp_eq]
          exact List.Nodup.idxOf_getElem hnd _ (Nat.mod_lt _ (by omega))
        have hmod : ((L.idxOf q + L.length - 1) % L.length + 1) % L.length = L.idxOf q := by
          by_cases hzero : L.idxOf q = 0
          · rw [hzero, zero_add]
            have hlt : L.length - 1 < L.length := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have heq : L.length - 1 + 1 = L.length := by omega
            rw [heq, Nat.mod_self]
          · have hpos : 1 ≤ L.idxOf q := by omega
            have hlt1 : L.idxOf q - 1 < L.length := by omega
            have heq : L.idxOf q + L.length - 1 = (L.idxOf q - 1) + L.length := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
            have heq2 : L.idxOf q - 1 + 1 = L.idxOf q := by omega
            rw [heq2, Nat.mod_eq_of_lt hq_idx]
        have hget : L[(L.idxOf p + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
            L[L.idxOf q]'hq_idx := by
          simp only [hp_idx, hmod]
        rw [hget]
        exact List.getElem_idxOf hq_idx
      · rw [dite_eq_right hq] at h; cases h
  · rw [dite_eq_right h2, dite_eq_right h2]
    simp

def ringNext {n k : Nat} (src dst : Fin k → Fin n) (p : Node n k) :
    Option (Node n k) :=
  match owner src dst p with
  | some w => listNext (ringList src dst w) p
  | none => none

def ringPrev {n k : Nat} (src dst : Fin k → Fin n) (p : Node n k) :
    Option (Node n k) :=
  match owner src dst p with
  | some w => listPrev (ringList src dst w) p
  | none => none

lemma ringNext_owner {n k : Nat} (src dst : Fin k → Fin n)
    (p q : Node n k) (h : ringNext src dst p = some q) :
    ∃ w, owner src dst p = some w ∧ owner src dst q = some w := by
  dsimp only [ringNext] at h
  cases hw : owner src dst p with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h
    dsimp only [listNext] at h
    split_ifs at h with h2 hmem
    have hq_eq := Option.some.inj h
    have hq_mem : q ∈ ringList src dst w := hq_eq ▸ List.getElem_mem _
    exact ⟨w, rfl, (mem_ringList_iff src dst w q).mp hq_mem⟩

lemma ringPrev_owner {n k : Nat} (src dst : Fin k → Fin n)
    (p q : Node n k) (h : ringPrev src dst p = some q) :
    ∃ w, owner src dst p = some w ∧ owner src dst q = some w := by
  dsimp only [ringPrev] at h
  cases hw : owner src dst p with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h
    dsimp only [listPrev] at h
    split_ifs at h with h2 hmem
    have hq_eq := Option.some.inj h
    have hq_mem : q ∈ ringList src dst w := hq_eq ▸ List.getElem_mem _
    exact ⟨w, rfl, (mem_ringList_iff src dst w q).mp hq_mem⟩

lemma ringNext_iff_ringPrev {n k : Nat} (src dst : Fin k → Fin n)
    (p q : Node n k) :
    ringNext src dst p = some q ↔ ringPrev src dst q = some p := by
  constructor
  · intro h
    rcases ringNext_owner src dst p q h with ⟨w, hwp, hwq⟩
    dsimp only [ringNext, ringPrev] at h ⊢
    rw [hwp] at h
    rw [hwq]
    exact (listNext_iff_listPrev _ (ringList_nodup src dst w) p q).mp h
  · intro h
    rcases ringPrev_owner src dst q p h with ⟨w, hwq, hwp⟩
    dsimp only [ringNext, ringPrev] at h ⊢
    rw [hwq] at h
    rw [hwp]
    exact (listNext_iff_listPrev _ (ringList_nodup src dst w) p q).mpr h

def ringNb {n k : Nat} (src dst : Fin k → Fin n) :
    Node n k × Bool → Option (Node n k × Bool)
  | (p, true) => (ringNext src dst p).map (fun q => (q, false))
  | (p, false) => (ringPrev src dst p).map (fun q => (q, true))

lemma ringNb_symm {n k : Nat} (src dst : Fin k → Fin n)
    (u v : Node n k × Bool) :
    ringNb src dst u = some v ↔ ringNb src dst v = some u := by
  rcases u with ⟨p, b⟩
  rcases v with ⟨q, c⟩
  cases b <;> cases c <;> simp [ringNb, ringNext_iff_ringPrev]

lemma ringNb_ne_self {n k : Nat} (src dst : Fin k → Fin n)
    (u : Node n k × Bool) :
    ringNb src dst u ≠ some u := by
  rcases u with ⟨p, b⟩
  cases b <;> simp [ringNb]

