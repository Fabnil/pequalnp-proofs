import PEqualNP.Defs

/- The list-based RUP replay and its soundness proof are adapted from
   open-goat/pequalnp-proofs, L_meta_9473.lean at 661aa6ad1563cdaa2ecce4b9124db0eeaaa33885
   (Apache-2.0). The PHP V=Fin 5 × Fin 4 trace below was found locally. -/

namespace PnpResearch.Php17

open PEqualNP.ProofComplexity PEqualNP.Search

variable {V : Type} [DecidableEq V]

def replay (db : List (List (Literal V))) (fs : List (Literal V)) : List Nat → Bool
  | [] => false
  | i :: trail =>
    match db[i]? with
    | none => false
    | some d =>
      match d.filter (fun l => !fs.contains l) with
      | [] => true
      | [l] => replay db (negLit l :: fs) trail
      | _ => false

theorem replay_sound (db : List (List (Literal V))) (Γ : Set (Clause V))
    (A : Set (Literal V)) (hd : ∀ d ∈ db, d.toFinset ∈ Γ)
    (trail : List Nat) (fs : List (Literal V))
    (hf : ∀ l ∈ fs, UPForces Γ A (negLit l)) (h : replay db fs trail = true) :
    ∃ D ∈ Γ, ∀ l ∈ D, UPForces Γ A (negLit l) := by
  induction trail generalizing fs with
  | nil => simp [replay] at h
  | cons i trail ih =>
    simp only [replay] at h
    split at h
    · contradiction
    next d he =>
      have hm := hd d (List.mem_of_getElem? he)
      split at h
      next hnil =>
        refine ⟨d.toFinset, hm, ?_⟩
        intro l hl
        have hld : l ∈ d := List.mem_toFinset.mp hl
        apply hf
        by_contra hn
        have : l ∈ d.filter (fun l => !fs.contains l) := by simp [hld, hn]
        rw [hnil] at this
        exact List.not_mem_nil this
      next l hsingle =>
        have hld : l ∈ d.filter (fun v => !fs.contains v) := by
          rw [hsingle]
          exact List.mem_cons_self
        have hu : UPForces Γ A l := by
          apply UPForces.unit hm (List.mem_toFinset.mpr (List.mem_filter.mp hld).1)
          intro v hv hne
          apply hf
          by_contra hn
          have hvd : v ∈ d := List.mem_toFinset.mp hv
          have : v ∈ d.filter (fun x => !fs.contains x) := by simp [hvd, hn]
          rw [hsingle] at this
          exact hne (List.mem_singleton.mp this)
        apply ih (negLit l :: fs) _ h
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · simpa [negLit] using hu
        · exact hf v hv
      next => contradiction

def verify (db : List (List (Literal V))) :
    List (List (Literal V) × List Nat) → Bool
  | [] => true
  | (c, trail) :: steps => replay db c trail && verify (db ++ [c]) steps

def learned (s : List (List (Literal V) × List Nat)) (ρ : List (Clause V)) :=
  s.foldl (fun acc p => p.1.toFinset :: acc) ρ

theorem verify_sound (F : Set (Clause V)) (steps : List (List (Literal V) × List Nat))
    (db : List (List (Literal V))) (ρ : List (Clause V)) (hr : IsRUPRun F ρ)
    (hd : ∀ d ∈ db, d.toFinset ∈ F ∪ {D | D ∈ ρ}) (h : verify db steps = true) :
    IsRUPRun F (learned steps ρ) := by
  induction steps generalizing db ρ with
  | nil => exact hr
  | cons head steps ih =>
    obtain ⟨c, trail⟩ := head
    have ⟨ht, hs⟩ := Bool.and_eq_true_iff.mp h
    have hc : IsRUP (F ∪ {D | D ∈ ρ}) c.toFinset := by
      apply replay_sound db _ _ hd trail c _ ht
      intro l hl
      exact UPForces.hyp ⟨l, List.mem_toFinset.mpr hl, rfl⟩
    apply ih (db ++ [c]) (c.toFinset :: ρ) (IsRUPRun.learn hr hc) _ hs
    intro d hmem
    rcases List.mem_append.mp hmem with hm | hm
    · rcases hd d hm with hF | hρ
      · exact Or.inl hF
      · exact Or.inr (List.mem_cons_of_mem _ hρ)
    · have he : d = c := by simpa using hm
      exact Or.inr (he ▸ List.mem_cons_self)

abbrev Board := Fin 5 × Fin 4

def row (p : Fin 5) : List (Literal Board) :=
  (List.finRange 4).map (fun h => ((p, h), true))

def block (p q : Fin 5) (h : Fin 4) : List (Literal Board) :=
  [((p, h), false), ((q, h), false)]

def input : List (List (Literal Board)) :=
  (List.finRange 5).map row ++ (List.finRange 4).flatMap (fun h =>
    (List.finRange 5).flatMap (fun p =>
      ((List.finRange 5).filter (fun q => p < q)).map (fun q => block p q h)))

theorem input_sound (d : List (Literal Board)) (hd : d ∈ input) :
    d.toFinset ∈ PHP 5 4 := by
  rcases List.mem_append.mp hd with hr | hb
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    left
    refine ⟨p, ?_⟩
    ext l
    simp [row]
  · obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp hb
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    right
    exact ⟨p, q, h, ne_of_lt (of_decide_eq_true (List.mem_filter.mp hq).2), by simp [block]⟩

def readLiteral (k : Nat) : Literal Board :=
  ((Fin.ofNat 5 (k / 2 / 4), Fin.ofNat 4 (k / 2)), decide (k % 2 = 0))

def steps : List (List (Literal Board) × List Nat) :=
  ([
    ([0, 27, 37], [17, 20, 22, 24, 28, 31, 33, 34, 0, 35, 36, 37, 38, 1, 2, 9]),
    ([18, 22, 37], [28, 31, 33, 34, 2, 6, 9, 12, 13, 45, 3, 37, 40, 44, 0, 1, 15]),
    ([22, 27, 38], [17, 20, 22, 24, 46, 4, 8, 11, 13, 14, 2, 26, 29, 32, 0, 1, 35]),
    ([15, 16, 24], [35, 39, 40, 41, 47, 3, 27, 30, 32, 34, 2, 16, 19, 23, 0, 4, 5, 8]),
    ([1, 12, 20], [5, 6, 7, 8, 48, 1, 15, 19, 20, 21, 2, 36, 42, 43, 3, 4, 27, 34]),
    ([2, 37], [28, 31, 33, 34, 49, 0, 35, 36, 37, 38, 45, 46, 3, 10, 12, 14, 19, 23, 1]),
    ([37], [28, 31, 33, 34, 49, 50, 15, 16, 17, 18, 46, 36, 39, 42, 43, 1, 3, 9, 10]),
    ([7, 28], [35, 36, 37, 38, 47, 51, 3, 7, 10, 12, 14, 4, 18, 21, 23, 1, 2, 25, 29]),
    ([2, 21], [26, 29, 32, 33, 52, 0, 5, 6, 7, 8, 48, 1, 19, 20, 21, 3, 4, 42, 44]),
    ([11, 22], [15, 19, 20, 21, 46, 53, 2, 6, 9, 12, 13, 4, 38, 41, 44, 0, 3, 25, 27]),
    ([7], [35, 36, 37, 38, 47, 51, 52, 54, 27, 30, 32, 49, 1, 9, 10, 11, 2, 4, 16, 23]),
    ([10, 33], [8, 11, 13, 14, 48, 51, 55, 1, 25, 29, 30, 0, 16, 17, 18, 2, 3, 42]),
    ([27], [17, 20, 22, 24, 50, 53, 55, 56, 4, 41, 43, 44, 2, 6, 9, 12, 0, 1, 25]),
    ([31], [37, 40, 42, 44, 47, 51, 54, 56, 4, 18, 23, 53, 2, 6, 9, 12, 0, 1, 25]),
    ([29], [27, 30, 32, 34, 49, 55, 57, 58, 0, 15, 16, 18, 56, 4, 41, 43, 1, 2, 9]),
    ([39], [38, 41, 43, 44, 51, 54, 56, 57, 59, 3, 7, 10, 12, 1, 25, 29, 0, 2, 16]),
    ([], [51, 55, 57, 58, 59, 60, 3, 7, 10, 12, 14, 4, 18, 21, 23, 53, 0, 2, 25, 39, 1])
    ] : List (List Nat × List Nat)).map (fun p => (p.1.map readLiteral, p.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem checked : verify input steps = true := by decide +kernel

/-- A seventeen-line RUP refutation for five pigeons and four holes. -/
theorem has_run : ∃ ρ : List (Clause Board), IsRUPRun (PHP 5 4) ρ ∧
    (∅ : Clause Board) ∈ ρ ∧ ρ.length = 17 := by
  refine ⟨learned steps [], ?_, by decide +kernel, by decide +kernel⟩
  exact verify_sound _ _ _ _ IsRUPRun.nil (fun d hd => Or.inl (input_sound d hd)) checked

end PnpResearch.Php17
