import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import PEqualNP.Defs

namespace Certificate46868

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 32

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

def norm (w : W) : W := if w.getLsbD 31 then ~~~w else w

theorem norm_not (w : W) : norm (~~~w) = norm w := by
  unfold norm
  simp only [BitVec.getLsbD_not, show decide (31 < 32) = true by decide, Bool.true_and]
  cases w.getLsbD 31 <;> simp [BitVec.not_not]

theorem norm_fixed (w : W) : norm (norm w) = norm w := by
  have h : norm w = w ∨ norm w = ~~~w := by unfold norm; split <;> simp_all
  rcases h with h | h
  · rw [h]; exact h
  · rw [h, norm_not, h]

def ops (a b : W) : List W :=
  [norm (a &&& b), norm (a ||| b), norm (a &&& ~~~b), norm (b &&& ~~~a)].filter (· != 0)

abbrev gate (a b : W) : Finset W := (ops a b).toFinset

theorem gate_comm (a b : W) : gate a b = gate b a := by
  ext z
  simp [ops, BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

abbrev Cut := Fin 32 × Fin 32

def cutBit (c : Cut) (w : W) : Bool := w.getLsbD c.1.val != w.getLsbD c.2.val

theorem cut_not (c : Cut) (w : W) : cutBit c (~~~w) = cutBit c w := by
  simp [cutBit, c.1.isLt, c.2.isLt]

theorem cut_norm (c : Cut) (w : W) : cutBit c (norm w) = cutBit c w := by
  unfold norm
  split <;> simp [cut_not]

theorem cut_gate (c : Cut) (a b z : W) (hz : z ∈ gate a b)
    (hd : cutBit c z = true) : cutBit c a = true ∨ cutBit c b = true := by
  by_contra! h
  have ha : a.getLsbD c.1.val = a.getLsbD c.2.val := by simpa [cutBit] using h.1
  have hb : b.getLsbD c.1.val = b.getLsbD c.2.val := by simpa [cutBit] using h.2
  have hz' := (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
  rcases hz' with rfl | rfl | rfl | rfl <;> rw [cut_norm] at hd <;>
    simp only [cutBit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
      c.1.isLt, c.2.isLt, decide_true, Bool.true_and, ha, hb] at hd <;> simp at hd

def wireMask (cs : List Cut) (w : W) : Nat :=
  cs.foldr (fun c mask => Nat.bit (cutBit c w) mask) 0

theorem wireMask_bit (cs : List Cut) (w : W) (i : Nat) :
    (wireMask cs w).testBit i = (cs[i]?.map fun c => cutBit c w).getD false := by
  induction cs generalizing i with
  | nil => simp [wireMask]
  | cons c cs ih =>
    cases i with
    | zero => simp [wireMask]
    | succ i => simpa [wireMask, Nat.testBit_bit_succ] using ih i

def unionMask (cs : List Cut) (ws : List W) : Nat :=
  ws.foldr (fun w mask => wireMask cs w ||| mask) 0

theorem unionMask_bit (cs : List Cut) (ws : List W) (i : Nat) :
    (unionMask cs ws).testBit i = true ↔ ∃ w ∈ ws, (wireMask cs w).testBit i = true := by
  induction ws with
  | nil => simp [unionMask]
  | cons w ws ih =>
    change ((wireMask cs w ||| unionMask cs ws).testBit i = true) ↔ _
    simp [ih]

def covers (cs : List Cut) (g : W) (ws : List W) : Bool :=
  wireMask cs g &&& unionMask cs ws == wireMask cs g

theorem covers_of_live (cs : List Cut) (g : W) (ws : List W) (k : Nat)
    (h : live gate g k ws.toFinset) : covers cs g ws = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hg : (wireMask cs g).testBit i
  · simp
  · have hg' := hg
    rw [wireMask_bit] at hg'
    cases hcs : cs[i]? with
    | none => simp [hcs] at hg'
    | some c =>
      obtain ⟨w, hw, hd⟩ := live_separates (fun w => cutBit c w = true)
        (by simpa [hcs] using hg') (cut_gate c) h
      have hu : (unionMask cs ws).testBit i = true := (unionMask_bit cs ws i).mpr
        ⟨w, List.mem_toFinset.mp hw, by simpa [wireMask_bit, hcs] using hd⟩
      simp [hu]

def children (cs : List Cut) (g : W) (fuel : Nat) (ws : List W) : List (List W) :=
  (pairs ws).flatMap fun (a, b, rest) =>
    (ops a b).flatMap fun w =>
      if (a :: b :: rest).contains w then []
      else (keepChoices a b rest).filterMap fun kept =>
        if decide (kept.length ≤ fuel) && covers cs g (w :: kept) then some (w :: kept) else none

theorem children_complete (cs : List Cut) {g : W} {fuel : Nat} {ws : List W}
    (hn : ws.Nodup) (h : live gate g (fuel+1) ws.toFinset) :
    g ∈ ws ∨ ∃ child ∈ children cs g fuel ws, child.Nodup ∧ live gate g fuel child.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · left
    apply List.mem_toFinset.mp
    rw [done]
    simp
  · right
    obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have step {u v : W} (hpair : (u,v,r) ∈ pairs ws) (perm : ws.Perm (u :: v :: r))
        (hset : ws.toFinset = insert u (insert v needed)) (hop : z ∈ gate u v) :
        ∃ child ∈ children cs g fuel ws, child.Nodup ∧ live gate g fuel child.toFinset := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live gate g fuel (z :: kept).toFinset := by simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have hnew : z ∉ u :: v :: r := by
        intro hz
        exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hz))
      refine ⟨z :: kept, ?_, hnd, hl⟩
      unfold children
      apply List.mem_flatMap.mpr ⟨(u, v, r), hpair, ?_⟩
      apply List.mem_flatMap.mpr ⟨z, List.mem_toFinset.mp hop, ?_⟩
      simp only [List.contains_eq_mem, decide_eq_true_eq, hnew, ite_false, List.mem_filterMap]
      exact ⟨kept, hk, by simp [show kept.length ≤ fuel by omega, covers_of_live cs g _ fuel hl]⟩
    rcases hm with direct | swap
    · exact step direct hp hs hz
    · exact step swap (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (gate_comm a b ▸ hz)

def rowOK (cs : List Cut) (g : W) (fuel : Nat) (closed : List W → Bool) (ws : List W) : Bool :=
  !ws.contains g && match fuel with
  | 0 => true
  | k+1 => (children cs g k ws).all closed

theorem row_reject (cs : List Cut) (g : W) {fuel : Nat} {closed : List W → Bool} {ws : List W}
    (hn : ws.Nodup) (hrow : rowOK cs g fuel closed ws = true)
    (hprev : ∀ k, fuel = k+1 → ∀ child, child.Nodup → closed child = true →
      ¬live gate g k child.toFinset) : ¬live gate g fuel ws.toFinset := by
  intro proof
  have hx : g ∉ ws := by
    have hgoal := (Bool.and_eq_true_iff.mp hrow).1
    simpa using hgoal
  cases fuel with
  | zero => exact hx (List.mem_toFinset.mp (proof.symm ▸ Finset.mem_singleton_self g))
  | succ k =>
    rcases children_complete cs hn proof with here | ⟨child, hc, hnchild, later⟩
    · exact hx here
    · exact hprev k rfl child hnchild (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hrow).2 child hc) later

abbrev AssignmentPerm := Equiv.Perm (Fin 32)

def lastAssignment : Fin 32 := ⟨31, by decide⟩

def swizzle (u : AssignmentPerm) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 32 => w.getLsbD (u i).val)).cast (by simp)

theorem swizzle_bit (u : AssignmentPerm) (w : W) (i : Fin 32) :
    (swizzle u w).getLsbD i.val = w.getLsbD (u i).val := by
  simp only [swizzle, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]

theorem word_ext {x y : W} (h : ∀ i : Fin 32, x.getLsbD i.val = y.getLsbD i.val) : x = y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simpa only [BitVec.getLsbD_eq_getElem hi] using h ⟨i, hi⟩

theorem swizzle_injective (u : AssignmentPerm) : Function.Injective (swizzle u) := by
  intro a b h
  apply word_ext
  intro i
  have e := congrArg (fun w : W => w.getLsbD (u.symm i).val) h
  simpa only [swizzle_bit, Equiv.apply_symm_apply] using e

theorem swizzle_and (u : AssignmentPerm) (a b : W) :
    swizzle u (a &&& b) = swizzle u a &&& swizzle u b := by
  apply word_ext; intro i
  simp only [BitVec.getLsbD_and, swizzle_bit]

theorem swizzle_or (u : AssignmentPerm) (a b : W) :
    swizzle u (a ||| b) = swizzle u a ||| swizzle u b := by
  apply word_ext; intro i
  simp only [BitVec.getLsbD_or, swizzle_bit]

theorem swizzle_not (u : AssignmentPerm) (a : W) : swizzle u (~~~a) = ~~~swizzle u a := by
  apply word_ext; intro i
  simp only [BitVec.getLsbD_not, swizzle_bit, i.isLt, (u i).isLt, decide_true, Bool.true_and]

theorem swizzle_zero (u : AssignmentPerm) : swizzle u 0 = 0 := by
  apply word_ext; intro i
  change (swizzle u (0#32)).getLsbD i.val = (0#32).getLsbD i.val
  simp only [swizzle_bit, BitVec.getLsbD_zero]

theorem swizzle_norm (u : AssignmentPerm) (hu : u lastAssignment = lastAssignment) (a : W) :
    swizzle u (norm a) = norm (swizzle u a) := by
  have e : (swizzle u a).getLsbD 31 = a.getLsbD 31 := by
    have e' := swizzle_bit u a lastAssignment
    rw [hu] at e'
    exact e'
  simp only [norm, e]
  split <;> simp [swizzle_not]

theorem gate_swizzle (u : AssignmentPerm) (hu : u lastAssignment = lastAssignment)
    {a b z : W} (hz : z ∈ gate a b) : swizzle u z ∈ gate (swizzle u a) (swizzle u b) := by
  have old := List.mem_filter.mp (List.mem_toFinset.mp hz)
  have nz : swizzle u z ≠ 0 := by
    intro eq
    have hzero := swizzle_injective u (eq.trans (swizzle_zero u).symm)
    simpa [hzero] using old.2
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨?_, by simpa using nz⟩
  have zin := old.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at zin ⊢
  rcases zin with rfl | rfl | rfl | rfl <;>
    simp [swizzle_norm u hu, swizzle_or, swizzle_and, swizzle_not]

theorem live_swizzle (u : AssignmentPerm) (hu : u lastAssignment = lastAssignment)
    {g : W} (hg : swizzle u g = g) {fuel : Nat} {s : Finset W} (h : live gate g fuel s) :
    live gate g fuel (s.image (swizzle u)) := by
  induction fuel generalizing s with
  | zero =>
    change s = {g} at h
    show s.image (swizzle u) = {g}
    simp [h, hg]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, he, tail⟩
    · exact .inl (ih skip)
    · have under : swizzle u z ∉ s.image (swizzle u) := by
        intro hv
        obtain ⟨v, hvs, eq⟩ := Finset.mem_image.mp hv
        exact hout (swizzle_injective u eq ▸ hvs)
      refine .inr ⟨swizzle u a, Finset.mem_image_of_mem _ ha, swizzle u b,
        Finset.mem_image_of_mem _ hb, fun eq => hab (swizzle_injective u eq), swizzle u z,
        gate_swizzle u hu hz, under, rest.image (swizzle u), ?_, ?_⟩
      · simp [he]
      · simpa using ih tail

def insertWord (w : W) : List W → List W
  | [] => [w]
  | a :: ws => if w.toNat ≤ a.toNat then w :: a :: ws else a :: insertWord w ws

theorem insertWord_perm (w : W) (ws : List W) : (insertWord w ws).Perm (w :: ws) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    simp only [insertWord]
    split
    · rfl
    · exact (ih.cons a).trans (.swap _ _ _)

def sorted : List W → List W
  | [] => []
  | w :: ws => insertWord w (sorted ws)

theorem sorted_perm (ws : List W) : (sorted ws).Perm ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact (insertWord_perm w (sorted ws)).trans (ih.cons w)

theorem swizzle_list (u : AssignmentPerm) (hu : u lastAssignment = lastAssignment)
    {g : W} (hg : swizzle u g = g) {fuel : Nat} {ws : List W} (h : live gate g fuel ws.toFinset) :
    live gate g fuel (sorted (ws.map (swizzle u))).toFinset := by
  have hs := live_swizzle u hu hg h
  convert hs using 1
  ext w
  have hp := sorted_perm (ws.map (swizzle u))
  simp [hp.mem_iff]

theorem swizzle_sorted_nodup (u : AssignmentPerm) {ws : List W} (h : ws.Nodup) :
    (sorted (ws.map (swizzle u))).Nodup := by
  apply (sorted_perm _).nodup_iff.mpr
  exact List.Nodup.map (swizzle_injective u) h

def symLookup (perms : List AssignmentPerm) (inPrevious : List W → Bool) (ws : List W) : Bool :=
  perms.any fun u => inPrevious (sorted (ws.map (swizzle u)))

theorem symLookup_reject (perms : List AssignmentPerm) (inPrevious : List W → Bool)
    {g : W} {fuel : Nat} {ws : List W}
    (hPerms : ∀ u ∈ perms, u lastAssignment = lastAssignment ∧ swizzle u g = g)
    (hPrev : ∀ ts, ts.Nodup → inPrevious ts = true → ¬live gate g fuel ts.toFinset)
    (hn : ws.Nodup) (hlookup : symLookup perms inPrevious ws = true) : ¬live gate g fuel ws.toFinset := by
  obtain ⟨u, hu, found⟩ := List.any_eq_true.mp hlookup
  have rules := hPerms u hu
  intro h
  exact hPrev _ (swizzle_sorted_nodup u hn) found (swizzle_list u rules.1 rules.2 h)

inductive StateTree where
  | empty
  | branch (key : Nat) (less greater : StateTree)

def StateTree.contains (code : Nat) : StateTree → Bool
  | .empty => false
  | .branch key less greater =>
    if code = key then true
    else if code < key then less.contains code else greater.contains code

def StateTree.allKeys (p : Nat → Bool) : StateTree → Bool
  | .empty => true
  | .branch key less greater => p key && (less.allKeys p && greater.allKeys p)

theorem StateTree.allKeys_of_contains (tree : StateTree) (p : Nat → Bool) (code : Nat)
    (hcheck : tree.allKeys p = true) (hhit : tree.contains code = true) : p code = true := by
  induction tree with
  | empty => simp [contains] at hhit
  | branch key less greater hl hr =>
    have check := Bool.and_eq_true_iff.mp hcheck
    by_cases eq : code = key
    · exact eq.symm ▸ check.1
    · have sub := Bool.and_eq_true_iff.mp check.2
      by_cases lt : code < key
      · exact hl sub.1 (by simpa [contains, eq, lt] using hhit)
      · exact hr sub.2 (by simpa [contains, eq, lt] using hhit)

private def radix : Nat := 4294967296

def encode : List W → Nat
  | [] => 1
  | w :: rest => w.toNat + radix * encode rest

def decode : Nat → Nat → List W
  | 0, _ => []
  | k+1, code =>
    if code = 1 then [] else BitVec.ofNat 32 code :: decode k (code / radix)

theorem encode_positive (ws : List W) : 0 < encode ws := by
  induction ws with
  | nil => decide
  | cons w rest ih =>
    have pos : 0 < radix * encode rest := Nat.mul_pos (by decide) ih
    exact Nat.lt_of_lt_of_le pos (Nat.le_add_left ..)

theorem decode_encode (ws : List W) (k : Nat) (hw : ws.length ≤ k) : decode k (encode ws) = ws := by
  induction ws generalizing k with
  | nil => cases k <;> rfl
  | cons w rest ih =>
    cases k with
    | zero => simp at hw
    | succ k =>
      have hk : rest.length ≤ k := Nat.le_of_succ_le_succ hw
      have hlt : w.toNat < radix := w.isLt
      have mul : radix ≤ radix * encode rest := by
        exact Nat.le_mul_of_pos_right _ (encode_positive rest)
      have ne : w.toNat + radix * encode rest ≠ 1 := by
        have one : 1 < radix := by decide
        omega
      have div : (w.toNat + radix * encode rest) / radix = encode rest := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, Nat.zero_add]
      have word : BitVec.ofNat 32 (w.toNat + radix * encode rest) = w := by
        apply BitVec.eq_of_toNat_eq
        change (w.toNat + radix * encode rest) % radix = w.toNat
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      simp only [encode, decode, ne, ite_false, div, word, ih k hk]

def checkLevel (cs : List Cut) (g : W) (perms : List AssignmentPerm)
    (tables : Nat → StateTree) (fuel : Nat) : Bool :=
  let previous := symLookup perms (fun ws => (tables (fuel-1)).contains (encode ws))
  (tables fuel).allKeys fun key =>
    let ws := decode (fuel+1) key
    decide ws.Nodup && rowOK cs g fuel previous ws

theorem checked_tables_reject (cs : List Cut) (g : W) (perms : List AssignmentPerm)
    (tables : Nat → StateTree) (fuel : Nat) (ws : List W)
    (hPerms : ∀ u ∈ perms, u lastAssignment = lastAssignment ∧ swizzle u g = g)
    (hLevels : ∀ k ≤ fuel, checkLevel cs g perms tables k = true)
    (hNodup : ws.Nodup) (hit : (tables fuel).contains (encode ws) = true) :
    ¬live gate g fuel ws.toFinset := by
  induction fuel generalizing ws with
  | zero =>
    intro hLive
    have hw := live_card hLive
    rw [List.toFinset_card_of_nodup hNodup] at hw
    have ok := (tables 0).allKeys_of_contains _ _ (hLevels 0 (Nat.le_refl 0)) hit
    have hrow := (Bool.and_eq_true_iff.mp ok).2
    rw [decode_encode ws 1 hw] at hrow
    exact row_reject cs g hNodup hrow (by simp) hLive
  | succ k ih =>
    intro hLive
    have hw := live_card hLive
    rw [List.toFinset_card_of_nodup hNodup] at hw
    have ok := (tables (k+1)).allKeys_of_contains _ _ (hLevels _ (Nat.le_refl _)) hit
    have hrow := (Bool.and_eq_true_iff.mp ok).2
    rw [decode_encode ws (k+1+1) hw] at hrow
    apply row_reject cs g hNodup hrow ?_ hLive
    intro j he child hn entry
    have eq : j = k := Nat.succ.inj he.symm
    subst j
    apply symLookup_reject _ _ hPerms ?_ hn entry
    intro ts hts found
    exact ih ts (fun j hj => hLevels j (Nat.le_succ_of_le hj)) hts found

theorem checked_tables_refute_build (cs : List Cut) (g : W) (perms : List AssignmentPerm)
    (tables : Nat → StateTree) (fuel : Nat) (roots : List W)
    (hPerms : ∀ u ∈ perms, u lastAssignment = lastAssignment ∧ swizzle u g = g)
    (hLevels : ∀ k ≤ fuel, checkLevel cs g perms tables k = true)
    (hNodup : roots.Nodup) (hit : (tables fuel).contains (encode roots) = true)
    (essential : ∀ x ∈ roots, ∃ c : Cut, cutBit c g = true ∧
      ∀ y ∈ roots, cutBit c y = true → y = x) : ¬build gate g fuel roots.toFinset := by
  intro h
  obtain ⟨s, hs, hl⟩ := compress h
  have eq : s = roots.toFinset := by
    apply Finset.Subset.antisymm hs
    intro x hx
    obtain ⟨c, hg, he⟩ := essential x (List.mem_toFinset.mp hx)
    obtain ⟨y, hy, hd⟩ := live_separates (fun w => cutBit c w = true) hg (cut_gate c) hl
    exact he y (List.mem_toFinset.mp (hs hy)) hd ▸ hy
  exact checked_tables_reject cs g perms tables fuel roots hPerms hLevels hNodup hit (eq ▸ hl)

def wordAvailable (bank : Finset W) (w : W) : Prop := norm w = 0 ∨ norm w ∈ bank

def wordReachable (bank : Finset W) (w : W) : Prop := wordAvailable bank w ∨
  ∃ a ∈ bank, ∃ b ∈ bank, a ≠ b ∧ ∃ z ∈ gate a b, wordAvailable (insert z bank) w

theorem norm_sides (w : W) : w = norm w ∨ w = ~~~norm w := by
  unfold norm
  split <;> simp

theorem wordAvailable_not {bank : Finset W} {w : W} :
    wordAvailable bank (~~~w) ↔ wordAvailable bank w := by
  simp only [wordAvailable, norm_not]

theorem wordReachable_not {bank : Finset W} {w : W} :
    wordReachable bank (~~~w) ↔ wordReachable bank w := by
  simp only [wordReachable, wordAvailable_not]

theorem wordAvailable_insert {bank : Finset W} {w : W} (z : W) (h : wordAvailable bank w) :
    wordAvailable (insert z bank) w := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (Finset.mem_insert_of_mem h)

theorem word_and_reach {bank : Finset W} {x y : W}
    (hx : wordAvailable bank x) (hy : wordAvailable bank y) : wordReachable bank (x &&& y) := by
  have zero : wordAvailable bank (0#32) := .inl (by decide)
  let a := norm x
  let b := norm y
  have ha : a = 0 ∨ a ∈ bank := hx
  have hb : b = 0 ∨ b ∈ bank := hy
  by_cases ha0 : a = 0
  · rcases norm_sides x with e | e
    · rw [show x = (0#32) from e.trans ha0, BitVec.zero_and]
      exact .inl zero
    · rw [show x = ~~~(0#32) from e.trans (congrArg (~~~·) ha0)]
      change wordReachable bank (BitVec.allOnes 32 &&& y)
      rw [BitVec.allOnes_and]
      exact .inl hy
  by_cases hb0 : b = 0
  · rcases norm_sides y with e | e
    · rw [show y = (0#32) from e.trans hb0, BitVec.and_zero]
      exact .inl zero
    · rw [show y = ~~~(0#32) from e.trans (congrArg (~~~·) hb0)]
      change wordReachable bank (x &&& BitVec.allOnes 32)
      rw [BitVec.and_allOnes]
      exact .inl hx
  have hma := ha.resolve_left ha0
  have hmb := hb.resolve_left hb0
  have xs : x = a ∨ x = ~~~a := norm_sides x
  have ys : y = b ∨ y = ~~~b := norm_sides y
  by_cases eq : a = b
  · have hword : wordAvailable bank a := .inr ((norm_fixed x).symm ▸ hma)
    have hdual : wordAvailable bank (~~~a) := wordAvailable_not.mpr hword
    rw [← eq] at ys
    rcases xs with ex | ex <;> rcases ys with ey | ey <;> rw [ex, ey]
    · rw [BitVec.and_self]; exact .inl hword
    · rw [BitVec.and_not_self]; exact .inl zero
    · rw [BitVec.not_and_self]; exact .inl zero
    · rw [BitVec.and_self]; exact .inl hdual
  have lift (z : W) (h : norm z ∈
      [norm (a &&& b), norm (a ||| b), norm (a &&& ~~~b), norm (b &&& ~~~a)]) : wordReachable bank z := by
    by_cases e : norm z = 0
    · exact .inl (.inl e)
    · have hop : norm z ∈ gate a b :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h, by simpa only [bne_iff_ne] using e⟩)
      exact .inr ⟨a, hma, b, hmb, eq, norm z, hop, .inr (Finset.mem_insert_self ..)⟩
  rcases xs with ex | ex <;> rcases ys with ey | ey <;> rw [ex, ey]
  · exact lift _ (by simp)
  · exact lift _ (by simp)
  · exact lift _ (by simp [BitVec.and_comm (~~~a) b])
  · exact lift _ (by simp only [← BitVec.not_or, norm_not]; simp)

theorem word_or_reach {bank : Finset W} {x y : W}
    (hx : wordAvailable bank x) (hy : wordAvailable bank y) : wordReachable bank (x ||| y) := by
  have h := word_and_reach (wordAvailable_not.mpr hx) (wordAvailable_not.mpr hy)
  simpa only [BitVec.not_and, BitVec.not_not] using wordReachable_not.mpr h

section ProgramProjection

variable {D : Type}

def fromFunction (points : Fin 32 → D) (f : D → Bool) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 32 => f (points i))).cast (by simp)

theorem fromFunction_bit (points : Fin 32 → D) (f : D → Bool) (i : Fin 32) :
    (fromFunction points f).getLsbD i.val = f (points i) := by
  simp only [fromFunction, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]

def freeAvailable (s : Set (D → Bool)) (f : D → Bool) : Prop :=
  (∃ value : Bool, f = fun _ => value) ∨ ∃ a ∈ s, f = a ∨ f = fun x => !a x

def combine (t : Bool) (a b : D → Bool) : D → Bool :=
  fun x => if t then a x && b x else a x || b x

def freeProgram : Set (D → Bool) → (D → Bool) → Nat → Prop
  | s, f, 0 => freeAvailable s f
  | s, f, k+1 => ∃ (t : Bool) (a b : D → Bool), freeAvailable s a ∧ freeAvailable s b ∧
      freeProgram (insert (combine t a b) s) f k

theorem fromFunction_const (points : Fin 32 → D) (value : Bool) :
    fromFunction points (fun _ => value) = (if value then ~~~(0#32) else 0#32) := by
  apply word_ext; intro i
  rw [fromFunction_bit]
  cases value
  · change false = (0#32).getLsbD i.val
    rw [BitVec.getLsbD_zero]
  · change true = (~~~(0#32)).getLsbD i.val
    simp only [BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and, BitVec.getLsbD_zero, Bool.not_false]

theorem fromFunction_not (points : Fin 32 → D) (f : D → Bool) :
    fromFunction points (fun x => !f x) = ~~~fromFunction points f := by
  apply word_ext; intro i
  simp only [fromFunction_bit, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]

theorem fromFunction_combine (points : Fin 32 → D) (t : Bool) (a b : D → Bool) :
    fromFunction points (combine t a b) =
      if t then fromFunction points a &&& fromFunction points b
      else fromFunction points a ||| fromFunction points b := by
  apply word_ext; intro i
  cases t <;> simp only [fromFunction_bit, combine, Bool.false_eq_true, ite_false, ite_true,
    BitVec.getLsbD_and, BitVec.getLsbD_or]

theorem available_project (points : Fin 32 → D) {s : Set (D → Bool)} {f : D → Bool}
    {bank : Finset W} (inv : ∀ w ∈ s, wordAvailable bank (fromFunction points w))
    (h : freeAvailable s f) : wordAvailable bank (fromFunction points f) := by
  rcases h with ⟨value, rfl⟩ | ⟨w, hw, rfl | rfl⟩
  · have zero : wordAvailable bank (0#32) := .inl (by decide)
    rw [fromFunction_const]
    cases value
    · exact zero
    · exact wordAvailable_not.mpr zero
  · exact inv _ hw
  · rw [fromFunction_not]
    exact wordAvailable_not.mpr (inv _ hw)

theorem program_project (points : Fin 32 → D) {s : Set (D → Bool)} {f : D → Bool}
    {k : Nat} (p : freeProgram s f k) (nonzero : norm (fromFunction points f) ≠ 0) :
    ∀ bank : Finset W, (∀ w ∈ s, wordAvailable bank (fromFunction points w)) →
      build gate (norm (fromFunction points f)) k bank := by
  induction k generalizing s with
  | zero =>
    intro bank inv
    exact (available_project points inv p).resolve_left nonzero
  | succ k ih =>
    intro bank inv
    rcases p with ⟨t,a,b,ha,hb,rest⟩
    have wa := available_project points inv ha
    have wb := available_project points inv hb
    have hz : wordReachable bank (fromFunction points (combine t a b)) := by
      rw [fromFunction_combine]
      cases t
      · exact word_or_reach wa wb
      · exact word_and_reach wa wb
    rcases hz with held | ⟨u, hu, v, hv, hne, z, hz, added⟩
    · refine .inl (ih rest bank ?_)
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact held
      · exact inv _ hw
    · refine .inr ⟨u,hu,v,hv,hne,z,hz,ih rest (insert z bank) ?_⟩
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact added
      · exact wordAvailable_insert _ (inv _ hw)

theorem build_grow {g : W} {roots : Finset W} {k m : Nat}
    (h : build gate g k roots) (hk : k ≤ m) : build gate g m roots := by
  induction hk with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem program_lower_of_reject (points : Fin 32 → D) {s : Set (D → Bool)} {f : D → Bool}
    {bank : Finset W} {fuel : Nat} (inv : ∀ w ∈ s, wordAvailable bank (fromFunction points w))
    (nonzero : norm (fromFunction points f) ≠ 0)
    (reject : ¬build gate (norm (fromFunction points f)) fuel bank) :
    ∀ k, freeProgram s f k → fuel + 1 ≤ k := by
  intro k p
  by_contra! neg
  exact reject (build_grow (program_project points p nonzero bank inv) (by omega))

end ProgramProjection

end Certificate46868



namespace Certificate46868.FastRows

def forceNat {α : Type} (n : Nat) (continuation : Nat → α) : α :=
  Nat.rec (continuation 0) (fun k _ => continuation (k + 1)) n

theorem forceNat_eq {α : Type} (n : Nat) (continuation : Nat → α) :
    forceNat n continuation = continuation n := by cases n <;> rfl

def forceWord {α : Type} (w : W) (continuation : W → α) : α :=
  forceNat w.toNat fun k => continuation (BitVec.ofNat 32 k)

theorem forceWord_eq {α : Type} (w : W) (continuation : W → α) :
    forceWord w continuation = continuation w := by simp [forceWord, forceNat_eq]

def forceWords (ws : List W) (continuation : List W → Bool) : Bool :=
  match ws with
  | [] => continuation []
  | w :: rest => forceWord w fun head => forceWords rest fun tail => continuation (head :: tail)

theorem forceWords_eq (ws : List W) (continuation : List W → Bool) :
    forceWords ws continuation = continuation ws := by
  induction ws generalizing continuation with
  | nil => rfl
  | cons w rest ih => simp [forceWords, forceWord_eq, ih]

def retainedMasks (a b : W) (rest : List W) (am bm rm : Nat) : List (List W × Nat) :=
  [(rest, rm), (a :: rest, am ||| rm), (b :: rest, bm ||| rm), (a :: b :: rest, am ||| (bm ||| rm))]

def childrenFast (cs : List Cut) (g : W) (fuel : Nat) (ws : List W) : List (List W) :=
  forceNat (wireMask cs g) fun goalMask =>
    (pairs ws).flatMap fun (a, b, rest) =>
      forceNat (wireMask cs a) fun am =>
      forceNat (wireMask cs b) fun bm =>
      forceNat (unionMask cs rest) fun rm =>
        (ops a b).flatMap fun w =>
          forceWord w fun z =>
            if (a :: b :: rest).contains z then [] else
              forceNat (wireMask cs z) fun zm =>
                (retainedMasks a b rest am bm rm).filterMap fun (kept, existing) =>
                  if decide (kept.length ≤ fuel) && (goalMask &&& (zm ||| existing) == goalMask)
                  then some (z :: kept) else none

theorem childrenFast_eq (cs : List Cut) (g : W) (fuel : Nat) (ws : List W) :
    childrenFast cs g fuel ws = children cs g fuel ws := by
  simp only [childrenFast, children, forceNat_eq, forceWord_eq] <;> rfl

def row (cs : List Cut) (g : W) (fuel : Nat) (closed : List W → Bool) (ws : List W) : Bool :=
  !ws.contains g && match fuel with
  | 0 => true
  | k + 1 => (childrenFast cs g k ws).all closed

theorem row_eq (cs : List Cut) (g : W) (fuel : Nat) (closed : List W → Bool) (ws : List W) :
    row cs g fuel closed ws = rowOK cs g fuel closed ws := by
  cases fuel <;> simp [row, rowOK, childrenFast_eq]

end Certificate46868.FastRows


namespace Certificate46868.ConcreteSymmetries

def tableAt (entries : List (Fin 32)) (i : Fin 32) : Fin 32 := entries.getD i.val 0

def fromTables (forward backward : List (Fin 32))
    (left : ∀ i, tableAt backward (tableAt forward i) = i)
    (right : ∀ i, tableAt forward (tableAt backward i) = i) : AssignmentPerm :=
  ⟨tableAt forward, tableAt backward, left, right⟩

end Certificate46868.ConcreteSymmetries


namespace Certificate46868.MaskedPermutations

def permuteMask (lo hi stable : W) (distance : Nat) (w : W) : W :=
  ((lo &&& w) <<< distance) ||| ((hi &&& w) >>> distance) ||| (stable &&& w)

def shiftEnabled (lo : W) (distance : Nat) (i : Fin 32) : Bool :=
  !decide (i.val < distance) && lo.getLsbD (i.val - distance)

def MaskCorrect (u : AssignmentPerm) (lo hi stable : W) (d : Nat) (i : Fin 32) : Prop :=
  let l := shiftEnabled lo d i
  let r := hi.getLsbD (d + i.val)
  let s := stable.getLsbD i.val
  (l = true ∧ r = false ∧ s = false ∧ (u i).val = i.val - d) ∨
  (l = false ∧ r = true ∧ s = false ∧ (u i).val = d + i.val) ∨
  (l = false ∧ r = false ∧ s = true ∧ (u i).val = i.val)

theorem mask_correct (u : AssignmentPerm) (lo hi stable : W) (d : Nat)
    (h : ∀ i, MaskCorrect u lo hi stable d i) (w : W) :
    permuteMask lo hi stable d w = swizzle u w := by
  apply word_ext
  intro i
  rw [swizzle_bit]
  have expand : (permuteMask lo hi stable d w).getLsbD i.val =
      (((shiftEnabled lo d i && w.getLsbD (i.val - d)) ||
        (hi.getLsbD (d + i.val) && w.getLsbD (d + i.val))) ||
        (stable.getLsbD i.val && w.getLsbD i.val)) := by
    simp only [permuteMask, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_and, shiftEnabled, i.isLt, decide_true, Bool.true_and, Bool.and_assoc]
  rw [expand]
  have correct := h i
  unfold MaskCorrect at correct
  rcases correct with ⟨hl,hr,hs,hp⟩ | ⟨hl,hr,hs,hp⟩ | ⟨hl,hr,hs,hp⟩ <;>
    rw [hl, hr, hs, hp] <;>
    simp only [Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or]

structure WordPerm where
  perm : AssignmentPerm
  act : W → W
  correct : ∀ w, act w = swizzle perm w

def masked (u : AssignmentPerm) (lo hi stable : W) (d : Nat)
    (h : ∀ i, MaskCorrect u lo hi stable d i) : WordPerm :=
  ⟨u, permuteMask lo hi stable d, mask_correct u lo hi stable d h⟩

def identity : WordPerm := ⟨Equiv.refl _, id, by
  intro w
  apply word_ext
  intro i
  rw [swizzle_bit]
  rfl⟩

def compose (p q : WordPerm) : WordPerm := ⟨p.perm.trans q.perm, fun w => p.act (q.act w), by
  intro w
  rw [p.correct, q.correct]
  apply word_ext
  intro i
  simp only [swizzle_bit, Equiv.trans_apply]⟩

def lookup (perms : List WordPerm) (inPrevious : List W → Bool) (ws : List W) : Bool :=
  perms.any fun p => FastRows.forceWords (ws.map fun w => p.act w) fun ts => inPrevious (sorted ts)

theorem lookup_eq (perms : List WordPerm) (inPrevious : List W → Bool) (ws : List W) :
    lookup perms inPrevious ws = symLookup (perms.map WordPerm.perm) inPrevious ws := by
  induction perms with
  | nil => rfl
  | cons p ps ih =>
    simp only [lookup, symLookup, List.map_cons, List.any_cons] at ih ⊢
    rw [ih]
    simp only [FastRows.forceWords_eq, p.correct]

end Certificate46868.MaskedPermutations


namespace Certificate46868.MaskedPermutations

def axis12 : WordPerm :=
  masked (ConcreteSymmetries.fromTables [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15, 16, 17, 20, 21, 18, 19, 22, 23, 24, 25, 28, 29, 26, 27, 30, 31] [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15, 16, 17, 20, 21, 18, 19, 22, 23, 24, 25, 28, 29, 26, 27, 30, 31] (by decide +kernel) (by decide +kernel))
    0xc0c0c0c 0x30303030 0xc3c3c3c3 2 (by simp only [MaskCorrect]; decide +kernel)

def axis13 : WordPerm :=
  masked (ConcreteSymmetries.fromTables [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15, 16, 17, 24, 25, 20, 21, 28, 29, 18, 19, 26, 27, 22, 23, 30, 31] [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15, 16, 17, 24, 25, 20, 21, 28, 29, 18, 19, 26, 27, 22, 23, 30, 31] (by decide +kernel) (by decide +kernel))
    0xcc00cc 0x33003300 0xcc33cc33 6 (by simp only [MaskCorrect]; decide +kernel)

def axis14 : WordPerm :=
  masked (ConcreteSymmetries.fromTables [0, 1, 16, 17, 4, 5, 20, 21, 8, 9, 24, 25, 12, 13, 28, 29, 2, 3, 18, 19, 6, 7, 22, 23, 10, 11, 26, 27, 14, 15, 30, 31] [0, 1, 16, 17, 4, 5, 20, 21, 8, 9, 24, 25, 12, 13, 28, 29, 2, 3, 18, 19, 6, 7, 22, 23, 10, 11, 26, 27, 14, 15, 30, 31] (by decide +kernel) (by decide +kernel))
    0xcccc 0x33330000 0xcccc3333 14 (by simp only [MaskCorrect]; decide +kernel)

def axis23 : WordPerm :=
  masked (ConcreteSymmetries.fromTables [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 20, 21, 22, 23, 28, 29, 30, 31] [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 20, 21, 22, 23, 28, 29, 30, 31] (by decide +kernel) (by decide +kernel))
    0xf000f0 0xf000f00 0xf00ff00f 4 (by simp only [MaskCorrect]; decide +kernel)

def axis24 : WordPerm :=
  masked (ConcreteSymmetries.fromTables [0, 1, 2, 3, 16, 17, 18, 19, 8, 9, 10, 11, 24, 25, 26, 27, 4, 5, 6, 7, 20, 21, 22, 23, 12, 13, 14, 15, 28, 29, 30, 31] [0, 1, 2, 3, 16, 17, 18, 19, 8, 9, 10, 11, 24, 25, 26, 27, 4, 5, 6, 7, 20, 21, 22, 23, 12, 13, 14, 15, 28, 29, 30, 31] (by decide +kernel) (by decide +kernel))
    0xf0f0 0xf0f0000 0xf0f00f0f 12 (by simp only [MaskCorrect]; decide +kernel)

def axis34 : WordPerm :=
  masked (ConcreteSymmetries.fromTables [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] (by decide +kernel) (by decide +kernel))
    0xff00 0xff0000 0xff0000ff 8 (by simp only [MaskCorrect]; decide +kernel)

def pin0 : List WordPerm := [identity, axis34, axis23, (compose axis23 axis24), (compose axis24 axis23), axis24, axis12, (compose axis12 axis34), (compose axis12 axis13), (compose (compose axis12 axis13) axis14), (compose (compose axis12 axis14) axis13), (compose axis12 axis14), (compose axis13 axis12), (compose (compose axis13 axis12) axis24), axis13, (compose axis13 axis14), (compose axis13 axis24), (compose (compose axis13 axis24) axis12), (compose (compose axis14 axis12) axis23), (compose axis14 axis12), (compose axis14 axis13), axis14, (compose (compose axis14 axis23) axis12), (compose axis14 axis23)]

theorem pin0Valid : ∀ p ∈ pin0, p.perm lastAssignment = lastAssignment ∧ p.act (358045567 : W) = (358045567 : W) := by
  intro p hp
  simp only [pin0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem pin0PermsSound : ∀ u ∈ pin0.map WordPerm.perm,
    u lastAssignment = lastAssignment ∧ swizzle u (358045567 : W) = (358045567 : W) := by
  intro u hu
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
  obtain ⟨atLast, atGoal⟩ := pin0Valid p hp
  exact ⟨atLast, (p.correct _).symm.trans atGoal⟩

def pin2 : List WordPerm := [identity, axis34, axis23, (compose axis23 axis24), (compose axis24 axis23), axis24]

theorem pin2Valid : ∀ p ∈ pin2, p.perm lastAssignment = lastAssignment ∧ p.act (286594391 : W) = (286594391 : W) := by
  intro p hp
  simp only [pin2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem pin2PermsSound : ∀ u ∈ pin2.map WordPerm.perm,
    u lastAssignment = lastAssignment ∧ swizzle u (286594391 : W) = (286594391 : W) := by
  intro u hu
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
  obtain ⟨atLast, atGoal⟩ := pin2Valid p hp
  exact ⟨atLast, (p.correct _).symm.trans atGoal⟩

end Certificate46868.MaskedPermutations


namespace Certificate46868.IndexedSearch

def shortCover (cs : List Cut) (g : W) (ws : List W) : Bool :=
  cs.all fun c => !cutBit c g || ws.any fun w => cutBit c w

theorem shortCover_of_live (cs : List Cut) (g : W) (ws : List W) (k : Nat)
    (h : live gate g k ws.toFinset) : shortCover cs g ws = true := by
  apply List.all_eq_true.mpr
  intro c _
  cases hc : cutBit c g with
  | false => simp
  | true =>
    obtain ⟨w, hm, hw⟩ := live_separates (fun w => cutBit c w = true) hc (cut_gate c) h
    simp only [Bool.not_true, Bool.false_or]
    exact List.any_eq_true.mpr ⟨w, List.mem_toFinset.mp hm, hw⟩

def shortChildren (cs : List Cut) (g : W) (fuel : Nat) (ws : List W) : List (List W) :=
  (children [] g fuel ws).filter fun child => shortCover cs g child

theorem shortChildren_complete (cs : List Cut) {g : W} {fuel : Nat} {ws : List W}
    (hn : ws.Nodup) (h : live gate g (fuel+1) ws.toFinset) :
    g ∈ ws ∨ ∃ child ∈ shortChildren cs g fuel ws, child.Nodup ∧ live gate g fuel child.toFinset := by
  rcases children_complete [] hn h with here | ⟨child, hm, hnd, hl⟩
  · exact .inl here
  · exact .inr ⟨child, List.mem_filter.mpr ⟨hm, shortCover_of_live cs g child fuel hl⟩, hnd, hl⟩

structure IndexedLayer where
  count : Nat
  key : Nat → Nat
  cuts : Nat → List Cut
  moves : Nat → Nat

def emptyLayer : IndexedLayer := ⟨0, fun _ => 0, fun _ => [], fun _ => 0⟩

def readPacked (blocks : Nat → Nat) (digits index : Nat) : Nat :=
  (blocks (index / 8) / 16 ^ (digits * (index % 8))) % (16 ^ digits)

def readVariable (blocks : Nat → Nat × Nat) (offsetDigits index : Nat) : Nat :=
  let p := blocks (index / 8)
  let localIndex := index % 8
  let offsetAt k := p.1 / 16 ^ (offsetDigits * k) % (16 ^ offsetDigits)
  let start := offsetAt localIndex
  let stop := offsetAt (localIndex + 1)
  p.2 / 16 ^ start % 16 ^ (stop - start)

def unpackKey (dictionary : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | depth+1, code =>
    if code = 0 then 1
    else
      dictionary (code % 4096) + 4294967296 * unpackKey dictionary depth (code / 4096)

def readCuts : List Cut → Nat → List Cut
  | [], _ => []
  | c :: tail, mask =>
    if mask = 0 then []
    else if mask % 2 = 1 then c :: readCuts tail (mask / 2) else readCuts tail (mask / 2)

structure SymAction where
  perm : AssignmentPerm
  run : W → W
  agrees : ∀ w, run w = swizzle perm w

def actions (perms : List AssignmentPerm) : List SymAction :=
  perms.map fun u => ⟨u, swizzle u, fun _ => rfl⟩

theorem actions_sound {perms : List AssignmentPerm} {g : W}
    (h : ∀ u ∈ perms, u lastAssignment = lastAssignment ∧ swizzle u g = g) :
    ∀ u ∈ actions perms, u.perm lastAssignment = lastAssignment ∧ swizzle u.perm g = g := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact h v hv

def stride (perms : List SymAction) : Nat := if perms.length ≤ 8 then 8 else 32

def moveOK
    (perms : List SymAction) (prev : IndexedLayer) (child : List W) (entry : Nat) : Bool :=
  if entry = 0 then false
  else
    let dst := (entry-1) / stride perms
    if dst < prev.count then
      match perms[(entry-1) % stride perms]? with
      | none => false
      | some u => encode (sorted (child.map u.run)) == prev.key dst
    else false

theorem moveOK_spec {perms : List SymAction} {prev : IndexedLayer}
    {child : List W} {entry : Nat} (h : moveOK perms prev child entry = true) :
    ∃ i < prev.count, ∃ u ∈ perms, encode (sorted (child.map (swizzle u.perm))) = prev.key i := by
  unfold moveOK at h
  by_cases he : entry = 0
  · simp [he] at h
  · have h' : (entry-1)/stride perms < prev.count := by
      by_contra hn
      simp [he, hn] at h
    simp only [he, ite_false, h', ite_true] at h
    cases hp : perms[(entry-1) % stride perms]? with
    | none => simp [hp] at h
    | some u =>
      have e : encode (sorted (child.map u.run)) = prev.key ((entry-1)/stride perms) := by
        simpa [hp] using h
      have e' : u.run = swizzle u.perm := funext u.agrees
      exact ⟨_, h', u, List.mem_of_getElem? hp, by simpa only [e'] using e⟩

def movesOK (perms : List SymAction) (prev : IndexedLayer) : List (List W) → Nat → Bool
  | [], _ => true
  | child :: rest, packed =>
    moveOK perms prev child (packed % 65536) && movesOK perms prev rest (packed / 65536)

theorem movesOK_at {perms : List SymAction} {prev : IndexedLayer}
    {children : List (List W)} {packed : Nat} (h : movesOK perms prev children packed = true)
    {child : List W} (hm : child ∈ children) :
    ∃ i < prev.count, ∃ u ∈ perms, encode (sorted (child.map (swizzle u.perm))) = prev.key i := by
  induction children generalizing packed with
  | nil => simp at hm
  | cons c cs ih =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact moveOK_spec hh.1
    · exact ih hh.2 hm

def rowOK (g : W) (perms : List SymAction) (prev : IndexedLayer)
    (fuel : Nat) (cs : List Cut) (words : List W) (packedMoves : Nat) : Bool :=
  !words.contains g && match fuel with
  | 0 => true
  | k+1 => movesOK perms prev (shortChildren cs g k words) packedMoves

def checkRow (g : W) (perms : List SymAction) (prev curr : IndexedLayer)
    (fuel index : Nat) : Bool :=
  rowOK g perms prev fuel (curr.cuts index) (decode (fuel+1) (curr.key index)) (curr.moves index)

theorem indexedLayers_reject (g : W) (perms : List SymAction) (layers : Nat → IndexedLayer)
    (hPerms : ∀ u ∈ perms, u.perm lastAssignment = lastAssignment ∧ swizzle u.perm g = g)
    (fuel : Nat) (hLayer : ∀ k ≤ fuel, ∀ i < (layers k).count,
      checkRow g perms (layers (k-1)) (layers k) k i = true)
    (ws : List W) (hnd : ws.Nodup) (i : Nat) (hi : i < (layers fuel).count)
    (hw : encode ws = (layers fuel).key i) : ¬live gate g fuel ws.toFinset := by
  induction fuel generalizing i ws with
  | zero =>
    intro hl
    have width := live_card hl
    rw [List.toFinset_card_of_nodup hnd] at width
    have step := hLayer 0 (Nat.le_refl 0) i hi
    unfold checkRow at step
    rw [← hw, decode_encode ws 1 width] at step
    have hg := (Bool.and_eq_true_iff.mp step).1
    have hmem : g ∈ ws := List.mem_toFinset.mp (hl.symm ▸ Finset.mem_singleton_self g)
    simp [hmem] at hg
  | succ k ih =>
    intro hl
    have width := live_card hl
    rw [List.toFinset_card_of_nodup hnd] at width
    have step := hLayer (k+1) (Nat.le_refl _) i hi
    unfold checkRow at step
    rw [← hw, decode_encode ws (k+2) width] at step
    have hrow := Bool.and_eq_true_iff.mp step
    rcases shortChildren_complete ((layers (k+1)).cuts i) hnd hl with here | ⟨c, hmem, hcnd, hcl⟩
    · simpa [here] using hrow.1
    · obtain ⟨j, hj, u, hu, he⟩ := movesOK_at hrow.2 hmem
      obtain ⟨hfix, hgoal⟩ := hPerms u hu
      exact ih (fun j hj => hLayer j (Nat.le_succ_of_le hj)) _
        (swizzle_sorted_nodup u.perm hcnd) _ hj he (swizzle_list u.perm hfix hgoal hcl)

theorem indexedLayers_refute_build (g : W) (perms : List SymAction) (layers : Nat → IndexedLayer)
    (hPerms : ∀ u ∈ perms, u.perm lastAssignment = lastAssignment ∧ swizzle u.perm g = g)
    (fuel : Nat) (hLayer : ∀ k ≤ fuel, ∀ i < (layers k).count,
      checkRow g perms (layers (k-1)) (layers k) k i = true)
    (ws : List W) (hnd : ws.Nodup) (i : Nat) (hi : i < (layers fuel).count)
    (hw : encode ws = (layers fuel).key i)
    (essential : ∀ x ∈ ws, ∃ c : Cut, cutBit c g = true ∧
      ∀ y ∈ ws, cutBit c y = true → y = x) : ¬build gate g fuel ws.toFinset := by
  intro h
  obtain ⟨s, hs, hl⟩ := compress h
  have eq : s = ws.toFinset := by
    apply Finset.Subset.antisymm hs
    intro x hx
    obtain ⟨c, hg, he⟩ := essential x (List.mem_toFinset.mp hx)
    obtain ⟨y, hy, hd⟩ := live_separates (fun w => cutBit c w = true) hg (cut_gate c) hl
    exact he y (List.mem_toFinset.mp (hs hy)) hd ▸ hy
  exact indexedLayers_reject g perms layers hPerms fuel hLayer ws hnd i hi hw (eq ▸ hl)

def checkBlock (check : Nat → Bool) (start count : Nat) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem checkBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : checkBlock check start count = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && checkBlock check (start+1) count) = true at h
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases i = start
    · simpa [*] using here
    · exact ih rest (by omega) (by omega)

theorem checkBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : checkBlock check start left = true)
    (b : checkBlock check (start + left) right = true) :
    checkBlock check start (left + right) = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && checkBlock check (start+1) (left+right)) = true
    change (check start && checkBlock check (start+1) left) = true at a
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp a
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

end Certificate46868.IndexedSearch


namespace Certificate46868.IndexedSearch

def RowsChecked (check : Nat → Bool) (start count : Nat) : Prop :=
  ∀ i, start ≤ i → i < start + count → check i = true

theorem rowsChecked_of_block {check : Nat → Bool} {start count : Nat}
    (h : checkBlock check start count = true) : RowsChecked check start count :=
  fun _ lo hi => checkBlock_at h lo hi

theorem rowsChecked_merge {check : Nat → Bool} {start left right : Nat}
    (leftProof : RowsChecked check start left)
    (rightProof : RowsChecked check (start + left) right) :
    RowsChecked check start (left + right) := by
  intro i lo hi
  by_cases middle : i < start + left
  · exact leftProof i lo middle
  · exact rightProof i (by omega) (by omega)

theorem rowsChecked_split {check : Nat → Bool} {start count : Nat} (limit : Nat)
    (_large : limit < count) (a : RowsChecked check start (count / 2))
    (b : RowsChecked check (start + count / 2) (count - count / 2)) :
    RowsChecked check start count := by
  have whole : count / 2 + (count - count / 2) = count := by omega
  exact whole ▸ rowsChecked_merge a b

def maskedActions (ps : List MaskedPermutations.WordPerm) (order : List Nat) : List SymAction :=
  order.map fun n =>
    let p := ps[n]?.getD MaskedPermutations.identity
    ⟨p.perm, p.act, p.correct⟩

theorem maskedActions_sound (ps : List MaskedPermutations.WordPerm) (order : List Nat) (g : W)
    (h : ∀ p ∈ ps, p.perm lastAssignment = lastAssignment ∧ p.act g = g) :
    ∀ u ∈ maskedActions ps order, u.perm lastAssignment = lastAssignment ∧ swizzle u.perm g = g := by
  intro u hu
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hu
  change
    (ps[n]?.getD MaskedPermutations.identity).perm lastAssignment = lastAssignment ∧
      swizzle (ps[n]?.getD MaskedPermutations.identity).perm g = g
  cases hp : ps[n]? with
  | none =>
    simp only [Option.getD_none]
    exact ⟨rfl, (MaskedPermutations.identity.correct g).symm⟩
  | some p =>
    simp only [Option.getD_some]
    obtain ⟨last, goal⟩ := h p (List.mem_of_getElem? hp)
    exact ⟨last, (p.correct g).symm.trans goal⟩

end Certificate46868.IndexedSearch


namespace Certificate46868.IndexedSearch

def readDeltaKey (blocks : Nat → Nat × Nat × Nat) (rowsPerBlock index : Nat) : Nat :=
  let (base, bits, data) := blocks (index / rowsPerBlock)
  base + data / 2 ^ (bits * (index % rowsPerBlock)) % 2 ^ bits

def unpackKeyBits (dictionary : Nat → Nat) (bits : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | depth+1, code =>
    if code = 0 then 1
    else
      let radix := 2 ^ bits
      dictionary (code % radix) + 4294967296 * unpackKeyBits dictionary bits depth (code / radix)

end Certificate46868.IndexedSearch


namespace Certificate46868.IndexedSearch.Pin0

def goal : W := 358045567

private def wordDictionaryBlocks (block : Nat) : Nat :=
  (if block < 28 then (if block < 14 then (if block < 7 then (if block < 3 then (if block < 1 then 0x440000003f0000000f0000000c0000000a000000050000000300000000 else (if block < 2 then 0xcf000000cc000000c0000000af000000aa000000880000005f00000055 else 0xaaa000005ff00000555000003ff000000ff000000fc000000ee000000dd)) else (if block < 5 then (if block < 4 then 0x44440000404000003fff00000fff00000f0f00000cff00000ccc00000aff else 0x55dd0000555f000055550000545400004fff000044ff000044cc00004455) else (if block < 6 then 0x88aa000088880000808000007fff00005fff00005f5f000057ff000055ff else 0xaaff0000aaee0000aaaf0000aaaa0000aa000000a8a8000088ff000088cc))) else (if block < 10 then (if block < 8 then 0xc8c80000c4c40000c0ff0000c0cc0000c0c00000c0000000bbbb0000afff else (if block < 9 then 0xceee0000ccff0000ccfc0000ccee0000ccdd0000cccf0000cccc0000ccc0 else 0xdfff0000ddff0000dddd0000dcdc0000d5d50000cfff0000cfcf0000ceff)) else (if block < 12 then (if block < 11 then 0xeeee0000eeec0000eeea0000ecec0000eaff0000eaee0000eaea0000eaaa else 0xfafa0000f3f30000f0f00000f0000000efff0000eeff0000eefe0000eeef) else (if block < 13 then 0xfeff0000fefe0000fefc0000feee0000fdfd0000fcff0000fcfc0000fccc else 0xfffc0000fff00000ffcc0000ffaa0000ff550000ff330000ff0f0000ff00)))) else (if block < 21 then (if block < 17 then (if block < 15 then 0xaffff000aaaaa0005ffff000555550003ffff0000ffff0000fffe0000fffd else (if block < 16 then 0xff00f000fcccf000faaaf000f555f000f333f000f0f0f000cffff000ccccc else 0x44ffff0044cccc0044555500444444003fffff003f3f3f000fffff000ff0ff)) else (if block < 19 then (if block < 18 then 0x5fffff005f5f5f0055ffff0055ff550055ccdd0055aaff0055555500550055 else 0xaaffaa00aaccee00aaaaaa00aa00aa0088ffff0088cccc0088aaaa00888888) else (if block < 20 then 0xcc44cc00cc00cc00c0ffff00c0cccc00c0c0c000afffff00afafaf00aaffff else 0xddffff00dddddd00cfffff00cfcfcf00ccffff00ccffcc00ccf0fc00cccccc))) else (if block < 24 then (if block < 22 then 0xeeffff00eeeeee00ee55ff00ee44ee00ee11ff00ee00ff00ee00ee00ea00ea else (if block < 23 then 0xff003300ff000000fe00fe00fcffff00fcfcfc00fa00fa00f000f000ef00ef else 0xff03ff00ff00ff00ff00ee00ff00bb00ff00af00ff00aa00ff005500ff003f)) else (if block < 26 then (if block < 25 then 0xffccff00ffc0ff00ffaaff00ffaa0000ff55ff00ff555500ff33ff00ff0fff else 0x1ff01ff00ffffff00ffffcc00ffffaa00ffff5500ffff0f00ffff0000ffeeff) else (if block < 27 then 0x5f5f5f50555ffff05555555050f0f0f0505050503ffffff03ff03ff03030303 else 0xc0f0f0f0c0c0c0c0affffff0aaaffff0aaaaaaa0a0a0a0a05ffffff05ff05ff))))) else (if block < 42 then (if block < 35 then (if block < 31 then (if block < 29 then 0xf000f000f0000000e0f0e0f0e0e0e0e0cffffff0cff0cff0cccffff0ccccccc else (if block < 30 then 0xf0f0f0c0f0f0f0a0f0f0f000f0f0a0a0f0f03030f0f00000f0a0f0a0f0a0a0a else 0xf0f5f5f0f0f5f0f0f0f4f4f0f0f1f1f0f0f0fff0f0f0f5f0f0f0f3f0f0f0f0f)) else (if block < 33 then (if block < 32 then 0xfff0fff0fff00000f5f5f5f0f5f0f5f0f1f0f1f0f0fffff0f0fff0f0f0fcf0f else 0x15ff15ff1555555515153f3f151515151333133311ff11ff1111ffff0fffffff) else (if block < 34 then 0x2aaaaaaa2a2a2a2a282828281f1f5f5f1f1f1f1f1f1f0f0f1f0f1f0f17171717 else 0x333322223333111133330033333300003322332232323232303330332c2c2c2c))) else (if block < 38 then (if block < 36 then 0x333333733333333f3333333b3333333733333333333333303333330033333030 else (if block < 37 then 0x33337333333372723333666633333777333333ff333333cc3333337f33333377 else 0x33339999333388883333777f3333777733337773333377333333737733337373)) else (if block < 40 then (if block < 39 then 0x3333f3f33333f3733333f3333333dddd3333cccc3333c3c33333bbbb3333b333 else 0x33cccccc33777777337733773373777733737373333777773333ffff3333f777) else (if block < 41 then 0x37773777373777773737373733ffffff33ff77ff33ff33ff33ff000033f333f3 else 0x3f3f00003f3333333f0f3f0f3f0f0f0f3d3d3d3d3c3cfcfc3c3c3c3c37777777)))) else (if block < 49 then (if block < 45 then (if block < 43 then 0x4040cccc4040c0c0404055554040444440404040400040003fffffff3f3f3f3f else (if block < 44 then 0x444444cc444444554444444444440000444044404343434340cccccc4040ffff else 0x4444f4f44444eeee4444cccc4444c4c4444477774444555544445454444444ff)) else (if block < 47 then (if block < 46 then 0x44cccccc44cc44cc447777774455ffff4455ccff44555555444ccccc4444ffff else 0x5050ffff505050504ccccccc4ccc4ccc4c4c4c4c4747474744ffffff44ccffff) else (if block < 48 then 0x5454ffff5454fcfc5454555554545454544454445151515150f0f0f050f050f0 else 0x5555005555550000555455555554555455545454555055505500550055000000))) else (if block < 53 then (if block < 51 then (if block < 50 then 0x5555555455555550555555445555550055555050555544445555333355551111 else 0x555555dd555555aa5555557f555555775555555f5555555d5555555755555555) else (if block < 52 then 0x5555d5d55555cccc5555aaaa555599995555777755555fff55555757555555ff else 0x555fffff555f555f55575757555755575555ffff5555fdfd5555ddff5555dddd)) else (if block < 55 then (if block < 54 then 0x5703570355ffffff55ff55ff55ff00ff55ff000055ddffff55dddddd55aaaaaa else 0x63636363626262625fffffff5fff5fff5f5f5f5f5f005f005f00000057575757) else (if block < 56 then 0x77775555777733337777000077337733737373736666cccc6666777766666666 else 0x7d7d7d7d7c7c7c7c7777ffff77777777))))))
private def wordDictionary (i : Nat) : Nat := readPacked wordDictionaryBlocks 8 i
private def cutDictionary : List Cut := [⟨28, 29⟩, ⟨18, 19⟩, ⟨17, 21⟩, ⟨28, 30⟩, ⟨3, 11⟩, ⟨6, 7⟩, ⟨22, 30⟩, ⟨3, 7⟩, ⟨5, 7⟩, ⟨9, 25⟩, ⟨26, 30⟩, ⟨14, 30⟩, ⟨17, 25⟩, ⟨12, 13⟩, ⟨17, 19⟩, ⟨25, 26⟩, ⟨3, 19⟩, ⟨11, 26⟩, ⟨4, 21⟩, ⟨5, 29⟩, ⟨9, 13⟩, ⟨10, 11⟩, ⟨5, 23⟩, ⟨20, 23⟩, ⟨10, 27⟩, ⟨21, 28⟩, ⟨9, 11⟩, ⟨1, 7⟩, ⟨1, 21⟩, ⟨24, 29⟩, ⟨7, 22⟩, ⟨25, 28⟩, ⟨3, 27⟩, ⟨9, 27⟩, ⟨13, 14⟩, ⟨10, 30⟩, ⟨20, 30⟩, ⟨24, 30⟩, ⟨1, 13⟩, ⟨2, 11⟩, ⟨5, 13⟩, ⟨8, 11⟩, ⟨20, 21⟩, ⟨24, 25⟩, ⟨1, 11⟩, ⟨2, 7⟩, ⟨3, 23⟩, ⟨5, 21⟩, ⟨6, 23⟩, ⟨6, 30⟩, ⟨7, 14⟩, ⟨11, 14⟩, ⟨12, 30⟩, ⟨13, 28⟩, ⟨14, 15⟩, ⟨16, 25⟩, ⟨17, 29⟩, ⟨21, 22⟩, ⟨24, 27⟩, ⟨26, 27⟩]

private def f3KeyBlocks (_block : Nat) : Nat :=
  0xe06ce0e72d852d7c72d84157c72d351dfe72d2d417c72d2541a272c8541a273c84e5fe7b
private def f3Key (i : Nat) : Nat := readPacked f3KeyBlocks 9 i
private def f3CutsBlocks (_block : Nat) : Nat :=
  0x40000116958
private def f3Cuts (i : Nat) : Nat := readPacked f3CutsBlocks 15 (i / 16)
private def f3MovesBlocks (_block : Nat) : Nat × Nat :=
  (0x0, 0x0)
private def f3Moves (i : Nat) : Nat := readVariable f3MovesBlocks 2 i
def level3 : IndexedLayer := ⟨8, fun i => unpackKeyBits wordDictionary 9 8 (f3Key i), fun i => readCuts cutDictionary (f3Cuts i), f3Moves⟩

private def f4KeyBlocks (block : Nat) : Nat × Nat × Nat :=
  (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then (0x11b833c17c72, 43, 0xea14f1fff6dd409cdf1003a7f3ffffdcf4fdfffc400e8150000001cc3000000039054000fd0f10d0000000e0260000001ac4c07000035054000000690a8000000d214ffffffba02a0000000002400000000000000000) else (0x1908db519c13, 23, 0xdf687dbeb8037d6006f8200df0001b0000340000540000a000010f811e000003fb644580000af80cc5f02f800000)) else (if block < 3 then (0x1908dbc15257, 14, 0xa7328009802200603d8004800e002ef0bba26f081b186c41b0800000) else (0x1908dbc17c29, 6, 0xc2fbadb2aa689e685f783080))) else (if block < 6 then (if block < 5 then (0x1908dbc17c5a, 12, 0xdcebce9dd5ec3ce20701801701601500d00c00b00a001000) else (0x1908dbc19213, 12, 0xa15a0fa03a01a009ff9fe9f99f89f38006004003f8200000)) else (if block < 7 then (0x1908dbc19c3d, 22, 0xed70d7b5a35bf806abe01a8f7f7dbe01a6f7fb9bdfdf4f8068fe01a00a758015d9005758014290008a400000) else (0x1908dbfcfe72, 29, 0xbe24ed0df11f801f88fc007c47e0001882f280c1f7a0060fbca03053e50163ef280a1f7a0050fbca020e1df00670f4000fd68400007260000000)))) else (if block < 12 then (if block < 10 then (if block < 9 then (0x1908fbc17c72, 31, 0xb03000015fffff168000000480000008fffff8500000001c000000300000005000000080100000c000000100000001010000020007e84400000000000000) else (0x19095bc17c72, 29, 0x800000020702801038000081bffc240c000020500001020000080800004000fd0a0000000fffffca7ffffc53ffffe11ffffea8fffef840000000)) else (if block < 11 then (0x190973c17c72, 31, 0xefffffcbc0000003400000060000000a000000100000001c00000037ffffc26fffff54c00000017ffffe1280000004000000040000000400000000000000) else (0x1909ebdd7c72, 32, 0x87e41fa1808fffd8771bc40057e400004800000040500000400000003fe41fa13fe3fff43fe3ffdf0fe400000818000007e41fa107e4000007e3ffc200000000))) else (if block < 14 then (if block < 13 then (0x190a82f96672, 33, 0x90640adcc49205801f1906b42f8c8160074640b00323205800a4902c0048c81600011a0b00008c0580004582c0001481600009e0b00004a0580000906b4200000000) else (0x190babc17c72, 40, 0xad2fffffe58d2fffffef7db80000007d580000007d30001f995d300000004d300000003d700000002d480000002d30001fa12d300000001d300000000d300000000021fc00000018abffb90000000000)) else (if block < 15 then (0x19b9cbc17c34, 41, 0xa9a8c0001f54ae60000faa48300007d50b878003ea85c28001f50ae60000f99e2000007c8f1000003b3fcc0e001f1fe60000000a0000000004f9800003e0fcc00001f07c400000f81e2000007c0000000000) else (if block < 16 then (0x1b1c846de013, 40, 0xefffbf9c5fefffbf9c44efffb79c5fafffbf9c5fafffb79c5f9fffbf9c5f8fff539c5f7fff539c5f6fffbf9c5f6fff539c5f6fff539c446c57539c445fff539c5f4fff539c5f2000a7d05f0000000000) else (0x1c0c84317c72, 38, 0x30011000008004400000117e000000004000000000000000))))))
private def f4Key (i : Nat) : Nat := readDeltaKey f4KeyBlocks 16 i
private def f4CutsBlocks (block : Nat) : Nat :=
  (if block < 1 then 0x40014c10094b6f10080004019484f0020100003845b90000400000119fe0000800000546a8000000000091dad000080084290fb80209f3154373ffa else (if block < 2 then 0x400890500110df8800050000139f7c000050040297bcc0000920040918fd020880202181dfd0000600046127d800088014000071e000090140501fca else 0x40c20d2dd))
private def f4Cuts (i : Nat) : Nat := readPacked f4CutsBlocks 15 (i / 16)
private def f4MovesBlocks (block : Nat) : Nat × Nat :=
  (if block < 16 then (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 3 then (0x0, 0x0) else (0x20202020200000000, 0xb1))) else (if block < 6 then (if block < 5 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 7 then (0x0, 0x0) else (0x0, 0x0)))) else (if block < 12 then (if block < 10 then (if block < 9 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 11 then (0x60604040402000000, 0x71d1d1) else (0x0, 0x0))) else (if block < 14 then (if block < 13 then (0x0, 0x0) else (0x10100000000000000, 0x1)) else (if block < 15 then (0x60606060606060000, 0x530033) else (0x20000000000000000, 0x37))))) else (if block < 24 then (if block < 20 then (if block < 18 then (if block < 17 then (0x20200000000000000, 0x31) else (0x0, 0x0)) else (if block < 19 then (0x0, 0x0) else (0x0, 0x0))) else (if block < 22 then (if block < 21 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 23 then (0x20202020200000000, 0x85) else (0x0, 0x0)))) else (if block < 28 then (if block < 26 then (if block < 25 then (0x10101010101010000, 0x5) else (0x0, 0x0)) else (if block < 27 then (0x20200000000000000, 0x57) else (0x60606060604040200, 0xd17151))) else (if block < 30 then (if block < 29 then (0x0, 0x0) else (0x80606060600000000, 0xa189008a)) else (if block < 31 then (0x0, 0x0) else (if block < 32 then (0x0, 0x0) else (0x80808020200, 0xe100e2e4)))))))
private def f4Moves (i : Nat) : Nat := readVariable f4MovesBlocks 2 i
def level4 : IndexedLayer := ⟨261, fun i => unpackKeyBits wordDictionary 9 8 (f4Key i), fun i => readCuts cutDictionary (f4Cuts i), f4Moves⟩

def checkActions : List SymAction := maskedActions MaskedPermutations.pin0 [0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

def checkThisRow : Nat → Bool := checkRow goal checkActions level3 level4 4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem checkThisRowAt64 : RowsChecked checkThisRow 64 24 := by
  repeat' first
  | apply rowsChecked_split 6
    · decide
  | exact rowsChecked_of_block (by decide +kernel)

theorem checkThisRowDone : RowsChecked checkThisRow 64 24 :=
  checkThisRowAt64

end Certificate46868.IndexedSearch.Pin0

namespace PEqualNP.Outside.FirstPair46868

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 6 → Bool
abbrev F := X → Bool

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 6) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 6) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 6) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

def LI (i : Fin 6) (f : F) : Prop := Ind i f ∨ ∃ e, f = fun x => xor (x i) e

def Prog : Set F → F → ℕ → Prop
  | s, f, 0 => Av s f
  | s, f, k + 1 => ∃ (t : Bool) (a b : F), Av s a ∧ Av s b ∧ Prog (insert (comb t a b) s) f k

theorem av_mem {s : Set F} {f} (h : f ∈ s) : Av s f := Or.inr ⟨f, h, Or.inl rfl⟩

theorem av_ins {s : Set F} {f} (g) (h : Av s f) : Av (insert g s) f := by
  rcases h with h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, Set.mem_insert_of_mem _ hu, h⟩

theorem av_not {s : Set F} {f} (h : Av s f) : Av s (fun x => !f x) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨_, hu, Or.inr rfl⟩
  · exact Or.inr ⟨u, hu, Or.inl (by funext x; simp)⟩

theorem av_rs {s t : Set F} {i c} (hs : ∀ u ∈ s, Av t (rs i c u)) {f} (h : Av s f) :
    Av t (rs i c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact hs _ hu
  · exact av_not (hs _ hu)

theorem av_cheap {s : Set F} (t) {a b : F} (ha : Av s a) (hb : Av s b) (h : Cst a ∨ Cst b) :
    Av s (comb t a b) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e (fun _ => e) b = b by funext x; cases e <;> simp [comb]]
      exact hb
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e a (fun _ => e) = a by funext x; cases e <;> simp [comb]]
      exact ha
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩

theorem smp_av {s : Set F} {i c} (hs : ∀ u ∈ s, Smp i c u) {f} (h : Av s f) : Smp i c f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨b, h⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!b, by funext x; exact congrArg not (congrFun h x)⟩

theorem li_av {s : Set F} {i} (hs : ∀ u ∈ s, LI i u) {f} (h : Av s f) : LI i f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨e, rfl⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!e, by funext x; cases e <;> simp⟩

theorem restrict {i : Fin 6} {c : Bool} {s : Set F} {f k} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
    ∃ j ≤ k, Prog t (rs i c f) j ∧ (j = k → (∀ u ∈ s, Smp i c u) → Smp i c f) := by
  induction k generalizing s f with
  | zero => exact fun t hs => ⟨0, le_rfl, av_rs hs p, fun _ h' => smp_av h' p⟩
  | succ k ih =>
    rcases p with ⟨tag, a, b, ha, hb, tail⟩
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := ih tail t (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs _ hu)
      exact ⟨j, by omega, q, fun he => by omega⟩
    · obtain ⟨j, hj, q, act⟩ := ih tail (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (hs _ hu))
      refine ⟨j + 1, by omega, ⟨tag, rs i c a, rs i c b, pa, pb, q⟩, fun he ss => act (by omega) ?_⟩
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have sa := (smp_av ss ha).resolve_right (fun h => hc (.inl h))
        have sb := (smp_av ss hb).resolve_right (fun h => hc (.inr h))
        exact Or.inl fun x e => by simp only [comb, sa x e, sb x e]
      · exact ss _ hu

theorem strict {i : Fin 6} {c : Bool} {s : Set F} {f k} (p : Prog s f k) (t : Set F)
    (hs : ∀ u ∈ s, Av t (rs i c u)) (hi : ∀ u ∈ s, Smp i c u) (hf : ¬ Smp i c f) :
    ∃ j, j + 1 ≤ k ∧ Prog t (rs i c f) j := by
  obtain ⟨j, hj, q, h⟩ := restrict p t hs
  exact ⟨j, lt_of_le_of_ne hj (fun he => hf (h he hi)), q⟩

theorem li_smp {i c f} (h : LI i f) : Smp i c f := by
  rcases h with h | ⟨e, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨xor c e, by funext x; simp [rs]⟩

theorem kill {i : Fin 6} {t : Bool} {a b : F} (h : (∃ e, a = fun x => xor (x i) e) ∨
    ∃ e, b = fun x => xor (x i) e) : ∃ c, Cst (rs i c (comb t a b)) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]

theorem double {i : Fin 6} {s : Set F} {f k} (p : Prog s f k) (hs : ∀ u ∈ s, LI i u)
    (hf : ∀ c, ¬ Smp i c f) :
    ∃ c, ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) → ∃ j, j + 2 ≤ k ∧ Prog t (rs i c f) j := by
  induction k generalizing s f with
  | zero => exact absurd (li_smp (li_av hs p)) (hf true)
  | succ k ih =>
    rcases p with ⟨tag, a, b, ha, hb, tail⟩
    by_cases hl : (∃ e, a = fun x => xor (x i) e) ∨ ∃ e, b = fun x => xor (x i) e
    · obtain ⟨c, hc⟩ := kill (t := tag) hl
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := strict tail t (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl hc
        · exact ht _ hu) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inr hc
        · exact li_smp (hs _ hu)) (hf c)
      exact ⟨j, by omega, q⟩
    · have ia := (li_av hs ha).resolve_right (fun h => hl (.inl h))
      have ib := (li_av hs hb).resolve_right (fun h => hl (.inr h))
      obtain ⟨c, hc⟩ := ih tail (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl fun x e => by simp only [comb, ia x e, ib x e]
        · exact hs _ hu) hf
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := hc (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (ht _ hu))
      exact ⟨j + 1, by omega, ⟨tag, rs i c a, rs i c b, av_rs ht ha, av_rs ht hb, q⟩⟩

def stock : Set F := Set.range fun (i : Fin 6) (x : X) => x i

theorem stock_li (i) : ∀ u ∈ stock, LI i u := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inr ⟨false, by simp⟩
  · exact Or.inl fun x b => by simp [Function.update_of_ne h]

theorem stock_rs (i c) : ∀ u ∈ stock, Av stock (rs i c u) := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inl ⟨c, by funext x; simp [rs]⟩
  · exact Or.inr ⟨_, ⟨j, rfl⟩, Or.inl (by funext x; simp [rs, Function.update_of_ne h])⟩

def pt (n : ℕ) : X := fun i => n.testBit i

theorem good_at {i c f} (a b d : ℕ)
    (h : (f (Function.update (pt a) i true) != f (pt a)) &&
        (rs i c f (pt b) != rs i c f (pt d)) = true) : ¬ Smp i c f := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨ha, hb⟩ := h
  rintro (hi | ⟨v, e⟩)
  · exact ha (hi _ _)
  · rw [e] at hb
    simp at hb

def Low (n : ℕ) (f : F) : Prop := ∀ k, Prog stock f k → n ≤ k

theorem zero (f : F) : Low 0 f := fun _ _ => Nat.zero_le _

theorem one {n f} (i c) (h : ¬ Smp i c f) (t : Low n (rs i c f)) : Low (n + 1) f := by
  intro k p
  obtain ⟨j, hj, q⟩ := strict p stock (stock_rs i c) (fun u hu => li_smp (stock_li i u hu))
    h
  have := t j q
  omega

theorem two {n f} (i) (h0 : ¬ Smp i false f) (h1 : ¬ Smp i true f)
    (t0 : Low n (rs i false f)) (t1 : Low n (rs i true f)) : Low (n + 2) f := by
  intro k p
  obtain ⟨c, hc⟩ := double p (stock_li i) (by
    intro c
    cases c
    · exact h0
    · exact h1)
  obtain ⟨j, hj, q⟩ := hc stock (stock_rs i c)
  cases c
  · have := t0 j q
    omega
  · have := t1 j q
    omega

-- If no step can be saved by pinning an input, agreement of the initial
-- wires, apart from wires made constant by that pin, propagates to the output.
theorem av_agrees_or_pinned {s : Set F} {i : Fin 6} {c : Bool} {x y : X} {f : F}
    (hs : ∀ u ∈ s, u x = u y ∨ Cst (rs i c u)) (hf : Av s f) :
    f x = f y ∨ Cst (rs i c f) := by
  rcases hf with ⟨b, rfl⟩ | ⟨u, hu, h | h⟩
  · exact Or.inl rfl
  · rw [h]
    exact hs u hu
  · rw [h]
    rcases hs u hu with h' | ⟨b, h'⟩
    · exact Or.inl (congrArg not h')
    · exact Or.inr ⟨!b, by funext v; exact congrArg not (congrFun h' v)⟩

theorem restrict_agreement {i : Fin 6} {c : Bool} {s : Set F} {f : F} {k : Nat}
    (p : Prog s f k) (x y : X) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
      ∃ j ≤ k, Prog t (rs i c f) j ∧
        (j = k → (∀ u ∈ s, u x = u y ∨ Cst (rs i c u)) → f x = f y ∨ Cst (rs i c f)) := by
  induction k generalizing s f with
  | zero =>
    intro t hs
    exact ⟨0, le_rfl, av_rs hs p, fun _ hag => av_agrees_or_pinned hag p⟩
  | succ k ih =>
    rcases p with ⟨tag, a, b, ha, hb, tail⟩
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := restrict tail t (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs u hu)
      exact ⟨j, by omega, q, fun h => by omega⟩
    · obtain ⟨j, hj, q, Hag⟩ := ih tail
        (insert (comb tag (rs i c a) (rs i c b)) t) (by
          intro u hu
          rcases Set.mem_insert_iff.mp hu with rfl | hu
          · exact av_mem (Set.mem_insert _ _)
          · exact av_ins _ (hs u hu))
      refine ⟨j + 1, by omega, ⟨tag, rs i c a, rs i c b, pa, pb, q⟩, ?_⟩
      intro hjk h
      apply Hag (by omega)
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have ea := (av_agrees_or_pinned h ha).resolve_right (fun h' => hc (.inl h'))
        have eb := (av_agrees_or_pinned h hb).resolve_right (fun h' => hc (.inr h'))
        exact Or.inl (by simp only [comb, ea, eb])
      · exact h _ hu

theorem rest_agrees {n k : Nat} {f g : F} {i : Fin 6} {c : Bool} {x y : X}
    (tail : Prog (insert g stock) f k) (bound : Low n (rs i c f)) (hk : k ≤ n)
    (hpin : Av stock (rs i c g)) (hnonc : ¬ Cst (rs i c f))
    (hxy : ∀ r, r ≠ i → x r = y r) (hg : g x = g y) : f x = f y := by
  obtain ⟨j, hj, p, ag⟩ := restrict_agreement tail x y stock (by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact hpin
    · exact stock_rs i c u hu)
  have hl := bound j p
  refine (ag (by omega) ?_).resolve_right hnonc
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | hu
  · exact Or.inl hg
  · obtain ⟨r, rfl⟩ := hu
    by_cases hr : r = i
    · subst r
      exact Or.inr ⟨c, by funext v; simp [rs]⟩
    · exact Or.inl (hxy r hr)

def EssentialAfter (f : F) (i j : Fin 6) : Prop :=
  ∀ d : Bool, ∃ x y : X, x j = d ∧ y j = d ∧
    (∀ r, r ≠ i → x r = y r) ∧ f x ≠ f y

def Literal (i : Fin 6) (phase : Bool) : F := fun x => xor (x i) phase

theorem literal_av (i : Fin 6) (phase : Bool) : Av stock (Literal i phase) := by
  cases phase
  · exact Or.inr ⟨fun x => x i, ⟨i, rfl⟩, Or.inl (by funext x; simp [Literal])⟩
  · exact Or.inr ⟨fun x => x i, ⟨i, rfl⟩, Or.inr (by funext x; simp [Literal])⟩

theorem av_stock_shape {f : F} (h : Av stock f) : Cst f ∨ ∃ i e, f = Literal i e := by
  rcases h with hc | ⟨u, ⟨i, rfl⟩, rfl | rfl⟩
  · exact Or.inl hc
  · exact Or.inr ⟨i, false, by funext x; simp [Literal]⟩
  · exact Or.inr ⟨i, true, by funext x; simp [Literal]⟩

theorem unary_av (i : Fin 6) (g : Bool → Bool) : Av stock (fun x => g (x i)) := by
  cases hf : g false <;> cases ht : g true
  · exact Or.inl ⟨false, by funext x; cases h : x i <;> simp [hf, ht]⟩
  · have h : (fun x : X => g (x i)) = Literal i false := by
      funext x
      cases hx : x i <;> simp [Literal, hx, hf, ht]
    rw [h]
    exact literal_av i false
  · have h : (fun x : X => g (x i)) = Literal i true := by
      funext x
      cases hx : x i <;> simp [Literal, hx, hf, ht]
    rw [h]
    exact literal_av i true
  · exact Or.inl ⟨true, by funext x; cases h : x i <;> simp [hf, ht]⟩

theorem comb_swap (tag : Bool) (a b : F) : comb tag a b = comb tag b a := by
  funext x
  cases tag <;> simp [comb, Bool.and_comm, Bool.or_comm]

theorem prog_covered {s : Set F} {k : Nat} {f : F} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t u) → Prog t f k := by
  have forward {r t : Set F} (h : ∀ u ∈ r, Av t u) {v} (hv : Av r v) : Av t v := by
    rcases hv with hc | ⟨u, hu, rfl | rfl⟩
    · exact Or.inl hc
    · exact h _ hu
    · exact av_not (h _ hu)
  induction k generalizing s f with
  | zero => exact fun t h => forward h p
  | succ k ih =>
    intro t h
    rcases p with ⟨tag, a, b, ha, hb, tail⟩
    refine ⟨tag, a, b, forward h ha, forward h hb, ih tail _ ?_⟩
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact av_mem (Set.mem_insert _ _)
    · exact av_ins _ (h _ hu)

theorem first_literal_excluded {f : F} {n k : Nat} {i j : Fin 6} {tag ai aj : Bool}
    (hf : EssentialAfter f i j) (high : ∃ c, Low n (rs i c f) ∧ ¬ Cst (rs i c f))
    (hk : k ≤ n) :
    ¬ Prog (insert (comb tag (Literal i ai) (Literal j aj)) stock) f k := by
  intro tail
  obtain ⟨c, hbound, hnc⟩ := high
  obtain ⟨x, y, hx, hy, hxy, hne⟩ := hf (xor (!tag) aj)
  have hpin : Av stock (rs i c (comb tag (Literal i ai) (Literal j aj))) := by
    have hl : Cst (rs i c (Literal i ai)) := ⟨xor c ai, by funext v; simp [Literal, rs]⟩
    exact av_cheap tag (av_rs (stock_rs i c) (literal_av i ai))
      (av_rs (stock_rs i c) (literal_av j aj)) (Or.inl hl)
  have hg : comb tag (Literal i ai) (Literal j aj) x =
      comb tag (Literal i ai) (Literal j aj) y := by
    cases tag <;> cases aj <;> simp [comb, Literal, hx, hy]
  exact hne (rest_agrees tail hbound hk hpin hnc hxy hg)

theorem lower_first_pair {f : F} {n : Nat} (hbase : Low (n + 1) f)
    (hcover : ∀ i j : Fin 6, i ≠ j →
      (EssentialAfter f i j ∧ ∃ c, Low n (rs i c f) ∧ ¬ Cst (rs i c f)) ∨
      (EssentialAfter f j i ∧ ∃ c, Low n (rs j c f) ∧ ¬ Cst (rs j c f))) : Low (n + 2) f := by
  intro k p
  by_contra h
  have hl := hbase k p
  have hk : k = n + 1 := by omega
  subst k
  rcases p with ⟨tag, a, b, ha, hb, tail⟩
  have expensive : ¬ Av stock (comb tag a b) := by
    intro hc
    have shorter : Prog stock f n := prog_covered tail stock (by
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact hc
      · exact av_mem hu)
    have := hbase n shorter
    omega
  rcases av_stock_shape ha with hc | ⟨i, ai, rfl⟩
  · exact expensive (av_cheap tag ha hb (.inl hc))
  rcases av_stock_shape hb with hc | ⟨j, aj, rfl⟩
  · exact expensive (av_cheap tag ha hb (.inr hc))
  by_cases hij : i = j
  · subst j
    exact expensive (unary_av i (fun z => if tag then xor z ai && xor z aj else xor z ai || xor z aj))
  rcases hcover i j hij with ⟨hij', high⟩ | ⟨hji', high⟩
  · exact first_literal_excluded hij' high le_rfl tail
  · rw [comb_swap] at tail
    exact first_literal_excluded hji' high le_rfl tail

def renameInput (e : Fin 6 ≃ Fin 6) (f : F) : F := fun x => f (x ∘ e)

theorem av_renamed (e : Fin 6 ≃ Fin 6) {s : Set F} {f : F} (h : Av s f) :
    Av (renameInput e '' s) (renameInput e f) := by
  rcases h with ⟨v, rfl⟩ | ⟨u, hu, eq | eq⟩
  · exact Or.inl ⟨v, rfl⟩
  · rw [eq]
    exact av_mem ⟨u, hu, rfl⟩
  · rw [eq]
    exact av_not (av_mem ⟨u, hu, rfl⟩ : Av (renameInput e '' s) (renameInput e u))

theorem prog_renamed (e : Fin 6 ≃ Fin 6) {s : Set F} {f : F} {k : Nat}
    (p : Prog s f k) : Prog (renameInput e '' s) (renameInput e f) k := by
  induction k generalizing s f with
  | zero => exact av_renamed e p
  | succ k ih =>
    rcases p with ⟨tag,a,b,ha,hb,tail⟩
    have q := ih tail
    rw [Set.image_insert_eq] at q
    exact ⟨tag,renameInput e a,renameInput e b,av_renamed e ha,av_renamed e hb,q⟩

theorem rename_stock (e : Fin 6 ≃ Fin 6) : renameInput e '' stock = stock := by
  ext f
  constructor
  · rintro ⟨u, ⟨i,rfl⟩, rfl⟩
    exact ⟨e i, rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨fun x => x (e.symm i), ⟨e.symm i,rfl⟩, ?_⟩
    funext x
    simp [renameInput]

theorem rename_inverse (e : Fin 6 ≃ Fin 6) (f : F) :
    renameInput e.symm (renameInput e f) = f := by
  funext x
  have h : (x ∘ e.symm) ∘ e = x := by
    funext i
    simp
  exact congrArg f h

theorem lower_renamed (e : Fin 6 ≃ Fin 6) {f : F} {n : Nat} (hl : Low n f) :
    Low n (renameInput e f) := by
  intro k p
  have q := prog_renamed e.symm p
  rw [rename_stock, rename_inverse] at q
  exact hl _ q

theorem positive_lower_nonconstant {f : F} {n : Nat} (h : Low (n+1) f) : ¬ Cst f := by
  intro hc
  have p : Prog stock f 0 := Or.inl hc
  have hp := h _ p
  omega

theorem essential_after_at {f : F} {i j : Fin 6} (hij : i ≠ j) (a b : Nat)
    (ha : (pt a j = false ∧ f (pt a) ≠ f (Function.update (pt a) i (!(pt a i)))) ∧
      (pt b j = true ∧ f (pt b) ≠ f (Function.update (pt b) i (!(pt b i))))) :
    EssentialAfter f i j := by
  have general (d : Bool) (w : Nat) (hw : pt w j = d)
      (hneq : f (pt w) ≠ f (Function.update (pt w) i (!(pt w i)))) :
      ∃ x y : X, x j = d ∧ y j = d ∧ (∀ r, r ≠ i → x r = y r) ∧ f x ≠ f y := by
    refine ⟨pt w, Function.update (pt w) i (!(pt w i)), hw, ?_, ?_, hneq⟩
    · rw [Function.update_of_ne hij.symm, hw]
    · intro r hr
      rw [Function.update_of_ne hr]
  intro d
  cases d
  · exact general false a ha.1.1 ha.1.2
  · exact general true b ha.2.1 ha.2.2


def target : F := fun x => Nat.testBit (4277071594 * 2 ^ 32 + 4008372904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lower11_of_cofactors (h0 : Low 9 (rs 0 false target))
    (h2 : Low 9 (rs 2 false target)) : Low 11 target := by
  have same3 : renameInput (Equiv.swap (2 : Fin 6) (3 : Fin 6)) (rs 2 false target) = rs 3 false target := by
    apply funext
    decide +kernel
  have h3 : Low 9 (rs 3 false target) := same3 ▸ lower_renamed (Equiv.swap (2 : Fin 6) (3 : Fin 6)) h2
  have same4 : renameInput (Equiv.swap (2 : Fin 6) (4 : Fin 6)) (rs 2 false target) = rs 4 false target := by
    apply funext
    decide +kernel
  have h4 : Low 9 (rs 4 false target) := same4 ▸ lower_renamed (Equiv.swap (2 : Fin 6) (4 : Fin 6)) h2
  have same5 : renameInput (Equiv.swap (2 : Fin 6) (5 : Fin 6)) (rs 2 false target) = rs 5 false target := by
    apply funext
    decide +kernel
  have h5 : Low 9 (rs 5 false target) := same5 ▸ lower_renamed (Equiv.swap (2 : Fin 6) (5 : Fin 6)) h2
  apply lower_first_pair (n := 9)
  · exact one 0 false (good_at 2 60 0 (by decide +kernel)) h0
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact Or.inl ⟨essential_after_at (by decide) 4 2 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 2 4 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 2 8 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 2 16 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 2 32 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact Or.inr ⟨essential_after_at (by decide) 4 2 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact (hij rfl).elim
  · exact Or.inr ⟨essential_after_at (by decide) 1 10 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact Or.inr ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact Or.inr ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact Or.inr ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 10 1 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 10 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact (hij rfl).elim
  · exact Or.inl ⟨essential_after_at (by decide) 1 10 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 18 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 34 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 6 1 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact (hij rfl).elim
  · exact Or.inl ⟨essential_after_at (by decide) 1 18 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 34 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 6 1 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 10 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact (hij rfl).elim
  · exact Or.inl ⟨essential_after_at (by decide) 1 34 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 6 1 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 10 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 18 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact (hij rfl).elim

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : X, witness.eval (List.ofFn x) = target x := by decide +kernel

theorem upper13 : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 13 ∧
    ∀ x : X, C.eval (List.ofFn x) = target x :=
  ⟨witness, witness_mono, by decide, witness_eval⟩

end PEqualNP.Outside.FirstPair46868

#print axioms PEqualNP.Outside.FirstPair46868.lower11_of_cofactors
#print axioms PEqualNP.Outside.FirstPair46868.upper13

namespace PEqualNP.Outside.FirstPair46868

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def rd (w : List F) (i : ℕ) : F := fun x => (w.map fun f => f x).getD i false

def gv (w : List F) (g : Gate) : F := fun x => g.op.eval (g.inputs.map fun i => rd w i x)

theorem rd_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (i : ℕ) : Av s (rd w i) := by
  by_cases h : i < w.length
  · have e : rd w i = w[i] := by funext x; simp [rd, h]
    rw [e]
    exact hw _ (List.getElem_mem h)
  · exact Or.inl ⟨false, by funext x; simp [rd, Nat.le_of_not_lt h]⟩

theorem gv_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hl : g.inputs.length ≤ 2) :
    Av s (gv w g) ∨ (g.op ≠ .not ∧ ∃ t a b, Av s a ∧ Av s b ∧ gv w g = comb t a b) := by
  obtain ⟨op, args⟩ := g
  simp only at hop hl
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, r⟩⟩⟩
  · left
    exact Or.inl ⟨op.eval [], by funext x; simp [gv]⟩
  · left
    rcases hop with rfl | rfl | rfl
    · rw [show gv w ⟨.and, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.or, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.not, [i]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨by simp, true, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · exact Or.inr ⟨by simp, false, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · left
      rw [show gv w ⟨.not, [i, j]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · simp at hl

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

theorem toProg (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (o : ℕ) :
    ∀ (w : List F) (s : Set F), (∀ u ∈ w, Av s u) →
    ∃ k ≤ (gs.filter fun g => !isNot g).length,
      Prog s (rd (gs.foldl (fun w g => w ++ [gv w g]) w) o) k := by
  induction gs with
  | nil => exact fun w s hw => ⟨0, le_rfl, rd_av hw o⟩
  | cons g gs ih =>
    intro w s hw
    have hg' := hg g (by simp)
    have ih := ih fun v hv => hg v (by simp [hv])
    have hlen : (gs.filter fun g => !isNot g).length ≤
        ((g :: gs).filter fun g => !isNot g).length := by
      rw [List.filter_cons]
      split <;> simp
    rcases gv_av hw g hg'.1 hg'.2 with h | ⟨hn, t, a, b, ha, hb, e⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) s (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact hw _ h'
        · rw [List.mem_singleton.mp h']
          exact h)
      exact ⟨k, hk.trans hlen, p⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) (insert (comb t a b) s) (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact av_ins _ (hw _ h')
        · rw [List.mem_singleton.mp h', e]
          exact av_mem (Set.mem_insert _ _))
      refine ⟨k + 1, ?_, ⟨t, a, b, ha, hb, p⟩⟩
      have : isNot g = false := by
        rcases hg'.1 with h | h | h
        · simp [isNot, h]
        · simp [isNot, h]
        · exact absurd h hn
      simp [this]
      simpa using hk

theorem fold_eval (gs : List Gate) (x : X) : ∀ w : List F,
    (gs.foldl (fun w g => w ++ [gv w g]) w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f x) := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil]
    rfl

theorem binary_count {n : ℕ} {f : F} (hl : Low n f) (gs : List Gate) (o : ℕ)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ x : X, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    n ≤ (gs.filter fun g => !isNot g).length := by
  obtain ⟨k, hk, p⟩ := toProg gs hg o
    (List.ofFn fun (i : Fin 6) (x : X) => x i) stock (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g])
      (List.ofFn fun (i : Fin 6) (x : X) => x i)) o = f := by
    funext x
    rw [← he x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at p
  exact (hl k p).trans hk

def negationCount (gs : List Gate) : Nat := (gs.filter isNot).length

theorem gatePartition (gs : List Gate) :
    (gs.filter fun g => !isNot g).length + negationCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : isNot g <;> simp [negationCount, h] at ih ⊢ <;> omega

theorem claim_of_remaining (lower : Low 11 target)
    (shortOneNot : ∀ C : Circuit, FanInTwo C → C.size ≤ 12 → negationCount C.gates = 1 →
      (∀ x : X, C.eval (List.ofFn x) = target x) → False) :
    ∀ s : ℕ, HasCircuitSize 6 target s →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : X, C.eval (List.ofFn x) = target x := by
  intro s possible
  by_cases enough : 13 ≤ s
  · obtain ⟨C, mono, size, represents⟩ := upper13
    exact ⟨C, mono, size.trans enough, represents⟩
  · obtain ⟨⟨gs, out⟩, hfit, size, realizes⟩ := possible
    have legal : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
        g.inputs.length ≤ 2 := by
      simpa only [FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff] using hfit
    have minBinary := binary_count lower gs out legal realizes
    have total := gatePartition gs
    change gs.length ≤ s at size
    by_cases free : negationCount gs = 0
    · refine ⟨⟨gs, out⟩, ?_, size, realizes⟩
      intro g hg
      obtain ⟨kind, fan⟩ := legal g hg
      refine ⟨?_, fan⟩
      rcases kind with ea | eo | en
      · simp [ea]
      · simp [eo]
      · have occurs : g ∈ gs.filter isNot := List.mem_filter.mpr ⟨hg, by simp [isNot, en]⟩
        have empty : gs.filter isNot = [] := List.length_eq_zero_iff.mp free
        simp [empty] at occurs
    · exact False.elim (shortOneNot ⟨gs, out⟩ hfit (by change gs.length ≤ 12; omega)
        (by change negationCount gs = 1; omega) realizes)

end PEqualNP.Outside.FirstPair46868
