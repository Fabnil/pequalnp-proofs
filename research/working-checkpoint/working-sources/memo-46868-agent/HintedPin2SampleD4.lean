import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise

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


namespace Certificate46868.ConcreteSymmetries

def tableAt (entries : List (Fin 32)) (i : Fin 32) : Fin 32 := entries.getD i.val 0

def fromTables (forward backward : List (Fin 32))
    (left : ∀ i, tableAt backward (tableAt forward i) = i)
    (right : ∀ i, tableAt forward (tableAt backward i) = i) : AssignmentPerm :=
  ⟨tableAt forward, tableAt backward, left, right⟩

def pin2Perm0 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin2Perm1 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin2Perm2 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 20, 21, 22, 23, 28, 29, 30, 31] [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 20, 21, 22, 23, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin2Perm3 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23, 8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31] [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin2Perm4 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] [0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23, 8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin2Perm5 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 16, 17, 18, 19, 8, 9, 10, 11, 24, 25, 26, 27, 4, 5, 6, 7, 20, 21, 22, 23, 12, 13, 14, 15, 28, 29, 30, 31] [0, 1, 2, 3, 16, 17, 18, 19, 8, 9, 10, 11, 24, 25, 26, 27, 4, 5, 6, 7, 20, 21, 22, 23, 12, 13, 14, 15, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin2Perms : List AssignmentPerm := [pin2Perm0, pin2Perm1, pin2Perm2, pin2Perm3, pin2Perm4, pin2Perm5]

theorem pin2PermsSound : ∀ u ∈ pin2Perms,
    u lastAssignment = lastAssignment ∧ swizzle u (286594391 : W) = (286594391 : W) := by
  intro u hu
  simp only [pin2Perms, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Certificate46868.ConcreteSymmetries

namespace Certificate46868.HintedPin2

def shortCover (cs : List Cut) (g : W) (ws : List W) : Bool :=
  cs.all fun c => !cutBit c g || ws.any fun w => cutBit c w

theorem shortCover_of_live (cs : List Cut) (g : W) (ws : List W) (k : Nat)
    (h : live gate g k ws.toFinset) : shortCover cs g ws = true := by
  apply List.all_eq_true.mpr
  intro c _
  cases hc : cutBit c g with
  | false => simp [hc]
  | true =>
    obtain ⟨w, hm, hw⟩ := live_separates (fun w => cutBit c w = true) hc (cut_gate c) h
    simp only [hc, Bool.not_true, Bool.false_or]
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
  cuts : Nat → Nat
  moves : Nat → Nat

def emptyLayer : IndexedLayer := ⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩

def readPacked (blocks : Nat → Nat) (digits index : Nat) : Nat :=
  (blocks (index / 8) / 16 ^ (digits * (index % 8))) % (16 ^ digits)

def readCuts : Nat → Nat → List Cut
  | 0, _ => []
  | cap+1, code =>
    if code = 0 then []
    else
      let entry := code % 4096 - 1
      let a := entry / 32
      let b := entry % 32
      ⟨Fin.ofNat 32 a, Fin.ofNat 32 b⟩ :: readCuts cap (code / 4096)

def moveOK
    (perms : List AssignmentPerm) (prev : IndexedLayer) (child : List W) (entry : Nat) : Bool :=
  if entry = 0 then false
  else
    let dst := (entry-1) / 8
    if dst < prev.count then
      match perms[(entry-1) % 8]? with
      | none => false
      | some u => encode (sorted (child.map (swizzle u))) == prev.key dst
    else false

theorem moveOK_spec {perms : List AssignmentPerm} {prev : IndexedLayer}
    {child : List W} {entry : Nat} (h : moveOK perms prev child entry = true) :
    ∃ i < prev.count, ∃ u ∈ perms, encode (sorted (child.map (swizzle u))) = prev.key i := by
  unfold moveOK at h
  by_cases he : entry = 0
  · simp [he] at h
  · have h' : (entry-1)/8 < prev.count := by
      by_contra hn
      simp [he, hn] at h
    simp only [he, ite_false, h', ite_true] at h
    cases hp : perms[(entry-1) % 8]? with
    | none => simp [hp] at h
    | some u =>
      exact ⟨_, h', u, List.mem_of_getElem? hp, by simpa [hp] using h⟩

def movesOK (perms : List AssignmentPerm) (prev : IndexedLayer) : List (List W) → Nat → Bool
  | [], _ => true
  | child :: rest, packed =>
    moveOK perms prev child (packed % 65536) && movesOK perms prev rest (packed / 65536)

theorem movesOK_at {perms : List AssignmentPerm} {prev : IndexedLayer}
    {children : List (List W)} {packed : Nat} (h : movesOK perms prev children packed = true)
    {child : List W} (hm : child ∈ children) :
    ∃ i < prev.count, ∃ u ∈ perms, encode (sorted (child.map (swizzle u))) = prev.key i := by
  induction children generalizing packed with
  | nil => simp at hm
  | cons c cs ih =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact moveOK_spec hh.1
    · exact ih hh.2 hm

def rowOK (g : W) (perms : List AssignmentPerm) (prev : IndexedLayer)
    (fuel : Nat) (cs : List Cut) (words : List W) (packedMoves : Nat) : Bool :=
  !words.contains g && match fuel with
  | 0 => true
  | k+1 => movesOK perms prev (shortChildren cs g k words) packedMoves

def checkRow (g : W) (perms : List AssignmentPerm) (prev curr : IndexedLayer)
    (fuel index : Nat) : Bool :=
  rowOK g perms prev fuel (readCuts 64 (curr.cuts index)) (decode (fuel+1) (curr.key index)) (curr.moves index)

theorem indexedLayers_reject (g : W) (perms : List AssignmentPerm) (layers : Nat → IndexedLayer)
    (hPerms : ∀ u ∈ perms, u lastAssignment = lastAssignment ∧ swizzle u g = g)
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
    simpa [hmem] using hg
  | succ k ih =>
    intro hl
    have width := live_card hl
    rw [List.toFinset_card_of_nodup hnd] at width
    have step := hLayer (k+1) (Nat.le_refl _) i hi
    unfold checkRow at step
    rw [← hw, decode_encode ws (k+2) width] at step
    have hrow := Bool.and_eq_true_iff.mp step
    rcases shortChildren_complete (readCuts 64 ((layers (k+1)).cuts i)) hnd hl with here | ⟨c, hmem, hcnd, hcl⟩
    · simpa [here] using hrow.1
    · obtain ⟨j, hj, u, hu, he⟩ := movesOK_at hrow.2 hmem
      obtain ⟨hfix, hgoal⟩ := hPerms u hu
      exact ih (fun j hj => hLayer j (Nat.le_succ_of_le hj)) _
        (swizzle_sorted_nodup u hcnd) _ hj he (swizzle_list u hfix hgoal hcl)

end Certificate46868.HintedPin2


namespace Certificate46868.HintedPin2

private def precedingKeyBlocks (block : Nat) : Nat :=
  (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then 0x1333333331155555500f0f0f0000000ff13333333311555555000f0f0f000000ff133333333115511550f0f0f0f00005577133333333111555550f0f0f0f000000ff1115555550f0f0f0f00cccccc000000ff1115511550f0f0f0f00cc00cc000055ff1111111330f0f0f0f00555555000000ff1111111110f0f0f0f0055007700005555 else 0x151555555333333330f0f0f0f000000ff13ff03ff033333333155515550000ffff13333333330f0f0f011555555000000ff13333333322aaaaaa030f0f0f000000ff13333333322aaaaaa000f0f0f000000ff133333333115555550f0f0f0f000011ff133333333115555550f0f0f0f000000ff13333333311555555030f0f0f000000ff) else (if block < 3 then 0x1555555551f1f1f1f117711770000ffff15555555513131313000f0f0f000000ff15555555511333333000f0f0f000000ff155555555111f111f0ccc0ccc0000ffff15555555511131313000f0f0f000000ff15555555511113333000f0f0f000000ff15555555511111133000f0f0f000000ff1535353531515151500ff00ff0000ffff else 0x155555555333333330005050f000000ff1555555553333333300040f0f000000ff15555555533333322000f0f0f000000ff15555555533333303000f0f0f000000ff15555555533323232000f0f0f000000ff15555555533303333000f0f0f000000ff15555555533303033000f0f0f000000ff1555555551f1f1f1f11ff11ff00007777)) else (if block < 6 then (if block < 5 then 0x15555555533333333000e0e0e000000ff15555555533333333000d0f0f000000ff15555555533333333000c0f0f000000ff15555555533333333000c0c0f000000ff1555555553333333300070f0f000000ff1555555553333333300070f0f000000771555555553333333300070707000000ff1555555553333333300050f0f000000ff else 0x15555555533333333000f0ccf0000ffff15555555533333333000f0ccf00000fff15555555533333333000f0c0f00000cff15555555533333333000f055f0000ffff15555555533333333000f055f00000fff15555555533333333000f050f000005ff15555555533333333000e0f0f000000ff15555555533333333000e0f0f000000ee) else (if block < 7 then 0x15555555533333333000f0f0f000000fa15555555533333333000f0f0f000000f315555555533333333000f0f0f000000ee15555555533333333000f0f0f000000cf15555555533333333000f0f0f0000007715555555533333333000f0f0f0000005f15555555533333333000f0f0a000000ff15555555533333333000f0f03000000ff else 0x15555555533333333000faf0f000000ff15555555533333333000f3f0f000000ff15555555533333333000f0fff0000000f15555555533333333000f0fcf000000ff15555555533333333000f0f5f000000ff15555555533333333000f0f0f00000cff15555555533333333000f0f0f000005ff15555555533333333000f0f0f000000ff))) else (if block < 12 then (if block < 10 then (if block < 9 then 0x1555555553333333300afaf0f000000ff1555555553333333300af000f00000fff15555555533333333008f8f8f000000ff15555555533333333008f008f00000fff15555555533333333003f3f0f000000ff15555555533333333003f000f00000fff15555555533333333001f1f1f000000ff15555555533333333001f001f00000fff else 0x15555555533333333030f030f00000cff15555555533333333030f030f000005ff1555555553333333303070f0f000000ff1555555553333333303070707000000ff15555555533333333020f0f0f000000ff15555555533333333010f0f0f000011ff15555555533333333010f0f0f000000ff1555555553333333301050f0f000000ff) else (if block < 11 then 0x155555555333333330a0f0a0f000005ff155555555333333330a0e0f0f000000ff155555555333333330a0e0e0e000000ff15555555533333333080f0f0f000088ff15555555533333333080f0f0f000000ff15555555533333333080c0f0f000000ff15555555533333333030f0f0f000000ff15555555533333333030f0f03000000ff else 0x15555555533333333330f0f0f000000ff15555555533333333300f300f00000fff15555555533333333111f1f1f000000ff15555555533333333111f111f00000fff155555555333333330b0f0f0f000000ff155555555333333330a0f0f0f000000ff155555555333333330a0f0f0a000000ff155555555333333330a0f0a0f00000cff)) else (if block < 14 then (if block < 13 then 0x15555555533373737000f0f0f000000ff155555555333733370f0f0f0f000005ff1555555553337333700000f0f000000ff15555555533333f33000f0f0f000000ff155555555333333ff000f0f0f00000033155555555333333f3000f0f0f000000ff15555555533333377000f0f0f000000ff15555555533333333330f3f0f000000ff else 0x155555555333f3f3f00030303000000ff155555555333f3f330f0f0f0f000000ff155555555333f3f33000f0f0f000000ff155555555333f3f0f33333333000000ff155555555333f333300000f0f000000ff155555555333f300f3333333300000fff155555555333f000f3333333300000fff155555555333737370f0f0f0f000000ff) else (if block < 15 then 0x15555555555505ff03333333300000fff155555555555050f033333333000000ff1555555554c4c4c4c000f0f0f000000ff15555555544cccccc000f0f0f000000ff155555555444c4c4c000f0f0f000000ff1555555554444cccc000f0f0f000000ff155555555444444cc000f0f0f000000ff155555555333f3f3f03030303000000ff else 0x177707770555555553333333300000fff1777070705555555533333333000000ff15ff05ff0555555553333333300000fff155f0f0f05555555533333333000000ff1555555555550fff03333333300000fff1555555555550f0f033333333000000ff))))
private def precedingKey (i : Nat) : Nat := readPacked precedingKeyBlocks 33 i
def preceding : IndexedLayer := ⟨126, precedingKey, fun _ => 0, fun _ => 0⟩

private def f4KeyBlocks (block : Nat) : Nat :=
  0x1115555550f0f0f0f00ff00ff00cccccc0000ffff00000000133333333115555550f0f0f0f000000ff133ffffff33333333115555550f0f0f0f000000ff
private def f4Key (i : Nat) : Nat := readPacked f4KeyBlocks 41 i
private def f4CutsBlocks (block : Nat) : Nat :=
  0x14f0d70cf39e04403202a0260240000cf02a14f02618f02418e04400000015b06b00a18f02414f026
private def f4Cuts (i : Nat) : Nat := readPacked f4CutsBlocks 27 i
private def f4MovesBlocks (block : Nat) : Nat :=
  0x190000000000000019006900410075
private def f4Moves (i : Nat) : Nat := readPacked f4MovesBlocks 14 i
def level4 : IndexedLayer := ⟨3, f4Key, f4Cuts, f4Moves⟩

def exampleFuel : Nat := 4
def exampleLayer : IndexedLayer := level4
def exampleEdges : List Nat := [4, 0, 1]

end Certificate46868.HintedPin2


namespace Certificate46868.HintedPin2

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
theorem exampleD4_0 : checkRow (286594391 : W) ConcreteSymmetries.pin2Perms preceding exampleLayer exampleFuel 0 = true := by
  decide +kernel

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
theorem exampleD4_1 : checkRow (286594391 : W) ConcreteSymmetries.pin2Perms preceding exampleLayer exampleFuel 1 = true := by
  decide +kernel

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
theorem exampleD4_2 : checkRow (286594391 : W) ConcreteSymmetries.pin2Perms preceding exampleLayer exampleFuel 2 = true := by
  decide +kernel

end Certificate46868.HintedPin2
