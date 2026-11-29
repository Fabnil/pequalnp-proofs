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



namespace Certificate46868.IndexedSearch.Pin0

def goal : W := 358045567

private def wordDictionaryBlocks (block : Nat) : Nat :=
  (if block < 28 then (if block < 14 then (if block < 7 then (if block < 3 then (if block < 1 then 0x440000003f0000000f0000000c0000000a000000050000000300000000 else (if block < 2 then 0xcf000000cc000000c0000000af000000aa000000880000005f00000055 else 0xaaa000005ff00000555000003ff000000ff000000fc000000ee000000dd)) else (if block < 5 then (if block < 4 then 0x44440000404000003fff00000fff00000f0f00000cff00000ccc00000aff else 0x55dd0000555f000055550000545400004fff000044ff000044cc00004455) else (if block < 6 then 0x88aa000088880000808000007fff00005fff00005f5f000057ff000055ff else 0xaaff0000aaee0000aaaf0000aaaa0000aa000000a8a8000088ff000088cc))) else (if block < 10 then (if block < 8 then 0xc8c80000c4c40000c0ff0000c0cc0000c0c00000c0000000bbbb0000afff else (if block < 9 then 0xceee0000ccff0000ccfc0000ccee0000ccdd0000cccf0000cccc0000ccc0 else 0xdfff0000ddff0000dddd0000dcdc0000d5d50000cfff0000cfcf0000ceff)) else (if block < 12 then (if block < 11 then 0xeeee0000eeec0000eeea0000ecec0000eaff0000eaee0000eaea0000eaaa else 0xfafa0000f3f30000f0f00000f0000000efff0000eeff0000eefe0000eeef) else (if block < 13 then 0xfeff0000fefe0000fefc0000feee0000fdfd0000fcff0000fcfc0000fccc else 0xfffc0000fff00000ffcc0000ffaa0000ff550000ff330000ff0f0000ff00)))) else (if block < 21 then (if block < 17 then (if block < 15 then 0xaffff000aaaaa0005ffff000555550003ffff0000ffff0000fffe0000fffd else (if block < 16 then 0xff00f000fcccf000faaaf000f555f000f333f000f0f0f000cffff000ccccc else 0x44ffff0044cccc0044555500444444003fffff003f3f3f000fffff000ff0ff)) else (if block < 19 then (if block < 18 then 0x5fffff005f5f5f0055ffff0055ff550055ccdd0055aaff0055555500550055 else 0xaaffaa00aaccee00aaaaaa00aa00aa0088ffff0088cccc0088aaaa00888888) else (if block < 20 then 0xcc44cc00cc00cc00c0ffff00c0cccc00c0c0c000afffff00afafaf00aaffff else 0xddffff00dddddd00cfffff00cfcfcf00ccffff00ccffcc00ccf0fc00cccccc))) else (if block < 24 then (if block < 22 then 0xeeffff00eeeeee00ee55ff00ee44ee00ee11ff00ee00ff00ee00ee00ea00ea else (if block < 23 then 0xff003300ff000000fe00fe00fcffff00fcfcfc00fa00fa00f000f000ef00ef else 0xff03ff00ff00ff00ff00ee00ff00bb00ff00af00ff00aa00ff005500ff003f)) else (if block < 26 then (if block < 25 then 0xffccff00ffc0ff00ffaaff00ffaa0000ff55ff00ff555500ff33ff00ff0fff else 0x1ff01ff00ffffff00ffffcc00ffffaa00ffff5500ffff0f00ffff0000ffeeff) else (if block < 27 then 0x5f5f5f50555ffff05555555050f0f0f0505050503ffffff03ff03ff03030303 else 0xc0f0f0f0c0c0c0c0affffff0aaaffff0aaaaaaa0a0a0a0a05ffffff05ff05ff))))) else (if block < 42 then (if block < 35 then (if block < 31 then (if block < 29 then 0xf000f000f0000000e0f0e0f0e0e0e0e0cffffff0cff0cff0cccffff0ccccccc else (if block < 30 then 0xf0f0f0c0f0f0f0a0f0f0f000f0f0a0a0f0f03030f0f00000f0a0f0a0f0a0a0a else 0xf0f5f5f0f0f5f0f0f0f4f4f0f0f1f1f0f0f0fff0f0f0f5f0f0f0f3f0f0f0f0f)) else (if block < 33 then (if block < 32 then 0xfff0fff0fff00000f5f5f5f0f5f0f5f0f1f0f1f0f0fffff0f0fff0f0f0fcf0f else 0x15ff15ff1555555515153f3f151515151333133311ff11ff1111ffff0fffffff) else (if block < 34 then 0x2aaaaaaa2a2a2a2a282828281f1f5f5f1f1f1f1f1f1f0f0f1f0f1f0f17171717 else 0x333322223333111133330033333300003322332232323232303330332c2c2c2c))) else (if block < 38 then (if block < 36 then 0x333333733333333f3333333b3333333733333333333333303333330033333030 else (if block < 37 then 0x33337333333372723333666633333777333333ff333333cc3333337f33333377 else 0x33339999333388883333777f3333777733337773333377333333737733337373)) else (if block < 40 then (if block < 39 then 0x3333f3f33333f3733333f3333333dddd3333cccc3333c3c33333bbbb3333b333 else 0x33cccccc33777777337733773373777733737373333777773333ffff3333f777) else (if block < 41 then 0x37773777373777773737373733ffffff33ff77ff33ff33ff33ff000033f333f3 else 0x3f3f00003f3333333f0f3f0f3f0f0f0f3d3d3d3d3c3cfcfc3c3c3c3c37777777)))) else (if block < 49 then (if block < 45 then (if block < 43 then 0x4040cccc4040c0c0404055554040444440404040400040003fffffff3f3f3f3f else (if block < 44 then 0x444444cc444444554444444444440000444044404343434340cccccc4040ffff else 0x4444f4f44444eeee4444cccc4444c4c4444477774444555544445454444444ff)) else (if block < 47 then (if block < 46 then 0x44cccccc44cc44cc447777774455ffff4455ccff44555555444ccccc4444ffff else 0x5050ffff505050504ccccccc4ccc4ccc4c4c4c4c4747474744ffffff44ccffff) else (if block < 48 then 0x5454ffff5454fcfc5454555554545454544454445151515150f0f0f050f050f0 else 0x5555005555550000555455555554555455545454555055505500550055000000))) else (if block < 53 then (if block < 51 then (if block < 50 then 0x5555555455555550555555445555550055555050555544445555333355551111 else 0x555555dd555555aa5555557f555555775555555f5555555d5555555755555555) else (if block < 52 then 0x5555d5d55555cccc5555aaaa555599995555777755555fff55555757555555ff else 0x555fffff555f555f55575757555755575555ffff5555fdfd5555ddff5555dddd)) else (if block < 55 then (if block < 54 then 0x5703570355ffffff55ff55ff55ff00ff55ff000055ddffff55dddddd55aaaaaa else 0x63636363626262625fffffff5fff5fff5f5f5f5f5f005f005f00000057575757) else (if block < 56 then 0x77775555777733337777000077337733737373736666cccc6666777766666666 else 0x7d7d7d7d7c7c7c7c7777ffff77777777))))))
private def wordDictionary (i : Nat) : Nat := readPacked wordDictionaryBlocks 8 i
private def cutDictionary : List Cut := [⟨28, 29⟩, ⟨18, 19⟩, ⟨17, 21⟩, ⟨28, 30⟩, ⟨3, 11⟩, ⟨6, 7⟩, ⟨22, 30⟩, ⟨3, 7⟩, ⟨5, 7⟩, ⟨9, 25⟩, ⟨26, 30⟩, ⟨14, 30⟩, ⟨17, 25⟩, ⟨12, 13⟩, ⟨17, 19⟩, ⟨25, 26⟩, ⟨3, 19⟩, ⟨11, 26⟩, ⟨4, 21⟩, ⟨5, 29⟩, ⟨9, 13⟩, ⟨10, 11⟩, ⟨5, 23⟩, ⟨20, 23⟩, ⟨10, 27⟩, ⟨21, 28⟩, ⟨9, 11⟩, ⟨1, 7⟩, ⟨1, 21⟩, ⟨24, 29⟩, ⟨7, 22⟩, ⟨25, 28⟩, ⟨3, 27⟩, ⟨9, 27⟩, ⟨13, 14⟩, ⟨10, 30⟩, ⟨20, 30⟩, ⟨24, 30⟩, ⟨1, 13⟩, ⟨2, 11⟩, ⟨5, 13⟩, ⟨8, 11⟩, ⟨20, 21⟩, ⟨24, 25⟩, ⟨1, 11⟩, ⟨2, 7⟩, ⟨3, 23⟩, ⟨5, 21⟩, ⟨6, 23⟩, ⟨6, 30⟩, ⟨7, 14⟩, ⟨11, 14⟩, ⟨12, 30⟩, ⟨13, 28⟩, ⟨14, 15⟩, ⟨16, 25⟩, ⟨17, 29⟩, ⟨21, 22⟩, ⟨24, 27⟩, ⟨26, 27⟩]
private def f3KeyBlocks (_block : Nat) : Nat :=
  0x1c01b31070721b014b0be0721b01050be0721a61470ff0721a51500be0721a41500d10721901500d10731901390ff07b
private def f3Key (i : Nat) : Nat := readPacked f3KeyBlocks 12 i
private def f3CutsBlocks (_block : Nat) : Nat :=
  0x8100040103904000800080010900000800000050b00000000000109890000020500000d00000000500004d0000100018000c40000204008012840
private def f3Cuts (i : Nat) : Nat := readPacked f3CutsBlocks 15 i
private def f3MovesBlocks (_block : Nat) : Nat × Nat :=
  (0x0, 0x0)
private def f3Moves (i : Nat) : Nat := readVariable f3MovesBlocks 2 i
def level3 : IndexedLayer := ⟨8, fun i => unpackKey wordDictionary 8 (f3Key i), fun i => readCuts cutDictionary (f3Cuts i), f3Moves⟩

private def f4KeyBlocks (block : Nat) : Nat :=
  (if block < 16 then (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then 0x18b12c0f00be07218612c0f70be07218511b0f00be07218411b0f00be07218411b0f00be06f18311b0f00be07211b10f0f00be07211b1060f00be072 else 0x19011b0d40be02819010b0be0a00721901030f00be02b1901020f00a007218f11b0f00be07218e11e0f00be07218d11b0f00ce01318c1200f00be072) else (if block < 3 then 0x19011b0e80ce01319011b0e50be05a19011b0e40ce01319011b0e40a905719011b0df0ce01319011b0df0be04619011b0d70be07219011b0d40ce013 else 0x19011b0f00a805119011b0f00a501319011b0f00a401319011b0f008f01319011b0f008e01319011b0ef0ce01319011b0ee0ce01319011b0e90ce013)) else (if block < 6 then (if block < 5 then 0x19011b0f00af01319011b0f00af01119011b0f00ae01319011b0f00ad07219011b0f00ac07219011b0f00ab07219011b0f00aa05719011b0f00a9057 else 0x19011b0f00be02319011b0f00bd05719011b0f00bc05719011b0f00ba05719011b0f00b506619011b0f00b505719011b0f00b205719011b0f00b0057) else (if block < 7 then 0x19011b0f00be05019011b0f00be04f19011b0f00be04a19011b0f00be04819011b0f00be04719011b0f00be02c19011b0f00be02b19011b0f00be029 else 0x19011b0f00be05919011b0f00be05819011b0f00be05719011b0f00be05619011b0f00be05519011b0f00be05319011b0f00be05219011b0f00be051))) else (if block < 12 then (if block < 10 then (if block < 9 then 0x19011b0f00be07019011b0f00be06f19011b0f00be06719011b0f00be06619011b0f00be06519011b0f00be06419011b0f00be05b19011b0f00be05a else 0x19011b0f00c502819011b0f00c402819011b0f00c303719011b0f00c104619011b0f00c002819011b0f00bf06119011b0f00be07219011b0f00be071) else (if block < 11 then 0x19011b0f00ce00b19011b0f00ce00619011b0f00cd01319011b0f00cc01319011b0f00cb01319011b0f00cb00b19011b0f00ca01319011b0f00c9013 else 0x19011b0f00ce02819011b0f00ce02219011b0f00ce01619011b0f00ce01419011b0f00ce01319011b0f00ce01219011b0f00ce01119011b0f00ce00c)) else (if block < 14 then (if block < 13 then 0x19011b0f50be05719011b0f40be05719011b0f00e301319011b0f00d901619011b0f00d901319011b0f00d806619011b0f00cf06619011b0f00ce03d else 0x19011b0ff07c07219011b0ff07b07219011b0fc0be05719011b0fb0be05719011b0f90be01c19011b0f70be05719011b0f70be02b19011b0f70be01c) else (if block < 15 then 0x19011b10a0be05719011b1090be05a19011b1090be05719011b1070f005119011b1020f005a19011b10007a01319011b0ff08100519011b0ff07f072 else 0x19011e0f00ce01319011e0f00be07219011d0f00be07219011c0f00be07219011b10b10205719011b10b0be05a19011b10b0be05719011b10b0a9057)))) else (if block < 24 then (if block < 20 then (if block < 18 then (if block < 17 then 0x1901240f00be0721901230f10be0721901220f00be0721901210f00be0721901200f20be0721901200f00ce0131901200f00be07219011f0f00be072 else 0x19012a0f60be07219012a0f00be0371901290f00be0721901280f00be0721901280f00be0341901270f00be0721901260f00be0721901250f00be072) else (if block < 19 then 0x19012c0f00ce01319012c0f00be07219012c0f00be05719012c0f00be03719012c0f00be03419012c0f00be01c19012c0f00ba03419012b0f00be072 else 0x19012d0f00be07219012c0f70c307219012c0f70be07219012c0f70be03419012c0f60be07219012c0f50be07219012c0f40be07219012c0f20be072)) else (if block < 22 then (if block < 21 then 0x1901350f00be01c1901340f00be0721901340f00be0341901330f00be0721901320f00be0721901300f00be07219012f0f00be07219012e0f00be072 else 0x19013d0f00be05719013c0f00be07219013b0f00be07219013a0f00be0721901380f00be0721901360f00be0721901350f00be0721901350f00be034) else (if block < 23 then 0x1901450f00be0661901450f00be05119013f0f00be07219013e0fd0be07219013e0f00ce01319013e0f00be07219013e0f00be03419013d0f70be072 else 0x19014e0f00ce01319014d11b0be04a19014c0be0a00721901480f00be0721901460f70be07219014510b0be0721901450f70be0721901450f00ce013))) else (if block < 28 then (if block < 26 then (if block < 25 then 0x19015014b0be07219015014a0be0721901501490be0721901501100be07219015010d0be0721901501080be0721901500d00ce0131901500be0b3072 else 0x1901740f00be02b1901721500be07219016f0f00ce01319016f0f00be07219016d0f00be0721901690f00be07219015a1500be0721901590f00be072) else (if block < 27 then 0x19311e0f00be07219311b0f00ce01319311b0f00be07219211b0f00be07219111b0f00be07219017916f0be07219017811b0be02b1901750f00be072 else 0x19b11b0f00be05719911b0f00be06119812c0f00be0721981200f00be07219811b0f00ce00b19611b0f00be07219511b0f00be0721941230f00be072)) else (if block < 30 then (if block < 29 then 0x1a312c0f70be0721a312c0f00be0341a01390f00be0341a012c0f00be07219d12c0f00be07219d11b0f00be07219c11b0f00be07219b1390f00be034 else 0x1b01a31500be0721b01901500be0721b01811500be0721b015010e0be0721b01501040be0721af1901500be0721a811b0f00be0721a411b0f00be06f) else (if block < 31 then 0x1b819010b0be0721b81900f00be0721b81900f00be0571b811b0f00be0571b71900f00be0721b61900f00be0721b31901450d80721b119011b0f0013 else (if block < 32 then 0x1c019010b0be0721c019010b0be0571c01901090be0721bc19010b0be0721bc1901090be0721bb19010b0be0721ba1900f00be0721b91900f00be072 else 0x1c31901500be0721c21901500be0721c01b31040be0721c019014c0be0721c019010c0be072))))))
private def f4Key (i : Nat) : Nat := readPacked f4KeyBlocks 15 i
private def f4CutsBlocks (block : Nat) : Nat :=
  (if block < 16 then (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then 0x8300000123920000200400005d80008900040103b00008900040103b00000900100103b00008b00000103b00008900040103b00008900040103b0 else 0x200000041309a00001820000103b00008800040101f00008410000105b00008900040103b0000890004001b200000801040005a8000050004250390) else (if block < 3 then 0x2801040005880100000003109b00000021240005a00100000003109b00000821040005a00000002003129b00002000800107980000000840805a8 else 0x808100040103b00000811040005a00100900040004b00000801040005a8020010004200b1000008010c0004a8000280104000588000280104000588)) else (if block < 6 then (if block < 5 then 0x800011040005a00800011040405a0080010104000bb00808100040103b00808100040103b00808100040103b00008100042503900808100040103b0 else 0x8800040101f00008900040103b00028180040501900028580040101900808100040103b00008100042503900008180040503900008900040103b0) else (if block < 7 then 0x120008040501b00008800040101f00008800040101f00008800040101f00008000042501d00008900040103b00008800040101f00000800000147a8 else 0x8900040103b00008100042503900008100042503900000100102502900008100042503900008900040103b0000010001054990000010001054990))) else (if block < 12 then (if block < 10 then (if block < 9 then 0x900100103b00000900100103b00008900040103b00008900040103b00000900100103b00008100042503900008900040103b00008900040103b0 else 0x901040003f00000400041001b20008900040103b00000900001103f00008801040003f00008900100103b00008900040103b00008900040103b0) else (if block < 11 then 0x881040005a80000901041004380000800040804b8002000004202b900000001043003910000080041001910000000043829b00000000043021b0 else 0x801040005a80000801040005a80000801040005a80000801000045a80000801040005a8000184100000ba00000801040405a80000881040405a8)) else (if block < 14 then (if block < 13 then 0x8100042503900008900040103b0000080000180ba8008000100100ba9000000100300ba90080080001109b80000000003109b80000801040005a8 else 0x8540400141c20010040000160e40142000003109900008900040103b00008000040121f00008500042103900008400042101d00008400042101d0) else (if block < 15 then 0x8100042503900008900040103b00008100042503900488100040503900000104002149b00000008003801a90000140100001e90008040000561e0 else 0x84000180528000890004001b20000890004001b200008900040103b00000104002149b00008900040103b00008900040103b00808100040103b0)))) else (if block < 24 then (if block < 20 then (if block < 18 then (if block < 17 then 0x81000401239280000000c005620000100000400dc8000850004300b04000850004210390004080104200598000850004210390000850004210390 else 0x8900040103b00008900040103b00008500042103900008500042103900100008440001d00008900040103b0000870004010390000870004010390) else (if block < 19 then 0x801440025980008100040123920100000400501d60100000440505d00100000440005d00100000400121d60020000440005d0000810004012392 else 0x8100041063060000400400101de0000000400121de0000000440005d80000000400121de000810004012392000810404010392000810004012392)) else (if block < 22 then (if block < 21 then 0x8800040101f00000000004405f80100000000005f00100000004005d80100000080105580008900040103b00000200004405d80100000004005d8 else 0x8100042503900008100040123920008500042103908008000040121d00008100040123920008500042103900008900040103b00120008040001b0) else (if block < 23 then 0x8900040103b0010080000150990010001000010598000080006030798000080104002598800850004012390090000004061590000850004210390 else 0x80000180ba80008000040121f00100030000121b00008c00001123980000c00400101dc0008900040103b0008850004010390000080100100ba8))) else (if block < 28 then (if block < 26 then (if block < 25 then 0x200000108f00000820000102f00000000002108f00000000002108f00000220080108d0000080008011af000018010c000ea00000820040142b0 else 0x8800040101f00000020800108f00000800040805a80008900040103b00100010000105980008900040103b00000020000188f00008900040103b0) else (if block < 27 then 0x890004001b20000090000180528000890004001b20000890004001b200008900040103b00008900040103b00008800040101f00008900040103b0 else 0x100001520b0000810000014bb00000000461003900040000000351840020000041003900050880040403a0002080004104624800000004005780)) else (if block < 30 then (if block < 29 then 0x100000151940000100000151940000000044404d20008100009201900000100040621920000900040601b00008100009201900000000000505d2 else 0x820000150b00000020000108f00001220000108f00000000000148f00080a20080108500000820040148b00200900040101b00008900040103b0) else (if block < 31 then 0x400010df0000000000010dd8000000000050cf00008100003502900000020000109d80000204040109d00008100000109f80000801040005a8 else (if block < 32 then 0x20000108f00100000000108f00000030000108b00001024000109b00000034000109b00000024000109f04000102004041b00100000000105d8 else 0x2200801123200000000c2146320008b00040123900100030000100b02008220000100d0))))))
private def f4Cuts (i : Nat) : Nat := readPacked f4CutsBlocks 15 i
private def f4MovesBlocks (block : Nat) : Nat × Nat :=
  (if block < 16 then (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 3 then (0x0, 0x0) else (0x20202020200000000, 0xb1))) else (if block < 6 then (if block < 5 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 7 then (0x0, 0x0) else (0x0, 0x0)))) else (if block < 12 then (if block < 10 then (if block < 9 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 11 then (0x60604040402000000, 0x71d1d1) else (0x0, 0x0))) else (if block < 14 then (if block < 13 then (0x0, 0x0) else (0x10100000000000000, 0x1)) else (if block < 15 then (0x60606060606060000, 0x530033) else (0x20000000000000000, 0x37))))) else (if block < 24 then (if block < 20 then (if block < 18 then (if block < 17 then (0x20200000000000000, 0x31) else (0x0, 0x0)) else (if block < 19 then (0x0, 0x0) else (0x0, 0x0))) else (if block < 22 then (if block < 21 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 23 then (0x20202020200000000, 0x85) else (0x0, 0x0)))) else (if block < 28 then (if block < 26 then (if block < 25 then (0x10101010101010000, 0x5) else (0x0, 0x0)) else (if block < 27 then (0x20200000000000000, 0x57) else (0x60606060604040200, 0xd17151))) else (if block < 30 then (if block < 29 then (0x0, 0x0) else (0x80606060600000000, 0xa189008a)) else (if block < 31 then (0x0, 0x0) else (if block < 32 then (0x0, 0x0) else (0x80808020200, 0xe100e2e4)))))))
private def f4Moves (i : Nat) : Nat := readVariable f4MovesBlocks 2 i
def level4 : IndexedLayer := ⟨261, fun i => unpackKey wordDictionary 8 (f4Key i), fun i => readCuts cutDictionary (f4Cuts i), f4Moves⟩

private def f5KeyBlocks (block : Nat) : Nat :=
  (if block < 38 then (if block < 19 then (if block < 9 then (if block < 4 then (if block < 2 then (if block < 1 then 0x19011b0f00be06600019011b0f00be05a00019011b0f00be05700019011b0f00be05100019011b0f00be04a00019011b0f00be02b00019011b0f00a905700018411b0f00be072 else 0x19011e0f00be07200019011b10b0be05700019011b0f00ce02800019011b0f00ce01300019011b0f00ce00b00019011b0f00c901300019011b0f00be07200019011b0f00be06f) else (if block < 3 then 0x19013e0f00be0720001901350f00be0720001901330f00be07200019012c0f70be07200019012c0f00be07200019012c0f00be0340001901280f00be0720001901200f00be072 else 0x17a15d11b0f00be0720001c019010b0be0720001b81900f00be0720001b01901500be07200019d11b0f00be07200019311b0f00be07200019016f0f00be0720001901501490be072)) else (if block < 6 then (if block < 5 then 0x18611b0f00be07202518611b0f00be03402518611b0f00ba07202518215d11b0f00be07218111b0f00be09507218111b0f00be08907218011b0f00be09507218011b0f00be089072 else 0x18a11b0f00be07202518811b0f00be07202e18811b0f00be07201f18811b0f00be04103418711b0f00be07203418711b0f00be07202518612c0f00be07202518611b0f00be072034) else (if block < 7 then 0x1901130f00be0720431901120f00be0720411901110f00be07204118e11b0f00be07200518d11b0f00be07201318c11b0f00be07200b18c11b0f00be07200818a11b0f00be072034 else (if block < 8 then 0x1901170f00be0720411901170f00be07201f1901160f00be0720411901160f00be07202e1901160f00be0410341901150f00be0720411901140f00be0720411901140f00be07202e else 0x19011b0eb0be07203b19011b0e90be07201319011b0e90be07200819011b0e40be07201319011a0f00be0720051901190f00be07200e1901180f00be0720411901170f00be07204d)))) else (if block < 14 then (if block < 11 then (if block < 10 then 0x19011b0f00a907205719011b0f00a907204119011b0f00a907203419011b0f00a907202519011b0ef0be07201319011b0ee0be07201319011b0ee0be07200819011b0ec0ba072025 else 0x19011b0f00ba07202519011b0f00ba07201f19011b0f00ba03402519011b0f00b807204119011b0f00b807203b19011b0f00b607202819011b0f00b606801319011b0f00b2072041) else (if block < 12 then 0x19011b0f00be02a01319011b0f00be02501c19011b0f00bd07202519011b0f00bc07204119011b0f00bc07201f19011b0f00bb07202519011b0f00ba07204119011b0f00ba072034 else (if block < 13 then 0x19011b0f00be04101c19011b0f00be03b03419011b0f00be03901f19011b0f00be03702519011b0f00be03402819011b0f00be03402519011b0f00be03401f19011b0f00be033028 else 0x19011b0f00be05701f19011b0f00be05701319011b0f00be05701119011b0f00be04d03419011b0f00be04901319011b0f00be04603419011b0f00be04103719011b0f00be041034))) else (if block < 16 then (if block < 15 then 0x19011b0f00be05f04119011b0f00be05f03f19011b0f00be05e04119011b0f00be05d01c19011b0f00be05c01c19011b0f00be05704119011b0f00be05703419011b0f00be057025 else 0x19011b0f00be06b00b19011b0f00be06a00e19011b0f00be06901319011b0f00be06803719011b0f00be06802819011b0f00be06801319011b0f00be06800b19011b0f00be061034) else (if block < 17 then 0x19011b0f00be07200119011b0f00be06e04119011b0f00be06e00519011b0f00be06d01319011b0f00be06c01319011b0f00be06c00b19011b0f00be06c00819011b0f00be06b013 else (if block < 18 then 0x19011b0f00be07200919011b0f00be07200819011b0f00be07200719011b0f00be07200619011b0f00be07200519011b0f00be07200419011b0f00be07200319011b0f00be072002 else 0x19011b0f00be07201119011b0f00be07201019011b0f00be07200f19011b0f00be07200e19011b0f00be07200d19011b0f00be07200c19011b0f00be07200b19011b0f00be07200a))))) else (if block < 28 then (if block < 23 then (if block < 21 then (if block < 20 then 0x19011b0f00be07201919011b0f00be07201819011b0f00be07201719011b0f00be07201619011b0f00be07201519011b0f00be07201419011b0f00be07201319011b0f00be072012 else 0x19011b0f00be07202219011b0f00be07202119011b0f00be07202019011b0f00be07201f19011b0f00be07201e19011b0f00be07201d19011b0f00be07201c19011b0f00be07201a) else (if block < 22 then 0x19011b0f00be07202e19011b0f00be07202d19011b0f00be07202b19011b0f00be07202819011b0f00be07202719011b0f00be07202619011b0f00be07202519011b0f00be072024 else 0x19011b0f00be07203719011b0f00be07203619011b0f00be07203519011b0f00be07203419011b0f00be07203219011b0f00be07203119011b0f00be07203019011b0f00be07202f)) else (if block < 25 then (if block < 24 then 0x19011b0f00be07204019011b0f00be07203f19011b0f00be07203e19011b0f00be07203d19011b0f00be07203c19011b0f00be07203b19011b0f00be07203a19011b0f00be072038 else 0x19011b0f00be07204b19011b0f00be07204a19011b0f00be07204619011b0f00be07204519011b0f00be07204419011b0f00be07204319011b0f00be07204219011b0f00be072041) else (if block < 26 then 0x19011b0f00be07206019011b0f00be07205a19011b0f00be07205719011b0f00be07205419011b0f00be07205119011b0f00be07204e19011b0f00be07204d19011b0f00be07204c else (if block < 27 then 0x19011b0f00be07507219011b0f00be07407219011b0f00be07307219011b0f00be07206f19011b0f00be07206619011b0f00be07206319011b0f00be07206219011b0f00be072061 else 0x19011b0f00be07e07219011b0f00be07d07219011b0f00be07c07219011b0f00be07b07219011b0f00be07907219011b0f00be07807219011b0f00be07707219011b0f00be076072)))) else (if block < 33 then (if block < 30 then (if block < 29 then 0x19011b0f00be08507219011b0f00be08407219011b0f00be08307219011b0f00be08207219011b0f00be08107219011b0f00be08104119011b0f00be08103419011b0f00be080072 else 0x19011b0f00be08d02519011b0f00be08c07219011b0f00be08b07219011b0f00be08a07219011b0f00be08907219011b0f00be08903419011b0f00be08707219011b0f00be086072) else (if block < 31 then 0x19011b0f00be09207219011b0f00be09107219011b0f00be09007219011b0f00be08f07219011b0f00be08e07219011b0f00be08d07219011b0f00be08d04119011b0f00be08d034 else (if block < 32 then 0x19011b0f00be09a07219011b0f00be09907219011b0f00be09807219011b0f00be09803419011b0f00be09707219011b0f00be09607219011b0f00be09507219011b0f00be093072 else 0x19011b0f00be0a303419011b0f00be0a207219011b0f00be0a107219011b0f00be0a007219011b0f00be0a003419011b0f00be09d07219011b0f00be09c07219011b0f00be09b072))) else (if block < 35 then (if block < 34 then 0x19011b0f00be0af07219011b0f00be0ae07219011b0f00be0a707219011b0f00be0a607219011b0f00be0a507219011b0f00be0a407219011b0f00be0a307219011b0f00be0a3041 else 0x19011b0f00c308907219011b0f00c307202819011b0f00c307201319011b0f00c307200819011b0f00c20be03419011b0f00c007201319011b0f00be0b407219011b0f00be0b3072) else (if block < 36 then 0x19011b0f00c70be03419011b0f00c707201319011b0f00c707200e19011b0f00c607203b19011b0f00c507201319011b0f00c507200b19011b0f00c30be03419011b0f00c309f072 else (if block < 37 then 0x19011b0f00ce02501319011b0f00ce01300e19011b0f00ce01300b19011b0f00ce01300819011b0f00ce01300519011b0f00c90be07219011b0f00c907201319011b0f00c80be057 else 0x19011b0f00ce07a01319011b0f00ce07202819011b0f00ce07201319011b0f00ce07200b19011b0f00ce06801319011b0f00ce04101319011b0f00ce03401319011b0f00ce03400b)))))) else (if block < 57 then (if block < 47 then (if block < 42 then (if block < 40 then (if block < 39 then 0x19011b0f00ce0be03419011b0f00ce0be02819011b0f00ce0be01c19011b0f00ce0a001319011b0f00ce09501319011b0f00ce09403419011b0f00ce08c07219011b0f00ce089013 else 0x19011b0f00d30ce01319011b0f00d20be07219011b0f00ce0c901319011b0f00ce0be07219011b0f00ce0be06119011b0f00ce0be05719011b0f00ce0be04619011b0f00ce0be037) else (if block < 41 then 0x19011b0f00dc0be07219011b0f00db0be07219011b0f00da0ce01319011b0f00d90be07219011b0f00d807201619011b0f00d807201319011b0f00d60be07219011b0f00d50be072 else 0x19011b0f00e70ce01319011b0f00e60ce01319011b0f00e30be07219011b0f00e207201319011b0f00e10be07219011b0f00e00be07219011b0f00de0ce01319011b0f00dd0be072)) else (if block < 44 then (if block < 43 then 0x19011b0f70be07204119011b0f70be07201f19011b0f50be07204119011b0f50be07201f19011b0f30f00ce01319011b0f30be07200519011b0f00ed0ce01319011b0f00ea0be028 else 0x19011b0ff0f00be02b19011b0fe0f00be04119011b0fe0f00be02519011b0fc0be07204119011b0fa0f00ce01319011b0fa0f00be03719011b0fa0be01b01319011b0f80be072041) else (if block < 45 then 0x19011b1010f00be05719011b1010f00be04119011b1000f00ce01319011b1000f00be07219011b1000f00be03419011b1000f00be01c19011b0ff0f00be05719011b0ff0f00be04a else (if block < 46 then 0x1901200f00be07200819011e0f00be07201319011e0f00be07200519011b1160f00be04119011b10b0be07205719011b10b0be07204119011b1040f00be05119011b1020f00be057 else 0x19012c0f00be07200819012c0f00be03402519012c0f00ba0720251901280f00be0720251901230f00be0720411901230f00be07200e1901200f00be0720251901200f00be072013)))) else (if block < 52 then (if block < 49 then (if block < 48 then 0x19012c0f70be07202519012c0f00ce0be07219012c0f00be07204119012c0f00be07203419012c0f00be07202e19012c0f00be07202519012c0f00be07201f19012c0f00be072013 else 0x1901390f00be03402e1901370f00be0720411901370f00be07203b19013311b0f00be0411901330f00be0720411901310f00be0720411901310f00be07202e1901310f00be041034) else (if block < 50 then 0x19013911b0f00be05719013911b0f00be01c1901391140f00be0411901390f00be0a00721901390f00be07204d1901390f00be0720411901390f00be07202e1901390f00be041034 else (if block < 51 then 0x19013e0f00ce0be07219013e0f00be08907219013d0f00be08d07219013d0f00be07204119013d0f00be07203419013d0f00be0720251901391330f00be07219013912c0f00be072 else 0x1901450f00be07203f1901450f00be0720131901440f00be0a007219014312c0f00be07219014212c0f00be07219014211b0f00be05719014111b0f00be0411901400f00be072041))) else (if block < 54 then (if block < 53 then 0x1901501230f00be07219015011b0f00ce01319015011b0f00be0511901500f00be0a00721901500d00be07201319014f11b0f00be03b19014e0f00ce0be0721901450f00ce0be072 else 0x19015711b0f00be07219015611b0f00be07219015511b0f00be07219015411b0f00be07219015311b0f00be07219015211b0f00be07219015111b0f00be0721901501370f00be072) else (if block < 55 then 0x19015d11b0f00ce01319015d11b0f00be07219015d11b0f00be05719015d0f00be0a007219015c12c0f00be07219015c11b0f00be03419015b11b0f00be07219015811b0f00be072 else (if block < 56 then 0x19016411b0f00be07219016311b0f00be07219016211b0f00be07219016111b0f00be07219016011b0f00be07219015f11b0f00be07219015e11b0f00be07219015d12c0f00be072 else 0x19016811b0f00be07219016811b0f00be04119016811b0f00be02519016811b0f00be01f19016711b0f00be07219016611b0f00be0721901651390f00be07219016511b0f00be072))))) else (if block < 66 then (if block < 61 then (if block < 59 then (if block < 58 then 0x19017111b0f00be07219017011b0f00be07219016f11b0f00be07219016f0f00ce0be07219016e0f00be07204119016c11b0f00be07219016b11b0f00be07219016a11b0f00be072 else 0x19017e11b0f00be07219017d11b0f00be07219017c11b0f00be07219017b11b0f00be07219017711b0f00be04119017612c0f00be0721901761280f00be07219017611b0f00be057) else (if block < 60 then 0x19018611b0f00be03419018611b0f00be01c19018411b0f00be07219018111b0f00ce01319018111b0f00be05a19018011b0f00ce01319018011b0f00be03719017f11b0f00be072 else 0x19311b0f00be07200519018c11b0f00ce01319018911b0f00be04119018811b0f00be05719018711b0f00be03419018612c0f00be07219018611b0f00be05719018611b0f00be037)) else (if block < 63 then (if block < 62 then 0x19815d11b0f00be07219811b0f00be07203419811b0f00be07202519811b0f00be07200b19811b0f00be07200819719011b0f00be07219319011b0f00be07219311b0f00be072013 else 0x19d19011b0f00be02519d11b0f00be07203419d11b0f00be07202519b1901390f00be07219b19011b0f00be04119a19011b0f00be07219819011b0f00ce01319819011b0f00be072) else (if block < 64 then 0x1a011b0f00be07202e1a011b0f00be0720251a011b0f00be07201f1a011b0f00be04103419f19011b0f00be07219e19011b0f00be07219d19011b0f00be07219d19011b0f00be034 else (if block < 65 then 0x1a311b0f00be0340251a311b0f00ba0720251a219011b0f00be0721a119011b0f00be0721a01901390f00be0721a019011b0f00be0721a015d11b0f00be0721a011b0f00be072034 else 0x1a316211b0f00be0721a312c0f00be0720251a311b0f00ce0be0341a311b0f00be0950721a311b0f00be0890721a311b0f00be0720341a311b0f00be0720251a311b0f00be041034)))) else (if block < 71 then (if block < 68 then (if block < 67 then 0x1a319011b0f00be03b1a319011b0f00be0281a319011b0f00be0251a319011b0f00be01f1a319011b0f00ba0251a318611b0f00be0341a318611b0f00be0251a317c11b0f00be072 else 0x1a319012c0f00be0251a319011b0f00ce0131a319011b0f00be0721a319011b0f00be0611a319011b0f00be0571a319011b0f00be04d1a319011b0f00be0461a319011b0f00be041) else (if block < 69 then 0x1ab19011b0f00be0341aa19011b0f00be0721a919011b0f00be0721a719011b0f00be0721a319d11b0f00be0721a319016f0f00be0721a31901390f00be0411a319012c0f00be072 else (if block < 70 then 0x1ad19011b0f00be02b1ad19011b0f00a30721ad19011b0f00a00721ad19011b0f008d0721ad19011b0f00890721ad11b0f00ce0950721ad11b0f00ce0890721ac19011b0f00be034 else 0x1ae19011b0f00ce0131ae19011b0f00be0721ae19011b0f00be0281ae11b0f00be0950721ae11b0f00be0890721ad19012c0f00be0721ad19011b0f00ce0281ad19011b0f00be057))) else (if block < 73 then (if block < 72 then 0x1b815d11b0f00be0721b519011b0f00be0721b419011b0f00be02b1b319811b0f00be0721b31901731500be0721b319011b0f00ce0131b219011b0f00720131ae19016f0f00be072 else 0x1bf19011b0f00be0411be1901390f00be0721bd19011b0f00be0411bd19011b0f00be02e1bb19015d0f00be0721bb1901530f00be0721bb1901390f00be0721b819015d0f00be072) else (if block < 74 then 0x1c01901440f00be0721c01901390f00be0721c01901390f00be0341c01901370f00be0721c01901310f00be0721c019012c0f00be0721c01901230f00be0721c019011b0f00be057 else (if block < 75 then 0x1c01b31901500be0721c01a011b0f00be0721c01901680f00be0721c01901650f00be0721c01901630f00be0721c01901620f00be0721c019015d0f00be0721c01901530f00be072 else 0x1c11901650f00be0721c01b81900f00be072)))))))
private def f5Key (i : Nat) : Nat := readPacked f5KeyBlocks 18 i
private def f5CutsBlocks (block : Nat) : Nat :=
  (if block < 38 then (if block < 19 then (if block < 9 then (if block < 4 then (if block < 2 then (if block < 1 then 0x890004110df8010890004110df0010810004350dd00108108051509f0010880004011df4000880004011dfc090810004110df0000890004110df8 else 0x890004101f6c000890004114df00000901041007f8000090104100fb80020181041007b9002000104382fb8000890004110df8000890014010df8) else (if block < 3 then 0x8008500041137980008900040107fc8100002044005f80008100441107db0008100040127de8108100441507d00008500042107dc000850004310dd8 else 0xaa000421a9d02000824040149f0200020004010dd80000820040148f00000900041651b4000890004101f6c000890004110df880000200c0148f0)) else (if block < 6 then (if block < 5 then 0x442425f8000000045040df80000080450025f8000820004012df8000008004211dc80000c80060307ba080000005010dd80000400062307b8 else 0x600400521de0000004000165d20018104042123b2010800000006df0080000004051dba0040400412121de0000000440425f8000000004010dd8) else (if block < 7 then 0x8900004151b40008020004151b50008100002103b5000a98004011b200000800040117b8000008004050dd80008580042503b00000400000509fe else (if block < 8 then 0x108900000111b4000870004010bb0040850000415096000800000414cf80008000000419f60008802001111b40008900000110b40008800000130f4 else 0x480004101fb0000280004011798000a500042103900000020240117b000099000c011b200001800005112b00008902000111b40008900004151b4)))) else (if block < 14 then (if block < 11 then (if block < 10 then 0x800010001111b40808100004151b40810110200159a6080001044010df000008401c0016a8000280004011798000a500042103900020000440125da else 0x20080440105da0028180040123920020000450005d80008440045154300028900040100780000401000041a60000000043131f0000858000415194) else (if block < 12 then 0x8400442013d40208000440109f2000000044010dfa0008580004151940028180040123920020000442105da0008580004151940020480010141de else (if block < 13 then 0x108800004111f4001810805150bb0001810004012b920000400400109fe080000004041faa000000044040dd8011000044000dd00000800041309a0 else 0x10000044050df00100800040117b00100000042517b0000800000444dfa00088000c4056b0090000000151db20108900004103b4011800000444df0))) else (if block < 16 then (if block < 15 then 0x8900004151b40008900004151b4000c90000514530000080014010bf40100000040035b80108900004111b4091000000051db40100400400509de else 0x20401443003800008101003028e00008000043033340008801051119b00000801041313a00000001043021a00000001043401a0080000000055dba) else (if block < 17 then 0x8900040103b0000c90110514560000890114011b20000880004505ab0000040004251f90002000004250798002850004250390000040144311380 else (if block < 18 then 0x850004310bb40008500042103b00008500042103b00020800041147b4000890004011bb0000890004011bb0000890004011bb00008900040103b0 else 0x800040117b80000900041155b000009000c0155b00008940000109f40008900040103b80020400042107b80020000042107ba000810004010df8))))) else (if block < 28 then (if block < 23 then (if block < 21 then (if block < 20 then 0x8900000119b40000800000151f40000000000171f60000800040157b00008100040123b20000800000159f40000800040117b80000800040117b8 else 0x800040157b00008940004141f4000810004012bb2000810004012bb2000850004210bb00000900000159b40000800000151f40000000001105fa) else (if block < 22 then 0x8100000129b60008500043107b00000800000151f40000800040157b00000900040151b40008100401105fe000000044010dfa0000400400109fe else 0x800040140f40000800040140f40000400000559f60000400000559f6000000000015ff80000800001115b80008900000119b40000000001135ba)) else (if block < 25 then (if block < 24 then 0x890000110df40008900004151b4000890000110fb00000800040157b00008940004141f4000890004010bb8040890004010bb00000800000155b0 else 0x890004110fb00000800000155b00000800000155b00000800000155b00000800000155b00008900004151b40008900004151b40008900004151b4) else (if block < 26 then 0x8000004165da0000800001111bc0000800001111bc04000000001559a0000800040115b80000800000155b00008900004151b40008900004151b4 else (if block < 27 then 0x900000151b40000c00400109fc0000000040105fa0000000040105fa0000900000151b40000000000145fa0000000000145fa0000000000145fa else 0x8400000144f8000000004010ddb000810044114393000010000116c680008800040015b80008900001103b00008800040005f8000000004010df8)))) else (if block < 33 then (if block < 30 then (if block < 29 then 0x800850004030bf0800850004012bf00000800000007fc000010004310c780008800040005f8000890000500bb8000840004040df80000500040107e8 else 0x890044010bb00008001063113d10008900004151b40000900000159b4000080006030ff8000080006061d980000800001151b40008900004151b4) else (if block < 31 then 0x8900001103b0000000004010df88008100001121f00008800040115b80008100042105930000800001151b40008900004151b4000080002055dbc else (if block < 32 then 0x800000007fc000000004210dd90000800000007fc0000800040407f80000000002107dd0008800001142f8000000004010df8000840004201598 else 0x18800040015b80008800040114b80000900040113a40008900001103b0091800000151db00000800000155b00008902000143b4000890004010bf8))) else (if block < 35 then (if block < 34 then 0x800040117b80000800040117b80008900000011bc0008900001103b80008800040115b80008900040104b80008900000011bc0008900004059b4 else 0x800060307f80000800040117b8000080004010fb80048900040103b0802010100074394000090004010fa80000800040017b80000800000117b8) else (if block < 36 then 0x10090000150fb0000090000110fa80009800001103a80008900040103b8000080004010fa8002088004010da8000080004150fb80009900041103b0 else (if block < 37 then 0x80144000dba0001900043805b80020880042005b80040801042005b8000090004180bb00000801043153b40000001000073b6010080004251790 else 0x10090004280fb00000800040107aa0000800040107a80020880040105a80000801043007b8000090000180bf00020800040107ba000088004050788)))))) else (if block < 57 then (if block < 47 then (if block < 42 then (if block < 40 then (if block < 39 then 0x20800040507b8000080004011db80000800040117b8000090200180fb8002080005000fb80020880050517980000181040105d9000080104020fb8 else 0x8000100300fb9800080004001df80000800043005a80000800040117b8000080010011db8000080004251798000080000111db80000800040117b8) else (if block < 41 then 0x4000df9000000004010df8000210104200fb90000100002117bd008000000111bb9008000000111bb90000100002151b5020800082110ff9 else 0x80004180bb4000080800180fa80000900000117bc000090000111ba80008900000011bc0008900001103b000009010c300bb8000000004001df9)) else (if block < 44 then (if block < 43 then 0x8500006151940000000402121de000850000615194000810004212392000090104102bb80000000001113bd000094004180bb80008800100151f4 else 0x20080004010df80008900004151b4020810004010bb20048100006151950008c01001003ec0008408050101f80008008003011f90008900004151b4) else (if block < 45 then 0x8000104000151b48008100004171b4000080100100fa9000090000001dfd0020108010411bd0000800000015fd050010004350990010000004212df0 else (if block < 46 then 0x85000421039000089000810132c000890004001b200100900000011b40000900000151b40008900004151b4018800c040509f0000800004350390 else 0x8100040123920100000440405d80000000440125da0000000442105da800810000404de0800810000000ce0000000044210dda000040004211798)))) else (if block < 52 then (if block < 49 then (if block < 48 then 0x440105da00008000401379a0008104004171960000000040525da0008100004171960000000440125da00081040401239200000000401379a else 0x4424d28008000085151b480081000c0103380008100007160b00008000004045f2000820000406dd2000820000002cd2000000000442dd2) else (if block < 50 then 0x108000002515d60108000040125f20008000000546f68008010000115b80000000004004f20000000004004f20000000004024f2000800000440df2 else (if block < 51 then 0xc0004013798000080006032798004010000215195000850000615194800050000255994080040004230f980008000004045f20008000000175d6 else 0x8900004151b4000080000111bb88008012000114b0800010004112792800010004112792000010004350f900008900004151b48008002081151b4))) else (if block < 54 then (if block < 53 then 0x80081000c100964000090104100bb00008100051509f00108910041102b800008000c0156b0002c900001103b00008800001113b80008800001113b8 else 0x8900101009b00008900041109f0000040004000ffa000800004012dfa000800004212df8040090000014df8000890004010ff880081000c110170) else (if block < 55 then 0x20104002fb8000820004012df8010800004840df00101610000127b80008000040525fa0111000000445f2000820004012df8000010004017096 else (if block < 56 then 0x90000110f700000d0000916998000040004800ff8000060004000ff8000080004101be00008900101009e0000820004012df80008204040525d8 else 0x500002151940008900004151b4000890044010bb0000890044010bb0000090004010f340000900000159b4000840004c045f00008900101009b0))))) else (if block < 66 then (if block < 61 then (if block < 59 then (if block < 58 then 0x890004011bb80008900004151b40008900001103b00000800040117b80009900044150b40000900000151b4000080000105bf0400890004000de8 else 0x90000005bb4000000004010df8000000004010df8000000004010df80008900004151b40000000200325de0002000012125dc010200004250dd0) else (if block < 60 then 0x40005fa0200000040505f8000000004010df8000000104200faa010008004210df0000080105200fa80000800050107f80000900000151b4 else 0x890004001b20000008104200fb80008100007068b0011000004050df00020000042405980000000040525da000000004050dfa0000000040505fa)) else (if block < 63 then (if block < 62 then 0x4301fc80040000400459e6000000044301be0004000044101bc00040000000351a4000810004300cc8000810000100d6c00089000410132c else 0x20810044070b920000100400459b60000100400551b60208000000165f8010810000156cd00000000402179fc006000004300fb8000000004301fe8) else (if block < 64 then 0x8300400038960008100003268b8000810000b209b00010100001402b2000010004310c58000810000106cb8000000040055dfe000010041055996 else (if block < 65 then 0x100000559b40020180000171b4000000000005fde000000000307bb80008000044065f8000810000106cd8000810000a009be0008300000459b6 else 0x100402179b60000100000171b48020080040705b80800800402149fc0000100402179b60000100400451940000100002179b40018100000431b6)))) else (if block < 71 then (if block < 68 then (if block < 67 then 0x128100043503b00200000000359e6020810044030bb2000810044072bb0022818044030392012000040015d96020810044272bb20000100402179b6 else 0x308100440323920020000002179a60000000402159fe0000100402179b60100000402559f40000000402159fe0000000000175b60008000004575b4) else (if block < 69 then 0x400010101fc0008400003159bc0008300003129b80008400003119bc0000100400459b60000000402159fe010800000046ef00000000400175de else (if block < 70 then 0x4000004210ff80008590000111f60000580001107b00000180020155f00008900060107f80020000060505b90000480040107fb0008000051503b0 else 0x2080004220fa8000080000311bb8020080004131ba00800800813189b80200d00842193b00000000461127da0020c00041003f2014000004350bd2))) else (if block < 73 then (if block < 72 then 0x830400112df00008900040103b10208800040101f000c200044201f60000890000212550008010104200fb80000800040117b8000080000311bb8 else 0x10000000510df02008400000105f80008900004059b40200000005405f80000a20042129d80000024042129d00008020002121de000020400012dd8) else (if block < 74 then 0x1014100001a7b82008000000525f82108000000525d2200810008152578000820400002dd82008900000121de000810400002de80108904001509b0 else (if block < 75 then 0xa20041128540008304400028bc0000800000171f4000810400506cf80100400008125d00100000008124d0000020400010cd00000a24001128d0 else 0x890004c04bb020083040011a998)))))))
private def f5Cuts (i : Nat) : Nat := readPacked f5CutsBlocks 15 i
private def f5MovesBlocks (block : Nat) : Nat × Nat :=
  (if block < 38 then (if block < 19 then (if block < 9 then (if block < 4 then (if block < 2 then (if block < 1 then (0x0, 0x0) else (0x3e03e036027018008000000000, 0x12331fc1ae11dd1189209c1ae11dd118b10a011dd11b6118f10a4118b10b61)) else (if block < 3 then (0x4503502d026018010008000000, 0x162220091621200a1501202aa0d18a4c113811e241ce112611fea1fea1cc111611faa) else (0x43040038038010010010010000, 0x9211cd312731b710af1186118411d811d611da11de21da21de1186120810b710a11))) else (if block < 6 then (if block < 5 then (0x1200f00f00c00a00a007003000, 0x9217aa819211d21921) else (0x2501a016013013013010004000, 0x92100e700e91c2192192112c100c100c31c41)) else (if block < 7 then (0x1e01e01e01e01200f00b000000, 0x1aa1007301411211b4192101010107) else (if block < 8 then (0x2802801401000c008008004000, 0x110104380ef604360ef814c1142114a114811401) else (0x2f02702401100e004000000000, 0x146702523015510d8b0449058a04092a1731d130fc110a1))))) else (if block < 14 then (if block < 11 then (if block < 10 then (0x3f03f03f03f02802502200f000, 0x59615e205240da2070404813413215710c31102705ca05c928a0f0a0f300f32) else (0x4f03c02d01d01600a003000000, 0x4100f2a040a0f3012c9f2a050a0eb0112912211227126907aa25217d017ca17d01529be112c9a01)) else (if block < 12 then (0x5804d03d026026017000000000, 0x3820963062112410d010d0306215d616e4054c0c4407aa12c9e7002d00ed011895160f4a042c0e6a07aa12c9) else (if block < 13 then (0x5c059051042032027017007000, 0x6a1150907019ad11cd11cf09211281128709a109219e112690921126112671269092112611167116907a19e10921) else (0x3101d016013010009006003000, 0x12a105a30ce105a10ce34e208014c29213c206a18018017a1)))) else (if block < 16 then (if block < 15 then (0x3503203202f028018018018000, 0x881921d63092114e10d610d63092112a105830d4105810d430921) else (0x3402d02601b01801100a003000, 0xae1092198f0921b6109890921921be10921b610921ae107a9881)) else (if block < 17 then (0x5904203f03302c02101a007000, 0x1611a6108d308c508c208c18c11bcd094d0921b610921b611be90921ae11be95cf0cc905c90ccf0921b610921) else (if block < 18 then (0x8807806104d03a02c022016000, 0x1aa108771081102789710210891102707aa07a9102108b110070810080fac100511b210fc10fc7931aa108d30fc1b31a810fc11aa108f30fa19309130f810891088e088d) else (0x1a01701401101100a003000000, 0xb218978d36aa06a9b010093ae1)))))) else (if block < 28 then (if block < 23 then (if block < 21 then (if block < 20 then (0x2f02f02f02f02800d006003000, 0xba1102985610e107ac102707aa1029070db810fc9b61b41) else (0x4603f03b024010000000000000, 0xbc11189118989712c107f211a707aa118912c1081211870810118911811187082a1149)) else (if block < 22 then (0x5b05b05005004904202e017000, 0x6ca14490629be112c97b612c91aa1079613e112c712c97b612c107ac12c707aa12c981812c1081212c707ca1209) else (0x2002002000000000000000000, 0x93))) else (if block < 25 then (if block < 24 then (0x3002902901e01701300c000000, 0x6ac06aa81206901549c01152915296aa1529152115271529) else (0x15006006006006006003000000, 0x7b607ac066a15698978d3)) else (if block < 26 then (0x9006006006006006006003000, 0x6b67b6818) else (if block < 27 then (0x1b01b000000000000000000000, 0x7761581071112c7070e12c9102a) else (0x12012012007000000000000000, 0xde112c712c9dc10dc8))))) else (if block < 33 then (if block < 30 then (if block < 29 then (0x2b014000000000000000000000, 0x7b61641073215c712c9118a1641075115a71189118a) else (0x5203a03602f02b014004004000, 0x15f6172415ec172e12aa175112ca7b512ca12ca71716410711164712c912ca16211627126912ca118a)) else (if block < 31 then (0xf00f00f00f008000000000000, 0x622038116470361) else (if block < 32 then (0x3003003003003000000000000, 0x7a9) else (0xc00c00c00c00c00c00c008000, 0x152a1529152a)))) else (if block < 35 then (if block < 34 then (0x1f01800d00d00a003000000000, 0x80204e17a204a107a17176a203c13a1) else (0x4102902602300b007004004000, 0x16d7176316d1176d12691751be1b6116f7132916f1132f110912a91269b611801)) else (if block < 36 then (0x1c01c01901500e007000000000, 0xb6114696aa14e9b611409ae11429) else (if block < 37 then (0x5e04704403c02500e006003000, 0x30812e1030212e70ae10be1a271b610a613271041032110470a810ae1e2501271ac103470fe10aa718b10a01b614c2) else (0x1f01c018014010010010008000, 0xe411409148914c91c090ae11c0914a9))))))) else (if block < 57 then (if block < 47 then (if block < 42 then (if block < 40 then (if block < 39 then (0x3603303002d02d02101e01b000, 0xae1b61b611d9118710ae1ae1ae12e7166102e116671d710ae11851) else (0x2600f00f00f00c009006003000, 0x2a7170104a70c610b270de5b61b41b21b61b61)) else (if block < 41 then (0x20020020020019016013013000, 0x6250c61c81c616f3178116471649164a) else (0x1c01c01100a007007007000000, 0x26717e10e056a50ca1ca13a70ca1))) else (if block < 44 then (if block < 43 then (0x3a03a02602601200f000000000, 0x13a104580f50136d128d134108120ed011ed11cde25e251b0710c710a7) else (0x15012012003003003000000000, 0x2041ca0224018a018cb03)) else (if block < 45 then (0x1701701701001000d006003000, 0xe4118d1224e4416aa2a4264) else (if block < 46 then (0x5103a02f018014014014000000, 0x10108970c3110610cca0cc9fe1095110c71411ae108d30951094e094d14d616c116c703e10e811652) else (0x8d07706305003502e02300c000, 0xe311230c5113010f2a0d49122313811221138312c14100f0a0f6a13a312217b612c10eec13470eaa1369116192109909210990098f7b612c10d8c13070cca1329104101011b81))))) else (if block < 52 then (if block < 49 then (if block < 48 then (0x6404e04a04203e03a02300c000, 0xc10f360f2c0f6a13c1138112e11c8109211cc11c817b60f2c13a10f2a13a312619210e7213410e70134309ad12e100e31ba1) else (0x2b01f01c01100d00a007000000, 0x1ca112610aed92192117ca0d6918a4a0d92192109ed)) else (if block < 50 then (0x2f02c02902501e017010008000, 0xaedacd18a49210b6d7b60aed9210b6d12c10bed1ca10aed) else (if block < 51 then (0x4003c02102101d01d006003000, 0x16617170e9116811622176316211764118447016410dac16010d4a1723b6dbed) else (0x29029025022017007004004000, 0x1701921c8e01900d2710210bae01900d0730e1522)))) else (if block < 54 then (if block < 53 then (0x4904203603302b01f01700b000, 0xfc10b91182118110ac12f115250c1118210b510dc916b217b217a714e517e11c712451701) else (0x1f01f01b01401101101100b000, 0x1e117b607ac8122100019210b710d69)) else (if block < 55 then (0x1800c00c00c008004000000000, 0x1db10b071d5119811f4a1e4a) else (if block < 56 then (0x1c01c01801501200e00e00b000, 0x19c47b68181d5189792109ad1f4a) else (0x2a02a02a01a00a00a007000000, 0x1e4a1f4a1f901f921e6a1f4a1f701f727a19210b6d)))))) else (if block < 66 then (if block < 61 then (if block < 59 then (if block < 58 then (0x1b00f00b00b007003003003000, 0x1981190705e5198119a11981717) else (0x10010010010010010008000000, 0x12831f8a11c31f6a)) else (if block < 60 then (0x1401000c00c008008004000000, 0x1eca196a19d119311e72) else (0x2a01401000c00c008004004000, 0x931d131ae11bd11bce1bcd1dd119ca1f0a1fea1f0a))) else (if block < 63 then (if block < 62 then (0x4003c03402802000c00c00c000, 0x1db11c0909211ba11ba71bea1b6109211b411b811b871bea1be91ac11bd11b07) else (0x4602e02e01600f00b008004000, 0x1eb61eea1eac1ef01eaa1ef21e961c611e8c1c671e8a1c69bed1c011dc46211b611dd1)) else (if block < 64 then (0x1301000c004000000000000000, 0x9211c811c211c811ca1) else (if block < 65 then (0x1f01300f00f00f008008008000, 0x1cc11cc71cc91e8aaed1ca11ca10921) else (0x1a01a00a00a007007004000000, 0x1c611ce11ce31cc19219211c41))))) else (if block < 71 then (if block < 68 then (if block < 67 then (0x3c034030020010000000000000, 0x197220321ff21eca1fea1ff01ff21f161fea1fb01fb21eaa1fca1fd01ff2) else (0x14000000000000000000000000, 0x1eea1fcc1e241fca1e26)) else (if block < 69 then (0x2002001c018008008008004000, 0x19811981194106130625062219ca1cc1) else (if block < 70 then (0x1c014014014014000000000000, 0x1a2101e61e512009200f20511ff1) else (0x36022012007004000000000000, 0x19a1020719a70201207119810633198706251e701e11f2a9211d21)))) else (if block < 73 then (if block < 72 then (0x4e04e03a02601e01b00f00b000, 0x1a01065319871989198a19e101a11a211a23198a1aa11df1bf71e0103611df11e016331a4119e5) else (0x1901901201200e00b008000000, 0x9210b6d1f3692192111810bcd)) else (if block < 74 then (0x2b02701f01701300c00c000000, 0x164112c10bed12610aed118192109ed1021096e096d) else (if block < 75 then (0x2001000d00d00a00a007004000, 0x1dc11fe71fe120419219217b692112c5) else (0xb000000, 0x9211a2b1a28))))))))
private def f5Moves (i : Nat) : Nat := readVariable f5MovesBlocks 3 i
def level5 : IndexedLayer := ⟨602, fun i => unpackKey wordDictionary 8 (f5Key i), fun i => readCuts cutDictionary (f5Cuts i), f5Moves⟩

private def f6KeyBlocks (block : Nat) : Nat :=
  (if block < 10 then (if block < 5 then (if block < 2 then (if block < 1 then 0x19011b0f00be03402500019011b0f00ba0720250001901140f00be07204100018611b0f00be07203400018611b0f00be07202500000019012c0f00be07200000019011b0f00ce01300000019011b0f00be057 else 0x19011b0f00be07201c00019011b0f00be07201300019011b0f00be07200e00019011b0f00be07200b00019011b0f00be07200800019011b0f00be07200500019011b0f00be06801300019011b0f00be041034) else (if block < 3 then 0x19011b0f00be07204100019011b0f00be07203b00019011b0f00be07203700019011b0f00be07203400019011b0f00be07202e00019011b0f00be07202800019011b0f00be07202500019011b0f00be07201f else (if block < 4 then 0x19011b0f00be09507200019011b0f00be08d07200019011b0f00be08907200019011b0f00be08107200019011b0f00be07206100019011b0f00be07205700019011b0f00be07204d00019011b0f00be072046 else 0x19012c0f00be07202500019011b1000f00be07200019011b0f00ce0be07200019011b0f00ce0be03400019011b0f00ce07201300019011b0f00be0a307200019011b0f00be0a007200019011b0f00be098072))) else (if block < 7 then (if block < 6 then 0x19018611b0f00be03400019017c11b0f00be07200019016811b0f00be07200019016511b0f00be07200019016211b0f00be07200019015d11b0f00be07200019015311b0f00be0720001901390f00be072041 else 0x1ae19011b0f00be0720001a319011b0f00be0720001a319011b0f00be0410001a319011b0f00be0250001a311b0f00be0720340001a311b0f00be0720250001a019011b0f00be07200019819011b0f00be072) else (if block < 8 then 0x19011b0f00be07202500819011b0f00be07201b01319011b0f00be07201300e19011b0f00be07201300b19011b0f00be07201300819011b0f00be0720130050001c019015d0f00be0720001c01901390f00be072 else (if block < 9 then 0x19011b0f00be07204101319011b0f00be07204100e19011b0f00be07203402e19011b0f00be07203402519011b0f00be07203401319011b0f00be07203400b19011b0f00be07202501f19011b0f00be072025013 else 0x19011b0f00be08807202519011b0f00be07206801319011b0f00be07205d04119011b0f00be07204103b19011b0f00be07204103419011b0f00be07204102e19011b0f00be07204102519011b0f00be07204101f)))) else (if block < 15 then (if block < 12 then (if block < 11 then 0x19011b0f00be0b607203419011b0f00be0b607202519011b0f00be0b107204119011b0f00be09e07204119011b0f00be09e07203419011b0f00be09e07202519011b0f00be09407203419011b0f00be094072025 else 0x19011b0f00ce0be07201319011b0f00c70be07204119011b0f00c50be07203419011b0f00c30be07202519011b0f00be0ba07202519011b0f00be0b907203419011b0f00be0b707204119011b0f00be0b6072041) else (if block < 13 then 0x19011b0f00d30be07201319011b0f00d00be07201319011b0f00ce0be0a007219011b0f00ce0be09507219011b0f00ce0be08907219011b0f00ce0be07204119011b0f00ce0be07203419011b0f00ce0be072025 else (if block < 14 then 0x19011b0ff0f00be07201c19011b0fa0f00ce0be07219011b0fa0f00be07201319011b0f30f00be07201319011b0f00ed0be07201319011b0f00e70be07201319011b0f00de0be07201319011b0f00da0be072013 else 0x19015011b0f00be07201319014211b0f00be07204119013911b0f00be07204119011b1140f00be07204119011b1000f00ce0be07219011b0ff0f00be07204119011b0ff0f00be07203419011b0ff0f00be072025))) else (if block < 18 then (if block < 16 then 0x19015d11b0f00ce0be07219015d11b0f00be07204119015d11b0f00be07203419015d11b0f00be07202519015d11b0f00be07201f19015d11b0f00be07201319015011b0f00ce0be07219015011b0f00be07203b else (if block < 17 then 0x19018111b0f00ce0be07219018111b0f00be07203719018111b0f00be07201319018011b0f00ce0be07219017615d11b0f00be07219017611b0f00be07204119016815d11b0f00be07219015d15311b0f00be072 else 0x1a319011b0f00be0720131a019011b0f00be07204119819011b0f00be07201319018c11b0f00be07201319018811b0f00be07204119018611b0f00be07204119018611b0f00be07203419018611b0f00be072025)) else (if block < 19 then 0x1ad19011b0f00be0720281ad19011b0f00be0720251a319016511b0f00be0721a319015d11b0f00be0721a319011b0f00ce0be0721a319011b0f00be0720411a319011b0f00be0720341a319011b0f00be072025 else (if block < 20 then 0x1c019011b0f00be07202e1b319011b0f00ce0be0721b319011b0f00be0720131ae1a319011b0f00be0721ae19011b0f00ce0be0721ad1a319011b0f00be0721ad19011b0f00be0720411ad19011b0f00be072034 else 0x1c019015d11b0f00be0721c019011b0f00be072041)))))
private def f6Key (i : Nat) : Nat := readPacked f6KeyBlocks 21 i
private def f6CutsBlocks (block : Nat) : Nat :=
  (if block < 10 then (if block < 5 then (if block < 2 then (if block < 1 then 0x810044150fdb0028180441107db0108802044155fc000010005352dfb0008100443527fb0008100040127de000090104100fb8010810004350dd0 else 0x17dfe000080004111ff8000890004115ff8000040004311ff8000850004310df8000890004111ffc000800104313fe8811810000544ff0) else (if block < 3 then 0x8800004157fc000890004114ffc000090000014dfc000000000055dff000810000016ffe0000800041117f8000810044110ffb000810004012ffe else (if block < 4 then 0x800890004110df90000900041115b8800890006131ff90008900041105f80000900000147fc0000900041105f80008800004157fc0000800001157f8 else 0x8100441127db000890004111ffd0008900041117b8802810004150fb80000900041117f80008900041115b80008900001117b80008900041107f8))) else (if block < 7 then (if block < 6 then 0x810005150ffa000890004110df8000040004215dd4000890000104ff00000d0004914ff80008f0004116df8000850004314dfc8008000044047f8 else 0x8d0004311ff8000000040217dfe010810000357ff4020810044135ffe0000100443479b70200100443379b7000810000306ef8000000004301fe8) else (if block < 8 then 0x44210dda010880004201bf40008900041057a00000400042017a80000400042117b80008900041013ac0000e0404016dd82008c00040127f8 else (if block < 9 then 0x880200105bf40008940044048f40008100000479970000000040005d8000040001005bf6000040000245bd60000000440125da080000004031fba else 0x80006230fda0000800043041a40008902100157b40008840045154b0010800000044dfa0008100004078b60208000004145fa0008100004171b6)))) else (if block < 15 then (if block < 12 then (if block < 11 then 0x2080005005eb6000080100035fbe0008940005157b00008912041142b80001100040519bf000910044110bb3080080001210dde080080004230fda else 0x800040117b80008900005143bc000080000055dbe0000800440107ba000080044210f9a000080004245e96000890004504abe000890200085bbe) else (if block < 13 then 0x8000000311fb9000080004111ff80008900001117b8000080004010df80000800040117b80008900004157b8000080004051dba0000800440117ba else (if block < 14 then 0x80000017dfc0008c00001113bc0000c0000111bfc000080004113bf8000890004101be8100090004111be400008000c3113bc000200004211ff1 else 0x80004111bf00008900007147b80000100000024f60008900000151b40008800001117b90008900005171bc0000100001559bf000810044110bbb))) else (if block < 18 then (if block < 16 then 0x8e00040137b8000810000d565f8000040000857dde020140000816dda000820004052dda000020004013ff80008900041113b0000890004110c78 else (if block < 17 then 0x80042517b8000088000015dfe080000004211ffa0000880040517b80008a0024212dd8000a000006145fe000060004017df40008a0004212dd0 else 0x225ffe0008100006078bc000000004301fe8000000004211ff80008000004165f80008000004565fa000000000010dfe0000000000005dc)) else (if block < 19 then 0x40800041117ea000080046110ffa0008400402079f4020060000017dfc000008040015dbe030800000007dbe0000000000055dc000000000015dfe else (if block < 20 then 0x850400116c9a0088900042117ba0080008042117fa0000000402159fe000088004050df8004000044314dfe0048000007143fa0000c00061548f6 else 0x810000110cd02108900000160fc)))))
private def f6Cuts (i : Nat) : Nat := readPacked f6CutsBlocks 15 i
private def f6MovesBlocks (block : Nat) : Nat × Nat :=
  (if block < 10 then (if block < 5 then (if block < 2 then (if block < 1 then (0x3232cb26023c2201ec1440a0000, 0x42a140e13be104c10aad0c21232d2ec102410aa30c2723232ec702470aa10c2923212ec902491681152101214a10aa1426140c136aa04a109f6090700300ac12d102ea101ca08b309ec0901002a0ac72d0a2ea701d008a52cea2f4902690b010aa131a13141070148f63096306102a10f530a2d4241414147ea3ec1036104e104c14221412136ca1521012104ad052104a3052704a10529050104c136611e13494122ed3a41326546433245230d33e6338328713a43326246413242230f33e43381286e2b8b2b88340433c43c412f810241440103ca2f412cd62f61320122cd2d4c2ae72fc32f032d4a2ae92fc12f0136e128a7474727e736e728a1474127e12927292134c134713b41266146e1260129c726812ca725e729c126872ca125e13cc124a101613e21039124812a2724c12a6724672a2124c72a61246127a10311014136a10b1349010af33a0109a5460309850b3309c5334308d13a0309a2460109820b3509c2334108ce0a0b0a082c2108843c810e2143610de108160e4131e1104d06f20ec724030da306f00ec924010da1) else (0x27220a1b717f1340d407c054000, 0x3bc10bc10ce131c10e8126a30e8326a13a9613a13e41136119f613e11cb3118d180c12871c651323180a12891c621321174d0e61f420f4125a225a101813ab112213e0111c11a1712811c7311671a1112871c651161180a0f4218090f413ad712013d4111a11c732e411a3112611b65114118b00fc218af0fc1f220f212582258101613e013d811a5712011b3311271a5112071b251121192a0fe219290fe13ab106211a77092700f711a11af32de1020111071a71092100f111a71ae52de70207110119aa102200aa19a9102100a93bb30681001311213d213ce1034111011a930861011311411ab32da101e110e11a1110a51a0e10a21a0d10a125a2256101810f213e69072a0a211809132101213c6d05813f810c2126ed31010cc123e30cc323e1430141012d81076130010f2d0c210f2d0e410e2100a1)) else (if block < 3 then (0x3162bf2702081a01610e2063000, 0xd0143010736072131410f4d37b615e140411481278d314118b217412125128318b0174321221281132d0f4dcc142e1391215c13f611461213330a1212530a718ca0a61006a17212042238102c9126114290e693c010c810d212b470d272b410f8127013ab1168143a111c1191816211ff3124d191216271fe51243180a15e91fa2132114890ca93be1050141410c410d0126ed0d0726e30d0926e143a14141193615e11fb3122d192c15e71fa51223192a15e91fa2122115210c41701312140413fe11fb33021195215c11f051203195015c31f021201158d0c0dc6142c12a070bed2a010be30a410f6126c125c101a136ca12213e011521199814c11e9311ed199214c71e8511e3180a0a4114891e4222c10269132115e90c014e10c4142a1412136ca04e119b60aed00b614811e532f41026111cd19ac0ae300ac14871e452f47026711c319aa0ae100aa14891e422f49026911c116810c41c21428137b605a11e532f21026119d20b6300d214611d252a81022711a319d00b6100d014631d222a83022911a116ed0ca1) else (if block < 4 then (0x3af3582c82291c115a0d2067000, 0x461418246c1468118f71ea128f313b318f11ea728e513a5152215e91fa216820462418115ea15211fa11681232245813571168143a11d6117d81d01288d139317d21d072883138515ea180927811582370a1e01494a1de132961e2133702853328c1e27336a28452faa2cc9320a22a22f2a148a4411d42456141623571040119772d3700971cc1283332c102e1137319712d3100911cc7282532c702e7136516821d4214891e4222e10269152204421d4145624161148a1d41168122e21e41026a152136361b0144811ac117f61b4127cd13531751180727831425174e1809278114221c21492a1c4134ea2e6c22452e6a22422e4a128af0143810836108d082c108310c927613732166140a1150118b81801278d128d18b2180727831283182a17e922221301116910a93c210e2143610e0107f60e4131e1106d06cc0ee727430dc306ca0ee927410dc137b6168143a1148119361801278d122d185217c721e512e3185017c921e212e111cd102dd81434107b62d963161100d36ca15e14041152119b6080100b61801278d316111cd187217a721a512c3187017a921a212c1122d0fedd41432107560fad06ac0d630ea9272137981601408114a11a171801278d116718921767216512a3180a174321221321128f0fcf) else (0x3032942441e01941400d0058000, 0x5212ec143e141c13c4105212cf60aed00b62d6c2ea301cc2ac732a52fe102812ee32d6a2ea101ca2ac932a22fe302832ee12f812ec10241355328c147c1280117332941352114532c6549e733a720872c6249e933a920892c6149ea33aa208a35711f2146c11d61175720812c871433175120872c81142526e249c93149180926e149ca314a180a314a314925a225a1018136491d4120612c6720672c61264149a931090d0949ca41a126222261316a30e92582250101613b82252143c124e129e825412b672b2d29e225472b612b2325620f4225813e893229242102a93149256123e245c135981ec144c11ce1181620812c87132d1772202729a3140512901809278118a220e1498a2101350a330c298530ca23c230aa174436812bb32bd33481206245a13335318235b71ea144a11cc12c8733a117912001296513e5132e174321221802206145a2333631811744132d2121180136ca1f2146c1152117b81ee1290d13d317b21ee7290313c5148a1809278116e21f81496a304a2362302a15ea)))) else (if block < 7 then (if block < 6 then (0x2a727420c19c1340c8078030000, 0xc4104c13641450d36474503364945014a2a4241480a3f0103aa11d10631061305f336c116f743b31493060505e536c716f143a5148504894202362916aa3b021502048a4201362a16a93b0115011496168143a137a145134aa13801181646cd132d35e7163239e314e535e9163039e114e2486a38a1484a356438c148d63a67482c3a69482a153315e1404136c144f34a814b2146cd35c1165239c514c53965473135c3165039c214c23962472e3564132d38e1180148b63821149605b63c7305734a41055336c13c9619b600b64a4143b311cd358716d2394514a5358916d0394214a203ea41e13564168138e11521153304f33bf305134a2104f34a2143b3356116f138e51485356316ee38e21482356416ed38e114811d71041136534a01484138f336454a07484738e53541170a3602146235421709360114613101442131a1072131214061278d1801012125ad256d018d) else (0x29423c1d419c1441100dc07c000, 0x46811f21470139a1032115d747c747b315b30053470739a7032715d147c147a515a500454b2938094b2a380a41411681380115f646cd1593380715ec46c31585380915ea46c115824a2a36ca4a2a414142a14121430149d6430749cc430949ca41010d0107160a534a763ca14a56428149d6442142e145c542e345c240e10c414b0a3ee103aa4a2a4221426d4281459343e103ca42634287458543e703d042614289458243e903d242410501410141ad410741a3410941a143a116810121412140e1422104e144613ea1036140cd41c140c341c740c141c9414140e13fe115e13801169346cd153340214ac137e7161244c5156537e9161044c2156236ca122d43a1192140013fc148f640613d81122137411677449315533de1478737471671448515453de7478136c915ea43a215823dc23da236ca15e943a115813dc13da13e6a3e693e8a3e890391)) else (if block < 8 then (0x17b14411c1040e40bc094060000, 0x8a82ee108a22ee71022228105e90baf2e210ba92e270ae10e0914892b212b2310882241108b2243128912871421116124c108412e410fa80fa7116724a106413d810f220f211002100111c1248106213d6109472e0109412e07106210611221246110a52a4106673d0109672dc110881087128742533bf343b336c1012142b342334a014aa54a034aa24a044aa141b326f34a0431214941320102614a04454d456d452d45ad49e345af49e1476a3121462d25cd01ad49a14ae444364316) else (if block < 9 then (0x1251010ee0d60af08706f034000, 0x25410fa823c108232e611743116718a11281fc223a12e610ea3174330e10781302140010c6d122d4c140e1412105010b0d2f810b032f870b012f8925211002236106093dc10d0915e911c116e1122125010fe223413dc10d8915e97c12f210ac32ac10ac12ac30c21054d2f410b492e870b472e890c8d11cd24e108c82f0108c22f07106222a105e93da114891221158111c1) else (0x11d0de0cf0b009506d056023000, 0x98f3241098932470e091de109903242098a32480e0a1de2148a14891d6111c1a21256125a1072974330c1074d30c7128d12831a0117418e130a730c10a812b030e89128341013101056d400107a130411481122d19a115e15c13fe1312130410f6d148154d3fc107e12fa10b232ae10b212ae30d0115e111cd192114815a13fa12fa10b832aa10b812aa30f8d15e1))))) else (if block < 15 then (if block < 12 then (if block < 11 then (0xe60d60bb09c07d06603f01b000, 0x26e107090f221f629d02d4a09ca2d500e4a2cca1dc26a3330106ae3308176e176320a21261ea321010ea421021744174320811281d4f20e117a4160f1f4212016c432820a042b820ee41e2217c414af1da211a126410d891f810d8a1f8215ea15e91f2112219b0326209aa32680e2a1e021d82) else (0x9808c08006904502600f004000, 0x25622561244118b030a923a1c2926e13009192a302923412d1632a22d0c32a819aa2cea2f29228123219f02d6a09ea2d7007c92cea10221e427690e2926e107890fe21fa28e30fc2212220c2)) else (if block < 13 then (0xf50ca0b20a207b04403c024000, 0x88733c10dc828410dc7284227e1151112e71ba5110134613471131113011b8510e1345733a114332681421468145411d61312926e245422661312a26e14014661452134b732e134b132e71f2126e232094522260126e1320a25411c0e41a1310925211dc23129258124e133562fc1334c2fc71f6231ea320926e1) else (if block < 14 then (0xb30a307b06f05f04f04701c000, 0x25e40e612c41208a1751174e2c811c61318726a5318926a22b632b612b212b6120cb2a611a112e472a412a21084710a51c6529e11c05d6829810d672982292110c51c4517e512a71be5114128a10f111c25167112c71bc51121) else (0xeb0c309f09008406c050034000, 0x346134c12211126127d11181277734e1277134e729ee33210e87213617432c8712812730350973631a1256d25b331a10a2d244d175133a72c453189318a2ca129242bc10ce1214a172129a413e128a40ccd2c61218a15cd290413a127e42ba10bc12c36340421ca146d28841361274c3367274a3369)))) else (if block < 18 then (if block < 16 then (0x11d0f10d20c6097074058020000, 0x35451fc739e11cc136813bd32b4e48292b4d482a36e1f8d38c103e44021356415e13801148136410c213841c8d38a1356411cd37a114813c3637013a0c3a473a0a3a49ca1388103e4356437013b723a273b703a2936e104853de136251247376111a134d12011200135211c81348131d3348731c5349131ca349231c934c129d134410e692c89350135072c0a3431) else (if block < 17 then (0xb008907d07505e03e027017000, 0x461044135711fa246c1148949c9270148ca3b813b210ca938e93b8137c9421040146c148c948ca3b41149314853aa135613c1748613c114867d233a61359416233867146116ed4aa1484a388145114854a0148613b314847) else (0xa109507a06205203b033027000, 0x43c13f494309f2d43013f8137b63fe13fa140613e213ab13d813d613e6a3e693cc1064106213e015810e41430105c105a1404143013f41424104c13f214c1422142a136b63c4136ac3c4736aa3c493be1))) else (if block < 19 then (0xc30ac09007806c040034024000, 0xc0146a14621380a430a4949384a46164641460c4647436a4949159348964b214a0a430147641d8d4a0a4281357115ea46c11e4141814161382926c241a1442943c14101442137d63be1424140e142a1422140e13f2149164401490c4407490a4409) else (if block < 20 then (0x1181040e80b4090068044024000, 0x48810c0d46cd4ac1496135d11ea747c11e6142f149e7474147210be247220be147413af11207448511e1421147814391492715ea4181444145f3444745e54b2946a24a8a39812bf339872be53571468146613829382a46e115ea15e946c13e014a8942c24a8a42c14af139612a14393015c344c214c14330498944e10c6149a9404a15e946c11221434a4969) else (0x33024000, 0x51341334253423348a10f6d38f615e146cd148141f64ac149c1))))))
private def f6Moves (i : Nat) : Nat := readVariable f6MovesBlocks 3 i
def level6 : IndexedLayer := ⟨162, fun i => unpackKey wordDictionary 8 (f6Key i), fun i => readCuts cutDictionary (f6Cuts i), f6Moves⟩

private def f7KeyBlocks (_block : Nat) : Nat :=
  0x1a319011b0f00be07219015d11b0f00be07219011b0f00ce0be07219011b0f00be07204119011b0f00be07203419011b0f00be07202519011b0f00be072013
private def f7Key (i : Nat) : Nat := readPacked f7KeyBlocks 18 i
private def f7CutsBlocks (_block : Nat) : Nat :=
  0x40217dfe0008f0004116df80008900041117b80008800004157fc000000000055dff000810044110ffb000080004111ff8
private def f7Cuts (i : Nat) : Nat := readPacked f7CutsBlocks 15 i
private def f7MovesBlocks (_block : Nat) : Nat × Nat :=
  (0x87773b6174e03b527a127000, 0x12210661028112a1058113f60276138d06ed12f3025312811313134d12d312a7058713ec026c138306e312e5024512871305134312c51333132513d113b112a9058913ea026a138106e112e2024212891302134112c21335132213ce13ae132b132813c413a4142a072a054a142a072a122106611201068106411416124106a1126d071611ed140c124706a71263070c11e3140a124906a91261070a11e1111302330073113305f3009314210721111300731421072106d310610fa512850f851001052110d102b1102505a50f65020511530fc510f110b110630fa212820f821003052310ce02ae102205a20f62020211550fc210ee10ae104b10480fe40f4410640fa112810f811004052410cd02ad102105a10f61020111560fc110ed10ad104c10470fe30f43104a10490fe10f41fe10e3313c70e130fe70e2513c10e050e530e450f210ef1108105310c8103e1136106e10c6103a10f1702d70ca104210e6704c70df301f30f1102d10ca704270e6104c10de501e510e10c220482126207090c020ed50c420dc80dae0ecb0c480dc20da40ea9050902e910e20c2104811261070a0c010ed60c410dc70dad0ecc0c470dc10da30eaa050a02ea0eaa050a0ea905090be1046204610021fc10af314010ad310410a6513230a450b130a830ec30d5110430a6213210a420b150a810ec10d4e0aa30aa10e410d24114109610101124106a109210e8100b600a10ea1050109cd012d0b0309a10c4308e30b0109a30c4108e1116105760941026111c10621090102010ea104ad05010b230312098102c10bc3044508c301a30b210310098302c30bc1044208c101a109cd01cd012dfa10a2d130d0a130fa70a2313030a050a6d0a630e290d110fa90a2113010a020a6f0a610e270d0e0a690a670e210d04112105e1008112210661088100e10aed096101010c2d048d086d0ae3096701070c23048308630ae1096901090c2104810861122106c106610b4d033608a102610bad0413084d018d0b43032c08a702670ba30405084301830b41032a08a902690ba10402084101810881022100e1f810a0d12cd09ed0f870a0312c309e30a4d0a430e090cf10f890a0112c109e10a4f0a410e070cee0a490a470e010ce411010061088100e11201068106410acd09210c0d080d0ac309270c0308030ac109290c0108011101054a00610b6d035600cd0016082102010b8d03d304e1004107ed016d0b63034c00c3000c082702070b8303c504e7004707e301630b61034a00c1000a082902090b8103c204e9004907e101610881028100e1f410d0713a70ce70f470d0113a10ce10d270d210ee10cc110a1086211e208020d4708e20da807c80d4108e80da207c210a2086111e108010d4808e10da707c70d4208e70da107c109c2012209c101210be1046204610021118105d10781018111a10601076101610d67037707a101a10d870393074701470d61037107a701a70d8103850741014109c202ea012209c102e90121)
private def f7Moves (i : Nat) : Nat := readVariable f7MovesBlocks 3 i
def level7 : IndexedLayer := ⟨7, fun i => unpackKey wordDictionary 8 (f7Key i), fun i => readCuts cutDictionary (f7Cuts i), f7Moves⟩

private def f8KeyBlocks (_block : Nat) : Nat :=
  0x19011b0f00be072
private def f8Key (i : Nat) : Nat := readPacked f8KeyBlocks 15 i
private def f8CutsBlocks (_block : Nat) : Nat :=
  0x890004110df8
private def f8Cuts (i : Nat) : Nat := readPacked f8CutsBlocks 15 i
private def f8MovesBlocks (_block : Nat) : Nat × Nat :=
  (0x9e000, 0xa1005300d3003300a7004500c50025007300650091001100a9004200c2002200750062008e000e006b00680084000400aa004100c1002100760061008d000d006c006700830003006a006900810001)
private def f8Moves (i : Nat) : Nat := readVariable f8MovesBlocks 3 i
def level8 : IndexedLayer := ⟨1, fun i => unpackKey wordDictionary 8 (f8Key i), fun i => readCuts cutDictionary (f8Cuts i), f8Moves⟩

def fullLayers : Nat → IndexedLayer
  | 3 => level3
  | 4 => level4
  | 5 => level5
  | 6 => level6
  | 7 => level7
  | 8 => level8
  | _ => emptyLayer

end Certificate46868.IndexedSearch.Pin0


namespace Certificate46868.IndexedSearch.Pin0

def checkActions : List SymAction := maskedActions MaskedPermutations.pin0 [0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

def check3 : Nat → Bool := checkRow goal checkActions (fullLayers 2) (fullLayers 3) 3

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At0 : RowsChecked check3 0 8 := rowsChecked_of_block (by decide +kernel)

theorem check3Done : RowsChecked check3 0 8 :=
  check3At0

def check4 : Nat → Bool := checkRow goal checkActions (fullLayers 3) (fullLayers 4) 4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At0 : RowsChecked check4 0 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At8 : RowsChecked check4 8 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At16 : RowsChecked check4 16 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At24 : RowsChecked check4 24 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At32 : RowsChecked check4 32 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At40 : RowsChecked check4 40 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At48 : RowsChecked check4 48 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At56 : RowsChecked check4 56 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At64 : RowsChecked check4 64 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At72 : RowsChecked check4 72 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At80 : RowsChecked check4 80 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At88 : RowsChecked check4 88 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At96 : RowsChecked check4 96 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At104 : RowsChecked check4 104 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At112 : RowsChecked check4 112 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At120 : RowsChecked check4 120 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At128 : RowsChecked check4 128 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At136 : RowsChecked check4 136 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At144 : RowsChecked check4 144 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At152 : RowsChecked check4 152 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At160 : RowsChecked check4 160 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At168 : RowsChecked check4 168 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At176 : RowsChecked check4 176 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At184 : RowsChecked check4 184 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At192 : RowsChecked check4 192 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At200 : RowsChecked check4 200 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At208 : RowsChecked check4 208 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At216 : RowsChecked check4 216 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At224 : RowsChecked check4 224 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At232 : RowsChecked check4 232 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At240 : RowsChecked check4 240 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At248 : RowsChecked check4 248 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At256 : RowsChecked check4 256 5 := rowsChecked_of_block (by decide +kernel)

theorem check4Done : RowsChecked check4 0 261 :=
  (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At0 check4At8) (rowsChecked_merge check4At16 check4At24)) (rowsChecked_merge (rowsChecked_merge check4At32 check4At40) (rowsChecked_merge check4At48 check4At56))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At64 check4At72) (rowsChecked_merge check4At80 check4At88)) (rowsChecked_merge (rowsChecked_merge check4At96 check4At104) (rowsChecked_merge check4At112 check4At120)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At128 check4At136) (rowsChecked_merge check4At144 check4At152)) (rowsChecked_merge (rowsChecked_merge check4At160 check4At168) (rowsChecked_merge check4At176 check4At184))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At192 check4At200) (rowsChecked_merge check4At208 check4At216)) (rowsChecked_merge (rowsChecked_merge check4At224 check4At232) (rowsChecked_merge check4At240 (rowsChecked_merge check4At248 check4At256))))))

def check5 : Nat → Bool := checkRow goal checkActions (fullLayers 4) (fullLayers 5) 5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At0 : RowsChecked check5 0 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At8 : RowsChecked check5 8 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At16 : RowsChecked check5 16 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At24 : RowsChecked check5 24 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At32 : RowsChecked check5 32 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At40 : RowsChecked check5 40 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At48 : RowsChecked check5 48 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At56 : RowsChecked check5 56 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At64 : RowsChecked check5 64 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At72 : RowsChecked check5 72 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At80 : RowsChecked check5 80 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At88 : RowsChecked check5 88 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At96 : RowsChecked check5 96 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At104 : RowsChecked check5 104 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At112 : RowsChecked check5 112 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At120 : RowsChecked check5 120 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At128 : RowsChecked check5 128 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At136 : RowsChecked check5 136 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At144 : RowsChecked check5 144 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At152 : RowsChecked check5 152 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At160 : RowsChecked check5 160 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At168 : RowsChecked check5 168 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At176 : RowsChecked check5 176 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At184 : RowsChecked check5 184 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At192 : RowsChecked check5 192 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At200 : RowsChecked check5 200 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At208 : RowsChecked check5 208 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At216 : RowsChecked check5 216 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At224 : RowsChecked check5 224 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At232 : RowsChecked check5 232 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At240 : RowsChecked check5 240 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At248 : RowsChecked check5 248 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At256 : RowsChecked check5 256 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At264 : RowsChecked check5 264 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At272 : RowsChecked check5 272 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At280 : RowsChecked check5 280 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At288 : RowsChecked check5 288 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At296 : RowsChecked check5 296 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At304 : RowsChecked check5 304 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At312 : RowsChecked check5 312 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At320 : RowsChecked check5 320 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At328 : RowsChecked check5 328 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At336 : RowsChecked check5 336 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At344 : RowsChecked check5 344 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At352 : RowsChecked check5 352 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At360 : RowsChecked check5 360 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At368 : RowsChecked check5 368 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At376 : RowsChecked check5 376 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At384 : RowsChecked check5 384 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At392 : RowsChecked check5 392 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At400 : RowsChecked check5 400 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At408 : RowsChecked check5 408 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At416 : RowsChecked check5 416 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At424 : RowsChecked check5 424 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At432 : RowsChecked check5 432 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At440 : RowsChecked check5 440 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At448 : RowsChecked check5 448 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At456 : RowsChecked check5 456 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At464 : RowsChecked check5 464 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At472 : RowsChecked check5 472 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At480 : RowsChecked check5 480 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At488 : RowsChecked check5 488 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At496 : RowsChecked check5 496 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At504 : RowsChecked check5 504 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At512 : RowsChecked check5 512 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At520 : RowsChecked check5 520 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At528 : RowsChecked check5 528 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At536 : RowsChecked check5 536 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At544 : RowsChecked check5 544 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At552 : RowsChecked check5 552 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At560 : RowsChecked check5 560 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At568 : RowsChecked check5 568 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At576 : RowsChecked check5 576 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At584 : RowsChecked check5 584 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At592 : RowsChecked check5 592 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At600 : RowsChecked check5 600 2 := rowsChecked_of_block (by decide +kernel)

theorem check5Done : RowsChecked check5 0 602 :=
  (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At0 check5At8) (rowsChecked_merge check5At16 check5At24)) (rowsChecked_merge (rowsChecked_merge check5At32 check5At40) (rowsChecked_merge check5At48 (rowsChecked_merge check5At56 check5At64)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At72 check5At80) (rowsChecked_merge check5At88 (rowsChecked_merge check5At96 check5At104))) (rowsChecked_merge (rowsChecked_merge check5At112 check5At120) (rowsChecked_merge check5At128 (rowsChecked_merge check5At136 check5At144))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At152 check5At160) (rowsChecked_merge check5At168 check5At176)) (rowsChecked_merge (rowsChecked_merge check5At184 check5At192) (rowsChecked_merge check5At200 (rowsChecked_merge check5At208 check5At216)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At224 check5At232) (rowsChecked_merge check5At240 (rowsChecked_merge check5At248 check5At256))) (rowsChecked_merge (rowsChecked_merge check5At264 check5At272) (rowsChecked_merge check5At280 (rowsChecked_merge check5At288 check5At296)))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At304 check5At312) (rowsChecked_merge check5At320 check5At328)) (rowsChecked_merge (rowsChecked_merge check5At336 check5At344) (rowsChecked_merge check5At352 (rowsChecked_merge check5At360 check5At368)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At376 check5At384) (rowsChecked_merge check5At392 (rowsChecked_merge check5At400 check5At408))) (rowsChecked_merge (rowsChecked_merge check5At416 check5At424) (rowsChecked_merge check5At432 (rowsChecked_merge check5At440 check5At448))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At456 check5At464) (rowsChecked_merge check5At472 check5At480)) (rowsChecked_merge (rowsChecked_merge check5At488 check5At496) (rowsChecked_merge check5At504 (rowsChecked_merge check5At512 check5At520)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At528 check5At536) (rowsChecked_merge check5At544 (rowsChecked_merge check5At552 check5At560))) (rowsChecked_merge (rowsChecked_merge check5At568 check5At576) (rowsChecked_merge check5At584 (rowsChecked_merge check5At592 check5At600)))))))

def check6 : Nat → Bool := checkRow goal checkActions (fullLayers 5) (fullLayers 6) 6

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At0 : RowsChecked check6 0 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At4 : RowsChecked check6 4 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At8 : RowsChecked check6 8 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At12 : RowsChecked check6 12 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At16 : RowsChecked check6 16 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At20 : RowsChecked check6 20 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At24 : RowsChecked check6 24 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At28 : RowsChecked check6 28 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At32 : RowsChecked check6 32 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At36 : RowsChecked check6 36 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At40 : RowsChecked check6 40 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At44 : RowsChecked check6 44 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At48 : RowsChecked check6 48 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At52 : RowsChecked check6 52 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At56 : RowsChecked check6 56 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At60 : RowsChecked check6 60 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At64 : RowsChecked check6 64 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At68 : RowsChecked check6 68 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At72 : RowsChecked check6 72 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At76 : RowsChecked check6 76 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At80 : RowsChecked check6 80 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At84 : RowsChecked check6 84 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At88 : RowsChecked check6 88 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At92 : RowsChecked check6 92 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At96 : RowsChecked check6 96 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At100 : RowsChecked check6 100 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At104 : RowsChecked check6 104 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At108 : RowsChecked check6 108 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At112 : RowsChecked check6 112 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At116 : RowsChecked check6 116 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At120 : RowsChecked check6 120 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At124 : RowsChecked check6 124 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At128 : RowsChecked check6 128 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At132 : RowsChecked check6 132 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At136 : RowsChecked check6 136 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At140 : RowsChecked check6 140 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At144 : RowsChecked check6 144 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At148 : RowsChecked check6 148 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At152 : RowsChecked check6 152 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At156 : RowsChecked check6 156 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At160 : RowsChecked check6 160 2 := rowsChecked_of_block (by decide +kernel)

theorem check6Done : RowsChecked check6 0 162 :=
  (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At0 check6At4) (rowsChecked_merge check6At8 (rowsChecked_merge check6At12 check6At16))) (rowsChecked_merge (rowsChecked_merge check6At20 check6At24) (rowsChecked_merge check6At28 (rowsChecked_merge check6At32 check6At36)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At40 check6At44) (rowsChecked_merge check6At48 (rowsChecked_merge check6At52 check6At56))) (rowsChecked_merge (rowsChecked_merge check6At60 check6At64) (rowsChecked_merge check6At68 (rowsChecked_merge check6At72 check6At76))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At80 check6At84) (rowsChecked_merge check6At88 (rowsChecked_merge check6At92 check6At96))) (rowsChecked_merge (rowsChecked_merge check6At100 check6At104) (rowsChecked_merge check6At108 (rowsChecked_merge check6At112 check6At116)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At120 check6At124) (rowsChecked_merge check6At128 (rowsChecked_merge check6At132 check6At136))) (rowsChecked_merge (rowsChecked_merge check6At140 (rowsChecked_merge check6At144 check6At148)) (rowsChecked_merge check6At152 (rowsChecked_merge check6At156 check6At160))))))

def check7 : Nat → Bool := checkRow goal checkActions (fullLayers 6) (fullLayers 7) 7

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check7At0 : RowsChecked check7 0 2 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check7At2 : RowsChecked check7 2 2 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check7At4 : RowsChecked check7 4 2 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check7At6 : RowsChecked check7 6 1 := rowsChecked_of_block (by decide +kernel)

theorem check7Done : RowsChecked check7 0 7 :=
  (rowsChecked_merge (rowsChecked_merge check7At0 check7At2) (rowsChecked_merge check7At4 check7At6))

def check8 : Nat → Bool := checkRow goal checkActions (fullLayers 7) (fullLayers 8) 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check8At0 : RowsChecked check8 0 1 := rowsChecked_of_block (by decide +kernel)

theorem check8Done : RowsChecked check8 0 1 :=
  check8At0

theorem allRows : ∀ k ≤ 8, ∀ i < (fullLayers k).count,
    checkRow goal checkActions (fullLayers (k-1)) (fullLayers k) k i = true := by
  intro k hk i hi
  interval_cases k
  · simp only [fullLayers, emptyLayer, Nat.not_lt_zero] at hi
  · simp only [fullLayers, emptyLayer, Nat.not_lt_zero] at hi
  · simp only [fullLayers, emptyLayer, Nat.not_lt_zero] at hi
  · exact check3Done i (by omega) (by simpa only [fullLayers, level3] using hi)
  · exact check4Done i (by omega) (by simpa only [fullLayers, level4] using hi)
  · exact check5Done i (by omega) (by simpa only [fullLayers, level5] using hi)
  · exact check6Done i (by omega) (by simpa only [fullLayers, level6] using hi)
  · exact check7Done i (by omega) (by simpa only [fullLayers, level7] using hi)
  · exact check8Done i (by omega) (by simpa only [fullLayers, level8] using hi)

def roots : List W := [65535, 16711935, 252645135, 858993459, 1431655765]

theorem noEight (essential : ∀ x ∈ roots, ∃ c : Cut, cutBit c goal = true ∧
    ∀ y ∈ roots, cutBit c y = true → y = x) : ¬build gate goal 8 roots.toFinset :=
  indexedLayers_refute_build goal checkActions fullLayers
    (maskedActions_sound _ _ _ MaskedPermutations.pin0Valid)
    8 allRows roots (by decide) 0 (by decide) (by decide +kernel) essential

end Certificate46868.IndexedSearch.Pin0
