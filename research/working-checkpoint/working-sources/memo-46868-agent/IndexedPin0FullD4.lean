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

def pin0Perm0 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm1 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm2 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 20, 21, 22, 23, 28, 29, 30, 31] [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 20, 21, 22, 23, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm3 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23, 8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31] [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm4 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31] [0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23, 8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm5 : AssignmentPerm :=
  fromTables [0, 1, 2, 3, 16, 17, 18, 19, 8, 9, 10, 11, 24, 25, 26, 27, 4, 5, 6, 7, 20, 21, 22, 23, 12, 13, 14, 15, 28, 29, 30, 31] [0, 1, 2, 3, 16, 17, 18, 19, 8, 9, 10, 11, 24, 25, 26, 27, 4, 5, 6, 7, 20, 21, 22, 23, 12, 13, 14, 15, 28, 29, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm6 : AssignmentPerm :=
  fromTables [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15, 16, 17, 20, 21, 18, 19, 22, 23, 24, 25, 28, 29, 26, 27, 30, 31] [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15, 16, 17, 20, 21, 18, 19, 22, 23, 24, 25, 28, 29, 26, 27, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm7 : AssignmentPerm :=
  fromTables [0, 1, 4, 5, 2, 3, 6, 7, 16, 17, 20, 21, 18, 19, 22, 23, 8, 9, 12, 13, 10, 11, 14, 15, 24, 25, 28, 29, 26, 27, 30, 31] [0, 1, 4, 5, 2, 3, 6, 7, 16, 17, 20, 21, 18, 19, 22, 23, 8, 9, 12, 13, 10, 11, 14, 15, 24, 25, 28, 29, 26, 27, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm8 : AssignmentPerm :=
  fromTables [0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15, 16, 17, 24, 25, 18, 19, 26, 27, 20, 21, 28, 29, 22, 23, 30, 31] [0, 1, 4, 5, 8, 9, 12, 13, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 20, 21, 24, 25, 28, 29, 18, 19, 22, 23, 26, 27, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm9 : AssignmentPerm :=
  fromTables [0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23, 8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31] [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm10 : AssignmentPerm :=
  fromTables [0, 1, 8, 9, 2, 3, 10, 11, 16, 17, 24, 25, 18, 19, 26, 27, 4, 5, 12, 13, 6, 7, 14, 15, 20, 21, 28, 29, 22, 23, 30, 31] [0, 1, 4, 5, 16, 17, 20, 21, 2, 3, 6, 7, 18, 19, 22, 23, 8, 9, 12, 13, 24, 25, 28, 29, 10, 11, 14, 15, 26, 27, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm11 : AssignmentPerm :=
  fromTables [0, 1, 16, 17, 2, 3, 18, 19, 8, 9, 24, 25, 10, 11, 26, 27, 4, 5, 20, 21, 6, 7, 22, 23, 12, 13, 28, 29, 14, 15, 30, 31] [0, 1, 4, 5, 16, 17, 20, 21, 8, 9, 12, 13, 24, 25, 28, 29, 2, 3, 6, 7, 18, 19, 22, 23, 10, 11, 14, 15, 26, 27, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm12 : AssignmentPerm :=
  fromTables [0, 1, 4, 5, 8, 9, 12, 13, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 20, 21, 24, 25, 28, 29, 18, 19, 22, 23, 26, 27, 30, 31] [0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15, 16, 17, 24, 25, 18, 19, 26, 27, 20, 21, 28, 29, 22, 23, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm13 : AssignmentPerm :=
  fromTables [0, 1, 4, 5, 16, 17, 20, 21, 2, 3, 6, 7, 18, 19, 22, 23, 8, 9, 12, 13, 24, 25, 28, 29, 10, 11, 14, 15, 26, 27, 30, 31] [0, 1, 8, 9, 2, 3, 10, 11, 16, 17, 24, 25, 18, 19, 26, 27, 4, 5, 12, 13, 6, 7, 14, 15, 20, 21, 28, 29, 22, 23, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm14 : AssignmentPerm :=
  fromTables [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15, 16, 17, 24, 25, 20, 21, 28, 29, 18, 19, 26, 27, 22, 23, 30, 31] [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15, 16, 17, 24, 25, 20, 21, 28, 29, 18, 19, 26, 27, 22, 23, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm15 : AssignmentPerm :=
  fromTables [0, 1, 16, 17, 4, 5, 20, 21, 2, 3, 18, 19, 6, 7, 22, 23, 8, 9, 24, 25, 12, 13, 28, 29, 10, 11, 26, 27, 14, 15, 30, 31] [0, 1, 8, 9, 4, 5, 12, 13, 16, 17, 24, 25, 20, 21, 28, 29, 2, 3, 10, 11, 6, 7, 14, 15, 18, 19, 26, 27, 22, 23, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm16 : AssignmentPerm :=
  fromTables [0, 1, 8, 9, 16, 17, 24, 25, 2, 3, 10, 11, 18, 19, 26, 27, 4, 5, 12, 13, 20, 21, 28, 29, 6, 7, 14, 15, 22, 23, 30, 31] [0, 1, 8, 9, 16, 17, 24, 25, 2, 3, 10, 11, 18, 19, 26, 27, 4, 5, 12, 13, 20, 21, 28, 29, 6, 7, 14, 15, 22, 23, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm17 : AssignmentPerm :=
  fromTables [0, 1, 16, 17, 8, 9, 24, 25, 2, 3, 18, 19, 10, 11, 26, 27, 4, 5, 20, 21, 12, 13, 28, 29, 6, 7, 22, 23, 14, 15, 30, 31] [0, 1, 8, 9, 16, 17, 24, 25, 4, 5, 12, 13, 20, 21, 28, 29, 2, 3, 10, 11, 18, 19, 26, 27, 6, 7, 14, 15, 22, 23, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm18 : AssignmentPerm :=
  fromTables [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31] [0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23, 8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm19 : AssignmentPerm :=
  fromTables [0, 1, 4, 5, 16, 17, 20, 21, 8, 9, 12, 13, 24, 25, 28, 29, 2, 3, 6, 7, 18, 19, 22, 23, 10, 11, 14, 15, 26, 27, 30, 31] [0, 1, 16, 17, 2, 3, 18, 19, 8, 9, 24, 25, 10, 11, 26, 27, 4, 5, 20, 21, 6, 7, 22, 23, 12, 13, 28, 29, 14, 15, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm20 : AssignmentPerm :=
  fromTables [0, 1, 8, 9, 4, 5, 12, 13, 16, 17, 24, 25, 20, 21, 28, 29, 2, 3, 10, 11, 6, 7, 14, 15, 18, 19, 26, 27, 22, 23, 30, 31] [0, 1, 16, 17, 4, 5, 20, 21, 2, 3, 18, 19, 6, 7, 22, 23, 8, 9, 24, 25, 12, 13, 28, 29, 10, 11, 26, 27, 14, 15, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm21 : AssignmentPerm :=
  fromTables [0, 1, 16, 17, 4, 5, 20, 21, 8, 9, 24, 25, 12, 13, 28, 29, 2, 3, 18, 19, 6, 7, 22, 23, 10, 11, 26, 27, 14, 15, 30, 31] [0, 1, 16, 17, 4, 5, 20, 21, 8, 9, 24, 25, 12, 13, 28, 29, 2, 3, 18, 19, 6, 7, 22, 23, 10, 11, 26, 27, 14, 15, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm22 : AssignmentPerm :=
  fromTables [0, 1, 8, 9, 16, 17, 24, 25, 4, 5, 12, 13, 20, 21, 28, 29, 2, 3, 10, 11, 18, 19, 26, 27, 6, 7, 14, 15, 22, 23, 30, 31] [0, 1, 16, 17, 8, 9, 24, 25, 2, 3, 18, 19, 10, 11, 26, 27, 4, 5, 20, 21, 12, 13, 28, 29, 6, 7, 22, 23, 14, 15, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perm23 : AssignmentPerm :=
  fromTables [0, 1, 16, 17, 8, 9, 24, 25, 4, 5, 20, 21, 12, 13, 28, 29, 2, 3, 18, 19, 10, 11, 26, 27, 6, 7, 22, 23, 14, 15, 30, 31] [0, 1, 16, 17, 8, 9, 24, 25, 4, 5, 20, 21, 12, 13, 28, 29, 2, 3, 18, 19, 10, 11, 26, 27, 6, 7, 22, 23, 14, 15, 30, 31]
    (by decide +kernel) (by decide +kernel)

def pin0Perms : List AssignmentPerm := [pin0Perm0, pin0Perm1, pin0Perm2, pin0Perm3, pin0Perm4, pin0Perm5, pin0Perm6, pin0Perm7, pin0Perm8, pin0Perm9, pin0Perm10, pin0Perm11, pin0Perm12, pin0Perm13, pin0Perm14, pin0Perm15, pin0Perm16, pin0Perm17, pin0Perm18, pin0Perm19, pin0Perm20, pin0Perm21, pin0Perm22, pin0Perm23]

theorem pin0PermsSound : ∀ u ∈ pin0Perms,
    u lastAssignment = lastAssignment ∧ swizzle u (358045567 : W) = (358045567 : W) := by
  intro u hu
  simp only [pin0Perms, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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

def checkActions : List SymAction :=
  ([0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23] : List Nat).map fun n =>
    let p := MaskedPermutations.pin0[n]?.getD MaskedPermutations.identity
    ⟨p.perm, p.act, p.correct⟩

def checkThisRow : Nat → Bool := checkRow goal checkActions level3 level4 4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked0 : checkBlock checkThisRow 0 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked8 : checkBlock checkThisRow 8 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked16 : checkBlock checkThisRow 16 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked24 : checkBlock checkThisRow 24 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked32 : checkBlock checkThisRow 32 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked40 : checkBlock checkThisRow 40 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked48 : checkBlock checkThisRow 48 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked56 : checkBlock checkThisRow 56 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked64 : checkBlock checkThisRow 64 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked72 : checkBlock checkThisRow 72 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked80 : checkBlock checkThisRow 80 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked88 : checkBlock checkThisRow 88 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked96 : checkBlock checkThisRow 96 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked104 : checkBlock checkThisRow 104 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked112 : checkBlock checkThisRow 112 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked120 : checkBlock checkThisRow 120 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked128 : checkBlock checkThisRow 128 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked136 : checkBlock checkThisRow 136 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked144 : checkBlock checkThisRow 144 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked152 : checkBlock checkThisRow 152 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked160 : checkBlock checkThisRow 160 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked168 : checkBlock checkThisRow 168 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked176 : checkBlock checkThisRow 176 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked184 : checkBlock checkThisRow 184 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked192 : checkBlock checkThisRow 192 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked200 : checkBlock checkThisRow 200 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked208 : checkBlock checkThisRow 208 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked216 : checkBlock checkThisRow 216 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked224 : checkBlock checkThisRow 224 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked232 : checkBlock checkThisRow 232 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked240 : checkBlock checkThisRow 240 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked248 : checkBlock checkThisRow 248 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem checked256 : checkBlock checkThisRow 256 5 = true := by decide +kernel

theorem selectedRows : checkBlock checkThisRow 0 261 = true :=
  (checkBlock_merge (checkBlock_merge (checkBlock_merge (checkBlock_merge (checkBlock_merge checked0 checked8) (checkBlock_merge checked16 checked24)) (checkBlock_merge (checkBlock_merge checked32 checked40) (checkBlock_merge checked48 checked56))) (checkBlock_merge (checkBlock_merge (checkBlock_merge checked64 checked72) (checkBlock_merge checked80 checked88)) (checkBlock_merge (checkBlock_merge checked96 checked104) (checkBlock_merge checked112 checked120)))) (checkBlock_merge (checkBlock_merge (checkBlock_merge (checkBlock_merge checked128 checked136) (checkBlock_merge checked144 checked152)) (checkBlock_merge (checkBlock_merge checked160 checked168) (checkBlock_merge checked176 checked184))) (checkBlock_merge (checkBlock_merge (checkBlock_merge checked192 checked200) (checkBlock_merge checked208 checked216)) (checkBlock_merge (checkBlock_merge checked224 checked232) (checkBlock_merge checked240 (checkBlock_merge checked248 checked256))))))

end Certificate46868.IndexedSearch.Pin0
