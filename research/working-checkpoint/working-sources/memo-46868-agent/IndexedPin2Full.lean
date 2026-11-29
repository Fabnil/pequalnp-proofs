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



namespace Certificate46868.IndexedSearch.Pin2

def goal : W := 286594391

private def wordDictionaryBlocks (block : Nat) : Nat :=
  (if block < 85 then (if block < 42 then (if block < 21 then (if block < 10 then (if block < 5 then (if block < 2 then (if block < 1 then 0x22000000110000000f0000000c0000000a000000050000000300000000 else 0x770000005f0000005500000050000000440000003f0000003300000030) else (if block < 3 then 0xcf000000cc000000c0000000bb000000af000000aa000000a000000088 else (if block < 4 then 0xff000000fc000000fa000000f5000000f3000000f0000000ee000000dd else 0xaaa000007ff00000777000005ff00000555000004ff000003ff00000333))) else (if block < 7 then (if block < 6 then 0xfff00000f0f00000eff00000eee00000dff00000cff00000ccc00000aff else 0x202000001fff000015ff000011ff00001155000011330000111100001010) else (if block < 8 then 0x3033000030300000300000002fff000022ff000022aa0000223300002222 else (if block < 9 then 0x33770000333f00003333000033300000323200003131000030ff000030f0 else 0x404000003fff00003f3f000037ff00003777000033ff000033f3000033bb)))) else (if block < 15 then (if block < 12 then (if block < 11 then 0x45cf000044ff000044ee000044cc00004477000044550000444f00004444 else 0x50ff000050f000005055000050500000500000004fff00004cff000045ff) else (if block < 13 then 0x555f00005557000055550000555000005500000054ff0000545400005151 else (if block < 14 then 0x5777000055ff000055f7000055f5000055df000055dd0000557f00005577 else 0x757500007373000070700000666600005fff00005f5f00005dff000057ff))) else (if block < 18 then (if block < 16 then 0x7fff000077ff000077f70000777f0000777700007773000075ff00007577 else (if block < 17 then 0xa00000008fff00008cff000088ff000088cc000088aa0000888800008080 else 0xaaa00000aa000000a8a80000a2a20000a0ff0000a0f00000a0aa0000a0a0)) else (if block < 19 then 0xaeff0000aeee0000aaff0000aafa0000aaee0000aabb0000aaaf0000aaaa else (if block < 20 then 0xbfff0000bbff0000bbbb0000baba0000b3b30000b0b00000afff0000afaf else 0xc8c80000c4ff0000c4c40000c0ff0000c0f00000c0cc0000c0c00000c000))))) else (if block < 31 then (if block < 26 then (if block < 23 then (if block < 22 then 0xccee0000ccdf0000ccdd0000cccf0000ccce0000cccc0000ccc00000cc00 else 0xcfcf0000ceff0000ceee0000cdff0000ccff0000ccfe0000ccfc0000ccef) else (if block < 24 then 0xdddf0000dddd0000dcff0000dcdc0000d5ff0000d5d50000d0d00000cfff else (if block < 25 then 0xeeea0000ecff0000ecee0000ecec0000eaea0000e0e00000dfff0000ddff else 0xf0500000f0300000f0000000efff0000eeff0000eefe0000eeef0000eeee))) else (if block < 28 then (if block < 27 then 0xf0ff0000f0fc0000f0fa0000f0f50000f0f30000f0f00000f0c00000f0a0 else 0xf4ff0000f4f40000f3ff0000f3f30000f3f00000f3330000f2f20000f1f1) else (if block < 29 then 0xf7f70000f7f30000f7770000f5ff0000f5f70000f5f50000f5f00000f555 else (if block < 30 then 0xfccc0000fbfb0000faff0000fafa0000faf00000faaa0000f8f80000f7ff else 0xfefa0000feee0000fdff0000fdfd0000fcff0000fcfe0000fcfc0000fcf0)))) else (if block < 36 then (if block < 33 then (if block < 32 then 0xffcc0000ffaa0000ff550000ff330000ff0f0000ff000000feff0000fefe else 0xfffc0000fffb0000fffa0000fff70000fff50000fff30000fff20000fff0) else (if block < 34 then 0x5050f0005050500040f0f0003ffff00033333000303030000ffff0000fffe else (if block < 35 then 0xaaaaa000a0a0a00070f0f000707070005ffff0005f0f50005555500050f0f else 0xd0f0f000cffff000cf0fc000ccccc000c0f0f000c0c0f000c0c0c000affff))) else (if block < 39 then (if block < 37 then 0xf0ccf000f0c0f000f055f000f050f000f00ff000f000f000e0f0f000e0e0e else (if block < 38 then 0xf30ff000f0fff000f0fcf000f0f5f000f0f0f000f0f0a000f0f03000f0f00 else 0xfc0cf000faf0f000faaaf000fa0ff000f555f000f505f000f3f0f000f333f)) else (if block < 40 then 0x111111000fffff000fff0f000fff00000ff0ff000ff0f0000ff00f000fcccf else (if block < 41 then 0x22aaaa0022333300222222001f1f1f001f001f0011ffff0011555500113333 else 0x33557700333333003300330030ffff0030f0f000303333003030300022ffff)))))) else (if block < 63 then (if block < 52 then (if block < 47 then (if block < 44 then (if block < 43 then 0x3f3f0f003f003f003f000f0033ffff0033ff330033f0f30033ccff0033aabb else 0x44ffff0044cccc0044555500444444004400ff0040f0f0003fffff003f3f3f) else (if block < 45 then 0x5500ff005500770055005f005500550050ffff0050f0f00050555500505050 else (if block < 46 then 0x55aa550055a0ff005588ff005555ff00555555005555000055335500550f55 else 0x5f5f5f005f005f0055ffff0055ff550055ff000055f0f50055ccdd0055aaff))) else (if block < 49 then (if block < 48 then 0x7788ff00777777007700ff007700770070f0f000707070005fffff005fa0ff else 0x8f008f0088ffff0088cccc0088aaaa0088888800880088007f007f0077ffff) else (if block < 50 then 0xaaaaaa00aa00aa00aa000000a0ffff00a0f0f000a0aaaa00a0a0a0008f8f8f else (if block < 51 then 0xafafaf00afaf0f00af00af00af000f00aaffff00aaffaa00aaf0fa00aaccee else 0xcc00cc00c0ffff00c0f0f000c0cccc00c0c0c000bbffff00bbbbbb00afffff)))) else (if block < 57 then (if block < 54 then (if block < 53 then 0xccaacc00cc33cc00cc30ff00cc11ff00cc0fcc00cc00ff00cc00ee00cc00cf else 0xcf00cf00ccffff00ccffcc00ccff0000ccf0fc00ccccff00cccccc00cccc00) else (if block < 55 then 0xddffff00dddddd00dd00ff00dd00dd00d0f0f000cfffff00cfcfcf00cf30ff else (if block < 56 then 0xef00ef00eeffff00eeeeee00ee11ff00ee00ff00ee00ee00e0f0f000e0e0e0 else 0xf0f0f000f0e0f000f0c0f000f070f000f050f000f00ff000f000ff00f000f0))) else (if block < 60 then (if block < 58 then 0xf3ffff00f3f3f300f300f300f1f1f100f0ffff00f0fff000f0faf000f0f3f0 else (if block < 59 then 0xfafafa00fa00fa00f8f8f800f700f700f5ffff00f5f5f500f500ff00f500f5 else 0xff000f00ff000000fe00fe00fcffff00fcfcfc00fc00ff00fc00fc00faffff)) else (if block < 61 then 0xff00cc00ff00aa00ff008800ff007700ff005f00ff005500ff003300ff0011 else (if block < 62 then 0xff0cff00ff05ff00ff00ff00ff00fa00ff00f300ff00f000ff00ee00ff00cf else 0xff88ff00ff77ff00ff55ff00ff555500ff33ff00ff30ff00ff11ff00ff0fff))))) else (if block < 74 then (if block < 68 then (if block < 65 then (if block < 64 then 0xffff0f00ffff0000fff0ff00ffeeff00ffccff00ffcccc00ffaaff00ffa0ff else 0x10f0f0f01050f0f00ffffff00fffff000ffffcc00ffffaa00ffff5500ffff33) else (if block < 66 then 0x30f0f0f030f0f03030f030f03070f0f0307070703030303020f0f0f01ff01ff else (if block < 67 then 0x40f040f03ffffff03ff03ff03ff00ff0333ffff0333333303330333030fffff else 0x505ffff0505f5f50505555505050f0f0505050f050505050500050005000000))) else (if block < 71 then (if block < 69 then 0x5ff05ff05f005f00555ffff0555555505550555050f0f0f050f050f05070507 else (if block < 70 then 0xa0a0a0a0a000a0008ff08ff080f0f0f080c0f0f070f070f0707070705ffffff else 0xaaaaaaa0aaa0aaa0a0fffff0a0f0f0f0a0f0f0a0a0f0a0f0a0e0f0f0a0e0e0e)) else (if block < 72 then 0xc0c0c0c0c000c000c0000000b0f0f0f0affffff0aff0aff0aff00ff0aaaffff else (if block < 73 then 0xc0f0c0f0c0e0c0e0c0cffff0c0cfcfc0c0ccccc0c0c0f0f0c0c0d0f0c0c0c0f else 0xd0f0d0f0cffffff0cff0cff0cf00cf00cccffff0ccccccc0ccc0ccc0c0f0f0f)))) else (if block < 79 then (if block < 76 then (if block < 75 then 0xf000f000f000a000f0003000f0000ff0f00000f0f0000000e0f0e0f0e0e0e0e else 0xf030f030f0303030f00ffff0f00ff000f00cf000f005f000f000fff0f000f0f) else (if block < 77 then 0xf0f03030f0f03000f0f000f0f0f00000f0c0f0c0f0a0f0a0f0a0a0a0f050f05 else (if block < 78 then 0xf0f0f030f0f0f000f0f0c0f0f0f0c0c0f0f0a0a0f0f0a000f0f050f0f0f0505 else 0xf0f0fdf0f0f0fcf0f0f0f8f0f0f0f5f0f0f0f4f0f0f0f1f0f0f0f0f0f0f0f0a))) else (if block < 82 then (if block < 80 then 0xf0f3f0f0f0f3c3c0f0f2f0f0f0f1f5f0f0f1f1f0f0f1f0f0f0f0fff0f0f0ff0 else (if block < 81 then 0xf0f8fcf0f0f8f8f0f0f8f0f0f0f5fff0f0f5f5f0f0f5a5a0f0f3f3f0f0f3f1f else 0xf0fcfff0f0fcfcf0f0fc3c30f0fbf0f0f0fafaf0f0faf8f0f0faf0f0f0fa5a5)) else (if block < 83 then 0xf8f0f8f0f3f0f3f0f1f1f1f0f1f0f1f0f0fffff0f0fff0f0f0ff0f00f0ff00f else (if block < 84 then 0xfffffff0fff0fff0fff00000ff0fff00ff0f0f00ff00ff00faf0faf0f8f8f8f else 0x1010f0f010105555101050501010333310103030101011111010101010001000))))))) else (if block < 128 then (if block < 106 then (if block < 95 then (if block < 90 then (if block < 87 then (if block < 86 then 0x11103333111011101100110010ff30ff10ff10ff10f0f0f01050f0f01010ffff else 0x11111313111111ff111111dd1111115511111133111111131111111111110000) else (if block < 88 then 0x1111b3b311119999111155551111515111113333111131331111313111111333 else (if block < 89 then 0x1113333311131313111311131111ffff1111f1f11111dddd1111cccc1111bbbb else 0x1133bb33113355ff113333331133113311313333111f1f1f111f111f11155555))) else (if block < 92 then (if block < 91 then 0x11ff11ff11ff00ff11f1f1f1117711771155ffff11555555115511551133ffff else 0x15051505133333331333133313133333131313131303130311ffffff11ff33ff) else (if block < 93 then 0x1555555515551555151555551515353515151f1f15151515150f150f15053f0f else (if block < 94 then 0x1f0f1f0f1f0f0f0f1f0e1f0e1f001f001e1e1e1e1d1d1f1f1d0f1d0f17171717 else 0x1f1fffff1f1f3f1f1f1f1f5f1f1f1f1f1f1f1f0f1f1f0f0f1f0f3f0f1f0f1f1f)))) else (if block < 100 then (if block < 97 then (if block < 96 then 0x2020f0f02020aaaa2020a0a02020333320203030202022222020202020002000 else 0x222222332222222222220000222022202200220020ff20ff20f0f0f02020ffff) else (if block < 98 then 0x2222eeee2222aaaa2222a2a2222277772222333322223232222222ff222222aa else (if block < 99 then 0x22aaaaaa22aa22aa2233ffff2233aaff22333333222aaaaa2222ffff2222f2f2 else 0x2707270725252525232323232303230322ffffff22ff22ff22ff00ff22aaffff))) else (if block < 103 then (if block < 101 then 0x2d2d2d2d2c2c2c2c2aaaaaaa2aaa2aaa2a2aaaaa2a2a2a2a2a0a2a0a270f270f else (if block < 102 then 0x2f2f2f0f2f2f0f0f2f0faf0f2f0f3f0f2f0f2f0f2f0f0f0f2e0f2e0f2e0e2e0e else 0x3000ffff3000f0f03000f000300033333000303030003000300000002f2f2f2f)) else (if block < 104 then 0x303030ff303030f03030303330303030303030003020302030103010300f300f else (if block < 105 then 0x3030b0b0303075753030707030303f3f30303333303033303030323230303131 else 0x3033f0ff303333333030ffff3030ff303030fcfc3030f0f03030f0303030baba))))) else (if block < 117 then (if block < 111 then (if block < 108 then (if block < 107 then 0x30ff30ff30ff00ff30f0ffff30f0f0f030f030f03070f0f0307070703033ffff else 0x3131333331313133313131313130333331303130311133333111311130ffffff) else (if block < 109 then 0x3232333332323232323032303222322231333333313331333131ffff3131f5f5 else (if block < 110 then 0x330233023300ffff330033333300330333003300330000003232ffff3232fafa else 0x33133313331313133311333333113311330f3f0f330f0f0f3303330333030303))) else (if block < 114 then (if block < 112 then 0x3330ffff3330fff0333033333330333233303330333030333330303033223322 else (if block < 113 then 0x3333030333330033333300003332333333323332333232323331333333313331 else 0x3333303333333030333330003333222233332200333313133333113333331111)) else (if block < 115 then 0x3333333333333332333333303333332233333303333333003333323233333222 else (if block < 116 then 0x333333f3333333cc333333bb333333b333333377333333733333333f33333337 else 0x3333555533333fff33333f3f33333f333333377733333737333333ff333333f7)))) else (if block < 122 then (if block < 119 then (if block < 118 then 0x3333b3b33333b3333333aaaa33339999333377ff333377773333737333336666 else 0x3333f0f03333cccc3333c3c33333bbff3333bbbb3333bbb33333bb333333b3f3) else (if block < 120 then 0x3333ffff3333fff33333ff333333fbfb3333f7f73333f3ff3333f3f33333f333 else (if block < 121 then 0x333f3f33333f3f0f333f333f333f3333333f300f333f000f3337373733373337 else 0x33bb33bb33b3b3b33377ffff337777773377337733553355333fffff333f3f3f))) else (if block < 125 then (if block < 123 then 0x33f3f3f333f333f333f0f3f033f0f0f033cccccc33cc33cc33bbffff33bbbbbb else (if block < 124 then 0x33ff33ff33ff333333ff330033ff22ff33ff11ff33ff00ff33ff000033f3ffff else 0x370f370f3707370737053f0f353535353434343433ffffff33ffff3333ffff00)) else (if block < 126 then 0x3d3d3d3d3c3cf0f03c3c3c3c3c0f3c0f3b3b3b3b3b333b333737373737353735 else (if block < 127 then 0x3f0f0f0f3f0e3f0e3f0c3f0f3f0c0f0f3f003f003f0033003f000f003f000000 else 0x3f1f3f0f3f1f1f1f3f0fffff3f0fbf0f3f0f3f1f3f0f3f0f3f0f2f0f3f0f1f0f)))))) else (if block < 149 then (if block < 138 then (if block < 133 then (if block < 130 then (if block < 129 then 0x3f3f00003f3c3f3c3f353f353f333f333f3333333f303f303f2f3f0f3f1f3f1f else 0x3f3f3f3f3f3f3f303f3f3f1f3f3f3f0f3f3f33333f3f2f0f3f3f1f1f3f3f0f0f) else (if block < 131 then 0x404040f040404040400040003fffffff3fff3fff3ff03ff03f3fffff3f3ff0f0 else (if block < 132 then 0x4040f0f04040e0e04040cccc4040c0c040407070404055554040505040404444 else 0x4343434340f0f0f040f040f040c0f0f04050f0f04050c0f0405040504040ffff))) else (if block < 135 then (if block < 134 then 0x4444444c44444444444400004440cccc444044404400ff004400440044000000 else 0x44446666444455554444545444444ccc444444ff444444cc4444447744444455) else (if block < 136 then 0x4444ffff4444f4f44444eeee4444ecec4444cccc4444c4cc4444c4c444447777 else (if block < 137 then 0x44c4cccc4455ffff4455ccff4455555544554455444ccccc444c4c4c444c444c else 0x4545454544ffffff44ffccff44ff44ff44ccffff44cceecc44cccccc44cc44cc)))) else (if block < 143 then (if block < 140 then (if block < 139 then 0x4f4f4f4f4f0f0f0f4ccccccc4ccc4ccc4c4ccccc4c4c4c4c4b4b4b4b4a4a4a4a else 0x500f500f5000ffff5000f0f05000f00050005555500050505000500050000000) else (if block < 141 then 0x5050505f505050555050505050505000505000005040f0f05040504050105010 else (if block < 142 then 0x5050555550505550505054545050535350505151505050ff505050f050505070 else 0x5050dcdc5050d0f05050d0d050507373505070f05050707050505f5f50505a5a))) else (if block < 146 then (if block < 144 then 0x5050ffff5050ff505050fafa5050faf05050f8f85050f0f05050f0705050f050 else (if block < 145 then 0x50d0f0f05070f0f050707070507050705055ffff5055f0ff5055555550555055 else 0x50ffffff50fff0ff50ff50ff50ff00ff50f0ffff50f0faf050f0f0f050f050f0)) else (if block < 147 then 0x5151f1f15151f0f05151555551515353515151515150f3f05150515051115111 else (if block < 148 then 0x5454545454505450544454445353535352525252515555555151ffff5151f3f3 else 0x5500500055001100550000ff55000055550000005454ffff5454fcfc54545555))))) else (if block < 160 then (if block < 154 then (if block < 151 then (if block < 150 then 0x550505055500ffff5500ff005500dd0055007700550055ff5500555555005500 else 0x555050f055505050553355335511551155111111550f0f0f5505550555050f0f) else (if block < 152 then 0x55545554555155515550ffff5550fff05550f0f055505ff05550555555505550 else (if block < 153 then 0x5555500055554444555533335555111155551100555505055555005555550000 else 0x555555775555555f555555575555555555555554555555505555550055555050))) else (if block < 157 then (if block < 155 then 0x555575755555666655555fff55555f5f555555ff555555f5555555dd555555aa else (if block < 156 then 0x5555d5d55555d5555555cccc5555aaaa5555a5a555559999555577ff55557777 else 0x5555fdfd5555f7f75555f5ff5555f5f55555f5555555f0f05555ddff5555dddd)) else (if block < 158 then 0x5577ffff5577777755775577555fffff555f5f5f555f555f5555ffff5555fff5 else (if block < 159 then 0x55ff000055f5ffff55f5f5f555f0f0f055ddffff55dddddd55aaaaaa55aa55aa else 0x5b5b5b5b5a5af0f05a5a5a5a5a0f5a0f5757575755ffffff55ff55ff55ff5555)))) else (if block < 165 then (if block < 162 then (if block < 161 then 0x5f5f00005f1f1f1f5f0f5f0f5f0f1f0f5f0f0f0f5f00ff005f005f005f000000 else 0x63636363606060605fffffff5fff5fff5ff05ff05f5fffff5f5f5f5f5f5f0f0f) else (if block < 163 then 0x705070707050705070307030700070006666cccc6666aaaa6666666665656565 else (if block < 164 then 0x7070f8f87070f0f07070f07070707777707070f070707070707070307050f0f0 else 0x72727272727072707171717170ff00ff70f0f0f070f070f070f050f07070ffff))) else (if block < 168 then (if block < 166 then 0x737377777373737373707370735373537350f3f073507350733373337272f0f0 else (if block < 167 then 0x7575f5f5757577777575757575557555747474747373ffff7373f3f37373f0f0 else 0x7733773377333333770707077700ff007700770077003300770000007575ffff)) else (if block < 169 then 0x7777555577773333777700007775777577737773777077707770707077557755 else (if block < 170 then 0x7f007f007878787877ffffff77ff77ff7777ffff7777f7f7777777ff77777777 else 0x7f7f7f7f7f5f7f5f7f0f3f0f7f0f0f0f))))))))
private def wordDictionary (i : Nat) : Nat := readPacked wordDictionaryBlocks 8 i
private def cutDictionary : List Cut := [⟨16, 17⟩, ⟨6, 7⟩, ⟨24, 26⟩, ⟨28, 29⟩, ⟨18, 26⟩, ⟨1, 5⟩, ⟨1, 3⟩, ⟨1, 17⟩, ⟨10, 11⟩, ⟨18, 22⟩, ⟨1, 9⟩, ⟨6, 22⟩, ⟨12, 14⟩, ⟨3, 18⟩, ⟨6, 14⟩, ⟨20, 22⟩, ⟨4, 5⟩, ⟨10, 14⟩, ⟨10, 27⟩, ⟨24, 29⟩, ⟨12, 30⟩, ⟨10, 26⟩, ⟨4, 7⟩, ⟨18, 19⟩, ⟨9, 24⟩, ⟨24, 30⟩, ⟨2, 26⟩, ⟨3, 6⟩, ⟨0, 9⟩, ⟨2, 22⟩, ⟨3, 10⟩, ⟨9, 10⟩, ⟨1, 11⟩, ⟨2, 7⟩, ⟨24, 27⟩, ⟨1, 19⟩, ⟨4, 21⟩, ⟨2, 14⟩, ⟨12, 13⟩, ⟨1, 7⟩, ⟨14, 28⟩, ⟨25, 28⟩, ⟨6, 30⟩, ⟨20, 29⟩, ⟨10, 30⟩, ⟨20, 30⟩, ⟨0, 5⟩, ⟨2, 3⟩, ⟨8, 9⟩, ⟨17, 24⟩, ⟨26, 28⟩, ⟨5, 6⟩, ⟨5, 20⟩, ⟨8, 14⟩, ⟨14, 18⟩, ⟨22, 28⟩, ⟨0, 14⟩, ⟨0, 22⟩, ⟨0, 26⟩, ⟨1, 13⟩, ⟨1, 21⟩, ⟨1, 25⟩, ⟨2, 19⟩, ⟨4, 14⟩, ⟨4, 22⟩, ⟨5, 12⟩, ⟨5, 28⟩, ⟨6, 26⟩, ⟨16, 22⟩, ⟨17, 18⟩, ⟨17, 28⟩, ⟨18, 30⟩, ⟨20, 21⟩, ⟨24, 25⟩, ⟨28, 30⟩]
private def f3KeyBlocks (block : Nat) : Nat :=
  (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then 0x3972d21c701f3972d212b01f3972d12710683972c827101f2d22711a901f2d127119f06e2b327116b01f2b1271166065 else 0x49a39727101f4123972e61093973542d201f39731720f01f39731712b01f3972d22710343972d227101f3972d220f01f) else (if block < 3 then 0x4cc2f42d41094cc2db12b01f4cc2cd12b01f4cc2c92491094cc2c612b01f4cc2bb12b01f4cc2b312b01f49c2e21ed109 else 0x4cc39710f01f4cc39710d01f4cc39412b01f4cc39312b01f4cc38212b01f4cc37d12b01f4cc37a12b01f4cc2f42d707b)) else (if block < 6 then (if block < 5 then 0x4cc39712001f4cc39711f01f4cc39711b01f4cc39711a01f4cc39711501f4cc39711500f4cc39711401f4cc39711001f else 0x4cc3971271094cc39712702f4cc39712602a4cc3971251094cc39712502f4cc3971240244cc39712101f4cc397121019) else (if block < 7 then 0x4cc39712b01d4cc39712b01b4cc39712b0194cc39712b0174cc39712b00f4cc39712b00e4cc39712a01f4cc39712901f else 0x4cc39713601f4cc39713101f4cc39712e0054cc39712d01f4cc39712c01f4cc39712b02a4cc39712b0244cc39712b01f))) else (if block < 12 then (if block < 10 then (if block < 9 then 0x4cc39719601f4cc39719402f4cc39718801f4cc39718702f4cc39715701f4cc39715502f4cc39714401f4cc39714302f else 0x4cc39720d02a4cc39720d0244cc39720c01f4cc39720b01f4cc39720901f4cc3972070344cc39720701f4cc39720601f) else (if block < 11 then 0x4cc3972320244cc39723101f4cc39723001f4cc39722c0844cc39722c01f4cc39722b01f4cc39720f01f4cc39720e01f else 0x4cc39737201f4cc39733802f4cc3972ca01f4cc3972c902f4cc39723c01f4cc39723401f4cc39723301f4cc39723202a)) else (if block < 14 then (if block < 13 then 0x4cc3c112b01f4cc3c02710244cc3c002e01f4cc3a412b01f4cc3a112b0094cc39f12b01f4cc39b12b01f4cc39737301f else 0x4cc3c810a01f4cc3c727101f4cc3c712b01f4cc3c639701f4cc3c402e01f4cc3c339702f4cc3c239702f4cc3c127101f) else (if block < 15 then 0x4cc4ba39702f4cc4b739701f4cc45212b01f4cc44912b01f4cc44112b01f4cc43b12b01f4cc43212b01f4cc3c820a01f else 0x5424cc39702f5414cc39701f50b4cc39702f4f44cc39701f4cc4bc39702f4cc4bb39701f))))
private def f3Key (i : Nat) : Nat := readPacked f3KeyBlocks 12 i
private def f3CutsBlocks (block : Nat) : Nat :=
  (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then 0x5002106000000000000500210600000000000000012e2000000000000500210600000000000050021060000000000001000a26000000008000800210600000018000041005060 else 0x500210600000000000000008ae0000000000005002106000000000000500210600000000000050021060000000001005002006000000000000500210600000000000050021060) else (if block < 3 then 0x80000402048e00000008800000005440000000000005002106000001000000000048e00000008800000005440000000000005002106000000008000800210600000200000000002454 else 0x8000010210600000000000050021060000800000000002146000080008000000114400000020000000005460000000000005002106000000218000000010600000008000000206c60)) else (if block < 6 then (if block < 5 then 0x204000000201600000000000050021060000000000005002106000000218000000200600000000000050021060000000000004003442000000000000080344200000000000050021060 else 0x40008000000082e000040408000000010e000000600000000040e000040008000000082e000040408000000010e000000400000000050e000000000000500210600008000000010020062) else (if block < 7 then 0x20100010620000000802000014420000800000001002006200080008000000144400000000000040034420002000080000000544000000004000000211600000000802000030420 else 0x500210600000000010050020060000080080400000104000000000000500210600000000000050021060000004000001000306000000400000100030600000000000050021060))) else (if block < 12 then (if block < 10 then (if block < 9 then 0x5002106000000400000000050e0000000000005002106000000400000000050e0000000001005002006000000400000000050e0000000001005002006000000400000000050e0 else 0x400000100030600000040000010003060000000000005002106000000000000080344200000000000050021060000000001005002006000000000000500210600000000000050021060) else (if block < 11 then 0x400000100030600000000000050021060000002040000002016000000000000500210600000000000050021060000000000005002106000000000000500210600000000802000030420 else 0x50021060000084000000000c060000000880000002446000000488000000040e00000000000050021060000000000005002106000000004000000211600000060000010002060)) else (if block < 14 then (if block < 13 then 0x4000080054600000000400008005460000000000005002106000000400000100030600000000800100030120000000000005002106000000000000500210600000000000050028060 else 0x18080000044020000000c000000054600000000c0000000546000000008000000344600000000000050021060000084080000001406000000400000000050e00000000400008005460) else (if block < 15 then 0x8400000000050600000000000050021060000000000005002106000000000000500210600000000000050021060000000000005002106000000000000500210600000001808000004402 else 0x400000000050e000000000000500210600000840000000005060000000000005002106000000400000000050e00000000000050021060))))
private def f3Cuts (i : Nat) : Nat := readPacked f3CutsBlocks 19 i
private def f3MovesBlocks (block : Nat) : Nat × Nat :=
  (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 3 then (0x0, 0x0) else (0x0, 0x0))) else (if block < 6 then (if block < 5 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 7 then (0x0, 0x0) else (0x0, 0x0)))) else (if block < 12 then (if block < 10 then (if block < 9 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 11 then (0x0, 0x0) else (0x0, 0x0))) else (if block < 14 then (if block < 13 then (0x0, 0x0) else (0x0, 0x0)) else (if block < 15 then (0x0, 0x0) else (0x0, 0x0)))))
private def f3Moves (i : Nat) : Nat := readVariable f3MovesBlocks 2 i
def level3 : IndexedLayer := ⟨126, fun i => unpackKey wordDictionary 8 (f3Key i), fun i => readCuts cutDictionary (f3Cuts i), f3Moves⟩

private def f4KeyBlocks (block : Nat) : Nat :=
  (if block < 94 then (if block < 47 then (if block < 23 then (if block < 11 then (if block < 5 then (if block < 2 then (if block < 1 then 0x2bb2711ed16b1092bb2711671090650004cc39723401f0004cc39720f01f0004cc39712b01f0004cc39711b01f0004cc39711001f0003972d227101f else 0x3972b127117c07b3972b127116b01f2d22711ed1a91092d22711ed14e1092cd2711ed18f1092cd2711ed16b1092cc2711ed18e06e2bb2711ed18f109) else (if block < 3 then 0x3972d22711ed04a3972d227110901f3972d21ed1c71093972d12711ed07e3972d12711ed07b3972d12711ed06e3972d127106501f3972c82711ed109 else (if block < 4 then 0x3972f42e51ed1093972e72711ed1093972e62711ed04e3972e62711ed02f3972e51ed1090d23972d727118f1093972d227120501f3972d22711ed109 else 0x3973172711ed1093973171ed1c71093973162711ed07e3973162711ed07b3973162711ed06e3973122711ed10939730627117c07b39730627116b01f))) else (if block < 8 then (if block < 6 then 0x3bf3972d227101f3973543171ed1093973542d21ed10939734a2e51ed1093973252711ed1093973242711ed04e3973242711ed02f39731727120501f else (if block < 7 then 0x42e2bd2711ed04542e2b12711ed07b4083973231ed1094083972e51ed1093e239731727101f3e23972d227101f3df39731627106e3df3972d127106e else 0x4c02bb2711ed0654ad39727116b1094a84433972710b34a839727116b01f4a339727116b01f49a3972711ed10943b2bd2711ed1094362bb2711ed109)) else (if block < 9 then 0x4c442e2711ed0454c43972711ed07b4c14a839727101f4c13972711ed06e4c04362711ed0454c03972711a20654c03972711670654c02bd2711ed045 else (if block < 10 then 0x4cc2b12711ed0684cc2b12711ba07b4cc2b12711a901f4cc2b127119f06e4cc2b127117c07b4cc2af2711ed1094cb3972711ed1094c939727116b01f else 0x4cc2b32711ed0aa4cc2b32711ed06e4cc2b32711ed0654cc2b22711ed1094cc2b12711ed1024cc2b12711ed0e74cc2b12711ed07b4cc2b12711ed074)))) else (if block < 17 then (if block < 14 then (if block < 12 then 0x4cc2b82711ed1094cc2b82711ed02f4cc2b72711ed0c44cc2b62711ed0aa4cc2b52711ed1094cc2b327120501f4cc2b32711ed1094cc2b32711ed0b3 else (if block < 13 then 0x4cc2bb2711ed07b4cc2bb2711ed06e4cc2bb2711ed0654cc2bb2711ed0504cc2bb2711ed02f4cc2bb2711670654cc2bb1ed1c71094cc2ba2711ed109 else 0x4cc2bb2711ed1094cc2bb2711ed1004cc2bb2711ed0f14cc2bb2711ed0e24cc2bb2711ed0c84cc2bb2711ed0be4cc2bb2711ed0b34cc2bb2711ed0aa)) else (if block < 15 then 0x4cc2c42711ed0aa4cc2c42711ba0aa4cc2c22711ed0c84cc2c12711ed1094cc2c02711ed0aa4cc2bf2711ed1094cc2be2711ed1094cc2bb27120501f else (if block < 16 then 0x4cc2cc2711ed06e4cc2cc2711ed0684cc2cc2711ed02f4cc2cc27119f06e4cc2cc2211ed06e4cc2cb2711ed1094cc2c72711ed1094cc2c52711ed067 else 0x4cc2cc2711ed0e44cc2cc2711ed0cb4cc2cc2711ed0c84cc2cc2711ed0c04cc2cc2711ed0b34cc2cc2711ed07e4cc2cc2711ed07b4cc2cc2711ed073))) else (if block < 20 then (if block < 18 then 0x4cc2d72cc27106e4cc2d72711a91094cc2cf2711ed1094cc2cd27120501f4cc2cd2711ed1094cc2cd2711ed06e4cc2cd1ed1c71094cc2cc2891ed109 else (if block < 19 then 0x4cc2db2811ed1094cc2db27b1ed1094cc2db2791ed1094cc2db27120501f4cc2db2711ed0c64cc2db2711ed0b34cc2db2711ed06e4cc2db1ed1c7109 else 0x4cc2e82db1ed1094cc2e82b11ed1094cc2e22db1ed1094cc2de2711ed1094cc2dd2711ed0734cc2dd2711ed06e4cc2dd2711ed02f4cc2db28b1ed109)) else (if block < 21 then 0x4cc2f42c41ed0454cc2f42c21ed1094cc2f42bb1ed1094cc2f42b71ed1094cc2f42b11ed07b4cc2f22bb1ed1094cc2f12bb1ed1094cc2ef2db1ed109 else (if block < 22 then 0x4cc3062f42d71094cc2f42dc1ed1094cc2f42db1ed1094cc2f42db1ed0c84cc2f42d72cc1094cc2f42d71090aa4cc2f42d71090454cc2f42c41ed0aa else 0x4cc35e2711ed1094cc35d2711ed0e74cc35d2711ed07b4cc35c2711ed1094cc35a2711ed1094cc3302db1ed1094cc32e2bb1ed1094cc3262db1ed109))))) else (if block < 35 then (if block < 29 then (if block < 26 then (if block < 24 then 0x4cc3632711ed1094cc3622711ed0e44cc3622711ed06e4cc3612711ed0aa4cc35f2711ed1094cc35f2711ed0e24cc35f2711ed0aa4cc35f2711ed065 else (if block < 25 then 0x4cc37b2711ed07b4cc3782f41ed1094cc3772f41ed1094cc3761ed1c71094cc3712f41ed1094cc3712e21ed1094cc3701ed19b1094cc36d2f41ed109 else 0x4cc3812711ed1094cc37f2711ed0aa4cc37d2711ed1094cc37d2711ed1004cc37d2711ed0aa4cc37d2711ed0654cc37c2711ed1094cc37b2711ed102)) else (if block < 27 then 0x4cc3882711ed07b4cc3872811ed1094cc38627f1ed1094cc3862711a61094cc3842711ed1094cc3832711ed1094cc3832711ed1054cc3822711ed109 else (if block < 28 then 0x4cc3902711ed02f4cc38f2711ed02f4cc38e2711ed07b4cc38c27b1ed1094cc38a28b1ed1094cc3892891ed1094cc3892711ed0c84cc3892711ed06e else 0x4cc3962711ed1094cc3942741ed1094cc39427120501f4cc3942711ed0b34cc3932791ed1094cc39327120501f4cc3932711ed0b34cc3922711a901f))) else (if block < 32 then (if block < 30 then 0x4cc39712302e01f4cc39712302e01a4cc39712202e01f4cc39712202e01a4cc39712202e0164cc39712202e00d4cc39711b10901f4cc39711010901f else (if block < 31 then 0x4cc39712b01f0094cc39712b01f0054cc39712610901f4cc3971261090164cc3971260aa01f4cc39712410901f4cc39712410900d4cc39712406501f else 0x4cc39712b0aa01f4cc39712b09001f4cc39712b06501f4cc39712b04501f4cc39712b01f01a4cc39712b01f0164cc39712b01f0124cc39712b01f00d)) else (if block < 33 then 0x4cc39712b12801f4cc39712b11901f4cc39712b11601f4cc39712b10e01f4cc39712b10a01f4cc39712b10901f4cc39712b0fa01f4cc39712b0d201f else (if block < 34 then 0x4cc39716b12b01f4cc39715602e01f4cc39714e12b01f4cc39713e12b01f4cc39713e0d201f4cc3971391090d24cc3971391090cd4cc39712e12b01f else 0x4cc3971c712b01f4cc3971ae19d01f4cc3971ae11b01f4cc3971a912b01f4cc39719502e01f4cc39718f12b01f4cc39717516201f4cc39717511001f)))) else (if block < 41 then (if block < 38 then (if block < 36 then 0x4cc3971ed1371094cc3971ed1321094cc3971ed11e0d24cc3971ed11d1094cc3971ed1130d24cc3971ed1121094cc3971c71a901f4cc3971c716b01f else (if block < 37 then 0x4cc3971ed1881094cc3971ed17b1094cc3971ed17a1094cc3971ed1621094cc3971ed15a1094cc3971ed1441094cc3971ed13a1094cc3971ed139109 else 0x4cc3971ed1c004e4cc3971ed1c002f4cc3971ed1c002a4cc3971ed1c00244cc3971ed1b91094cc3971ed1b81094cc3971ed1b31094cc3971ed19d109)) else (if block < 39 then 0x4cc3971ed1c707b4cc3971ed1c706e4cc3971ed1c702f4cc3971ed1c60c84cc3971ed1c50b34cc3971ed1c407b4cc3971ed1c306e4cc3971ed1c0099 else (if block < 40 then 0x4cc3971f01c21094cc3971ed1d51094cc3971ed1cc1094cc3971ed1c91094cc3971ed1c81094cc3971ed1c71094cc3971ed1c70c84cc3971ed1c70b3 else 0x4cc3972051fe1c74cc3972051c701f4cc39720512b01f4cc3971fe1c71094cc3971fe1c701f4cc3971fe12b01f4cc3971f81c71094cc3971f21c7109))) else (if block < 44 then (if block < 42 then 0x4cc39721c1670654cc39721b20501f4cc39721a12b01f4cc3972171ed0564cc39720f20501f4cc39720f1ed04a4cc39720f10901f4cc39720a12b01f else (if block < 43 then 0x4cc3972272261094cc39722220501f4cc3972221ed06e4cc3972211ed06e4cc3972211ed0244cc39722119f06e4cc3972201ed0684cc39721c20501f else 0x4cc39723410901f4cc39722f12b01f4cc39722a1ed07e4cc39722a1ed06e4cc39722920501f4cc3972291ed06e4cc3972291ed0264cc39722917c07b)) else (if block < 45 then 0x4cc3972421ed06e4cc3972421a20aa4cc3972421a20654cc3972411ed06e4cc39724020501f4cc39723f12b01f4cc39723420501f4cc3972341ed095 else (if block < 46 then 0x4cc39724d24c1094cc39724820501f4cc3972481ed0b34cc3972471ed0b34cc3972471ed06e4cc3972471ed02a4cc3972461ed0af4cc39724220501f else 0x4cc39725020501f4cc3972501ed0b34cc3972501ed06e4cc3972501ed02d4cc3972501ba0c84cc39724f1ed0c04cc39724f1ed0b34cc39724f1ed06e)))))) else (if block < 70 then (if block < 58 then (if block < 52 then (if block < 49 then (if block < 48 then 0x4cc39726b25701f4cc3972691ed06e4cc39726725701f4cc39726525701f4cc39725712b01f4cc39725212b01f4cc3972511ed0cb4cc3972511ed0b3 else 0x4cc39727111301f4cc39727111101f4cc39727111001f4cc39727110e01f4cc39727020501f4cc39726f20501f4cc39726e12b01f4cc39726d1ed0b3) else (if block < 50 then 0x4cc39727112e01f4cc39727112b01f4cc39727112801f4cc39727112302f4cc39727111e01f4cc39727111c01f4cc39727111b01f4cc39727111901f else (if block < 51 then 0x4cc39727115602f4cc39727113e01f4cc39727113d01f4cc39727113c01f4cc39727113801f4cc3972711341094cc39727113301f4cc39727112f109 else 0x4cc3972711640244cc39727115f01f4cc39727115e01f4cc39727115d01f4cc39727115c01f4cc39727115b0504cc39727115901f4cc39727115801f))) else (if block < 55 then (if block < 53 then 0x4cc39727116706e4cc3972711670654cc3972711670504cc39727116702f4cc3972711660654cc3972711650654cc3972711640564cc39727116402a else (if block < 54 then 0x4cc39727116f1094cc39727116e1094cc39727116d1094cc39727116c01f4cc39727116b01f4cc39727116a01f4cc3972711691094cc397271168109 else 0x4cc39727117606e4cc3972711760674cc39727117602f4cc39727117501f4cc39727117401f4cc3972711731094cc39727117301f4cc39727117101f)) else (if block < 56 then 0x4cc39727117c07b4cc39727117c06e4cc39727117c0684cc39727117c02f4cc39727117901f4cc39727117900e4cc3972711781094cc39727117701f else (if block < 57 then 0x4cc39727119701f4cc39727119502f4cc39727118107b4cc39727118001f4cc39727118000f4cc39727117f1094cc39727117e01f4cc39727117d07b else 0x4cc3972711a00654cc39727119f06e4cc39727119f0684cc39727119f0674cc39727119f0564cc39727119f02a4cc39727119f0244cc39727119801f)))) else (if block < 64 then (if block < 61 then (if block < 59 then 0x4cc3972711a207b4cc3972711a206e4cc3972711a20654cc3972711a20504cc3972711a202f4cc3972711a10aa4cc3972711a10654cc3972711a00aa else (if block < 60 then 0x4cc3972711a801f4cc3972711a71094cc3972711a61094cc3972711a51094cc3972711a41094cc3972711a31094cc3972711a20b34cc3972711a20aa else 0x4cc3972711af06b4cc3972711af02f4cc3972711ae01f4cc3972711ad01f4cc3972711ac1094cc3972711ac01f4cc3972711aa01f4cc3972711a901f)) else (if block < 62 then 0x4cc3972711b201f4cc3972711b20174cc3972711b101f4cc3972711b01094cc3972711af0b34cc3972711af0ac4cc3972711af07b4cc3972711af06e else (if block < 63 then 0x4cc3972711ba02f4cc3972711b701f4cc3972711b601f4cc3972711b50be4cc3972711b50aa4cc3972711b50654cc3972711b40b34cc3972711b406e else 0x4cc3972711bd01f4cc3972711bc1094cc3972711bb0c84cc3972711ba0c84cc3972711ba0b34cc3972711ba0af4cc3972711ba07b4cc3972711ba06e))) else (if block < 67 then (if block < 65 then 0x4cc3972711d10e24cc3972711d10aa4cc3972711d10654cc3972711d00b34cc3972711d006e4cc3972711bf0c84cc3972711be01f4cc3972711be019 else (if block < 66 then 0x4cc3972711da0aa4cc3972711da0654cc3972711d90b34cc3972711d906e4cc3972711d40e74cc3972711d407b4cc3972711d301f4cc3972711d201f else 0x4cc3972711df02f4cc3972711de02a4cc3972711de0244cc3972711dd0f84cc3972711dd0c84cc3972711dc01f4cc3972711db01f4cc3972711da0f1)) else (if block < 68 then 0x4cc3972711e90c84cc3972711e70b34cc3972711e706e4cc3972711e602f4cc3972711e407b4cc3972711e20b34cc3972711e206e4cc3972711e102f else (if block < 69 then 0x4cc3972711ed02b4cc3972711ed02a4cc3972711ed0264cc3972711ed0254cc3972711ed0244cc3972711ed0224cc3972711ea0b34cc3972711ea06e else 0x4cc3972711ed04c4cc3972711ed04b4cc3972711ed03c4cc3972711ed0364cc3972711ed0354cc3972711ed02f4cc3972711ed02d4cc3972711ed02c))))) else (if block < 82 then (if block < 76 then (if block < 73 then (if block < 71 then 0x4cc3972711ed0594cc3972711ed0584cc3972711ed0574cc3972711ed0564cc3972711ed0554cc3972711ed0534cc3972711ed0514cc3972711ed04e else (if block < 72 then 0x4cc3972711ed06d4cc3972711ed06b4cc3972711ed0694cc3972711ed0684cc3972711ed0674cc3972711ed0664cc3972711ed0624cc3972711ed05a else 0x4cc3972711ed0794cc3972711ed0784cc3972711ed0744cc3972711ed0734cc3972711ed0714cc3972711ed0704cc3972711ed06f4cc3972711ed06e)) else (if block < 74 then 0x4cc3972711ed0864cc3972711ed0854cc3972711ed07f4cc3972711ed07e4cc3972711ed07d4cc3972711ed07c4cc3972711ed07b4cc3972711ed07a else (if block < 75 then 0x4cc3972711ed0ae4cc3972711ed0ac4cc3972711ed0ab4cc3972711ed0a64cc3972711ed09f4cc3972711ed0994cc3972711ed0974cc3972711ed096 else 0x4cc3972711ed0b84cc3972711ed0b64cc3972711ed0b54cc3972711ed0b44cc3972711ed0b34cc3972711ed0b24cc3972711ed0b04cc3972711ed0af))) else (if block < 79 then (if block < 77 then 0x4cc3972711ed0c74cc3972711ed0c64cc3972711ed0c54cc3972711ed0c14cc3972711ed0c04cc3972711ed0bf4cc3972711ed0bd4cc3972711ed0bb else (if block < 78 then 0x4cc3972711ed0e44cc3972711ed0e34cc3972711ed0df4cc3972711ed0cc4cc3972711ed0cb4cc3972711ed0ca4cc3972711ed0c94cc3972711ed0c8 else 0x4cc3972711ed0f64cc3972711ed0f54cc3972711ed0f34cc3972711ed0f24cc3972711ed0e84cc3972711ed0e74cc3972711ed0e64cc3972711ed0e5)) else (if block < 80 then 0x4cc3972711ed1064cc3972711ed1054cc3972711ed1044cc3972711ed1024cc3972711ed1014cc3972711ed0f94cc3972711ed0f84cc3972711ed0f7 else (if block < 81 then 0x4cc3972711ef0dc4cc3972711ef0b34cc3972711ef02a4cc3972711ee0ec4cc3972711ee06e4cc3972711ee0244cc3972711ed1094cc3972711ed108 else 0x4cc3972711f50954cc3972711f504a4cc3972711f30b34cc3972711f306e4cc3972711f106e4cc3972711f00d74cc3972711f00b34cc3972711f006e)))) else (if block < 88 then (if block < 85 then (if block < 83 then 0x4cc39727120001f4cc3972711ff01f4cc3972711fe01f4cc3972711fb0954cc3972711fb04a4cc3972711f90b34cc3972711f906e4cc3972711f70b3 else (if block < 84 then 0x4cc3972712050194cc3972712050174cc39727120500f4cc39727120500e4cc39727120401f4cc39727120301f4cc39727120201f4cc39727120101f else 0x4cc3972712050844cc3972712050414cc3972712050344cc39727120502a4cc3972712050244cc39727120501f4cc39727120501d4cc39727120501b)) else (if block < 86 then 0x4cc39727121601f4cc3972712150f34cc3972712150b34cc39727121506e4cc39727121001f4cc39727120f01f4cc3972712080f84cc39727120508b else (if block < 87 then 0x4cc39727123a0e44cc39727123a0b34cc39727123a06e4cc39727123501f4cc39727123401f4cc39727122d0e74cc3972712190244cc39727121801f else 0x4cc39727125601f4cc39727125501f4cc39727125401f4cc39727125301f4cc39727125201f4cc39727123e02a4cc39727123d01f4cc39727123b01f))) else (if block < 91 then (if block < 89 then 0x4cc39727126101f4cc39727125e01f4cc39727125c0b34cc39727125c06e4cc39727125b0b34cc39727125a06e4cc39727125702a4cc397271257024 else (if block < 90 then 0x4cc3972761ed1094cc3972761ed02f4cc3972751ed1094cc39727420501f4cc3972741ed1094cc3972741ed02f4cc3972731ed1094cc3972721ed109 else 0x4cc39727b1f11094cc39727b1ed1094cc39727b1ed0c84cc39727a1ed1094cc39727912b01f4cc3972781ed1094cc3972771ed1094cc39727620501f)) else (if block < 92 then 0x4cc3972831ed02f4cc3972821ed1094cc3972801ed1094cc39727f1ed1094cc39727f1ed0b34cc39727e1ed1094cc39727d1ed1094cc39727c1ed109 else (if block < 93 then 0x4cc3972891ed06e4cc3972881ed1094cc3972871ed1094cc3972861f71094cc3972861ed1094cc3972861ed07b4cc3972851ed1094cc3972831ee109 else 0x4cc3972911ed1094cc3972901ed1094cc39728e1ef1094cc39728e1ed02f4cc39728d1ed1094cc39728c1ed1094cc39728a1ed1094cc3972891ed109))))))) else (if block < 141 then (if block < 117 then (if block < 105 then (if block < 99 then (if block < 96 then (if block < 95 then 0x4cc39729b1ed1094cc39729a1ed02f4cc3972981ed1094cc3972971ed07b4cc3972951ed1094cc3972941ed0c84cc39729312b01f4cc3972921ed02f else 0x4cc39729f12b01f4cc39729e29c1094cc39729e29a1094cc39729e29a02f4cc39729e13e0054cc39729e1391094cc39729e1381094cc39729e133109) else (if block < 97 then 0x4cc3972d227101f4cc3972d12710b34cc3972d127106e4cc3972ca1ed1094cc3972c929e1094cc3972b112b01f4cc3972aa1ed1094cc3972a91ed109 else (if block < 98 then 0x4cc3972d72710f84cc3972d72710cb4cc3972d72710c04cc3972d72710b34cc3972d727106e4cc3972d71c71094cc3972d51ed1094cc3972d327101f else 0x4cc3972e81ed1094cc3972e41ed1094cc3972e31ed1094cc3972e11ed1094cc3972e01ed1094cc3972d92710344cc3972d927101f4cc3972d72aa109))) else (if block < 102 then (if block < 100 then 0x4cc3972ef1ed0cb4cc3972ef1ed0c84cc3972ef1ed0b34cc3972ee1ed1094cc3972ed1ed1094cc3972eb1ed1094cc3972ea1ed1094cc3972e91ed109 else (if block < 101 then 0x4cc3972f41ed02f4cc3972f41ba0c84cc3972f31ed1094cc3972f22d61094cc3972f21ed0c84cc3972f11ed1094cc3972f01ed1094cc3972ef1ed109 else 0x4cc3972f41ed1094cc3972f41ed0f84cc3972f41ed0cb4cc3972f41ed0c84cc3972f41ed0b34cc3972f41ed07b4cc3972f41ed06e4cc3972f41ed036)) else (if block < 103 then 0x4cc3972f42d72c44cc3972f42d71094cc3972f42d70c84cc3972f42d61094cc3972f42ab1094cc3972f42081094cc3972f420501f4cc3972f41f1109 else (if block < 104 then 0x4cc39731b27101f4cc39731a2710c04cc39731a2710b34cc39731a27106e4cc39730612b01f4cc3973011ed1094cc3972f61ed1094cc3972f51ed109 else 0x4cc39732a1ed1094cc3973291ed1094cc3973281ed1094cc3973271ed1094cc3973261ed1094cc3973201ed1094cc39731f1ed1094cc39731e1ed109)))) else (if block < 111 then (if block < 108 then (if block < 106 then 0x4cc39732e3191094cc39732d1ed1094cc39732c1ed1094cc39732b2d71094cc39732b1ed1094cc39732b1ed0c04cc39732b1ed0b34cc39732b1ed06e else (if block < 107 then 0x4cc3973541ed1094cc3973531ed04e4cc3973531ed02f4cc3973521ed1094cc3973511ed1094cc39733c12b01f4cc39733829e1094cc39732f1ed109 else 0x4cc39735827101f4cc3973573541094cc3973572710f34cc3973572710b34cc3973572710794cc39735727106e4cc3973571c71094cc39735420501f)) else (if block < 109 then 0x4cc3982711ed1094cc39739212b01f4cc39737912b01f4cc3973731ed1094cc3973721ed1094cc39736b12b01f4cc39736a12b01f4cc397358271041 else (if block < 110 then 0x4cc39f2711ed02f4cc39e2711ed1094cc39c2711ed1094cc39b2741ed1094cc39b27120501f4cc39b2711ed1094cc39b2711ed07b4cc39a2711ed109 else 0x4cc3a22711ed0ec4cc3a139712b01f4cc3a12712050094cc3a12711ed07b4cc3a12711a901f4cc3a02711ed1094cc39f27120501f4cc39f2711ed109))) else (if block < 114 then (if block < 112 then 0x4cc3a62711ed0204cc3a52711ed0dc4cc3a42921ed1094cc3a427125701f4cc3a42711ed0d74cc3a32711ed1094cc3a32711ed02f4cc3a22831ed109 else (if block < 113 then 0x4cc3ae2711ed1094cc3ac2711ed1094cc3aa2f41ed1094cc3aa27b1ed1094cc3aa2711ed0c84cc3aa2711ed0b34cc3a82711ed1094cc3a62711ed045 else 0x4cc3b62711ed1094cc3b52711ed1094cc3b32711ed07b4cc3b22711ed1094cc3b12891ed1094cc3b12711ed06e4cc3b02711ed1094cc3af2711ed109)) else (if block < 115 then 0x4cc3bf2711a20aa4cc3bf1ed1c70454cc3bd2f41ed1094cc3bd27f1ed1094cc3bd2711ed0b34cc3b92f41ed1094cc3b92711ed0c84cc3b92711ed0b3 else (if block < 116 then 0x4cc3c239729e1094cc3c02711ed1054cc3c027110901f4cc3c01ed1090d24cc3bf39720f01f4cc3bf39712b01f4cc3bf2f41ed0454cc3bf2711a901f else 0x4cc3c839727101f4cc3c839712b01f4cc3c539702e01f4cc3c52711ed1024cc3c52711ed07b4cc3c52710aa01f4cc3c427110901f4cc3c41ed1090d2))))) else (if block < 129 then (if block < 123 then (if block < 120 then (if block < 118 then 0x4cc3ce2711ed1094cc3ce1ed1c71094cc3cd39727101f4cc3cc39727101f4cc3cb3972710b34cc3cb39727106e4cc3ca3972710b34cc3c939727101f else (if block < 119 then 0x4cc3da3971c71094cc3da2711a91094cc3d53971ed1094cc3d43971ed1094cc3d32711ed1094cc3d23972710b34cc3d22711ed0b34cc3cf2711ed07b else 0x4cc3df2cc27106e4cc3df2711ad1094cc3df2711a61094cc3df27119f06e4cc3dc39727106e4cc3da3973541094cc3da3972710b34cc3da39727106e)) else (if block < 121 then 0x4cc3df3972710af4cc3df39727106e4cc3df3972710684cc3df3972710564cc3df39727102a4cc3df3972710244cc3df3972470b34cc3df39722106e else (if block < 122 then 0x4cc3e039727101f4cc3df3bf2710094cc3df3bd27101f4cc3df3aa27101f4cc3df3972710f34cc3df3972710e44cc3df3972710c04cc3df3972710b3 else 0x4cc3e33971ed1094cc3e239735401f4cc3e239727101f4cc3e239720f01f4cc3e23971c701f4cc3e239712b01f4cc3e22711a901f4cc3e139727101f))) else (if block < 126 then (if block < 124 then 0x4cc3e935d1ed1094cc3e92db1ed1094cc3e83971ed1094cc3e73971ed1094cc3e63971ed1094cc3e53971ed1094cc3e43973571094cc3e43971ed109 else (if block < 125 then 0x4cc3ed3973571094cc3ed3971ed1094cc3ec3971ed1094cc3eb2711ed0e74cc3ea2711ed0e44cc3ea2711ed06e4cc3e937b1ed1094cc3e93711ed109 else 0x4cc3f73971ed0b34cc3f63971ed1094cc3f53971ed1094cc3f43971ed1094cc3f239727101f4cc3f039727101f4cc3ef3971ed1094cc3ee3971ed109)) else (if block < 127 then 0x4cc3fa3931ed1094cc3fa3771ed1094cc3fa2db1ed1094cc3fa2bb1ed1094cc3f93971ed1094cc3f83971ed1094cc3f739720501f4cc3f73971ed109 else (if block < 128 then 0x4cc3fa3971ed0c84cc3fa3971ed0c04cc3fa3971ed0b84cc3fa3971ed0b34cc3fa3971ed07b4cc3fa3971ed06e4cc3fa3971ed04e4cc3fa3971ed02f else 0x4cc3fa3bd1ed1094cc3fa3b91ed1094cc3fa3aa1ed1094cc3fa3972d71094cc3fa39720501f4cc3fa3971ed1094cc3fa3971ed0f34cc3fa3971ed0cb)))) else (if block < 135 then (if block < 132 then (if block < 130 then 0x4cc4003971ed0af4cc4003771ed1094cc3ff3971ed1094cc3fe3971ed1094cc3fc3971ed1094cc3fb3971ed1094cc3fa3df3970b34cc3fa3bf1ed045 else (if block < 131 then 0x4cc40836d1ed1094cc4082bb1ed1094cc4063971ed1094cc4053971ed1094cc4043bf27101f4cc40339727101f4cc4013971ed1094cc4003971ed109 else 0x4cc4083971ed0b34cc4083971ed07b4cc4083971ed06e4cc4083971ed02f4cc4083971a20aa4cc4083971a20654cc4083781ed1094cc4083711ed109)) else (if block < 133 then 0x4cc4083973571094cc4083973561094cc4083973191094cc4083972d71094cc4083972d61094cc4083972141094cc4083971f21094cc4083971ed0c8 else (if block < 134 then 0x4cc40a3971ed06e4cc4093db3971094cc4093971ed0c84cc4083da3971094cc4083da1090aa4cc4083da1090454cc4083bf1ed0454cc4083b61ed109 else 0x4cc40f2b71ed1094cc40e3971ed1094cc40d3971ed1094cc40c39720501f4cc40c3971ed1094cc40c3971ed0b34cc40c3971ed02f4cc40c3931ed109))) else (if block < 138 then (if block < 136 then 0x4cc40f3771ed1094cc40f3711ed1094cc40f3701ed1094cc40f36f1ed1094cc40f36c1ed1094cc40f3261ed1094cc40f2db1ed1094cc40f2da1ed109 else (if block < 137 then 0x4cc4134123971094cc4123df3971094cc41239729e1094cc4103971ed1094cc40f3971ed0ac4cc40f3971ed0674cc40f39712b01f4cc40f3931ed109 else 0x4cc4233971ed1094cc4223971ed1094cc41f3971ed1094cc41e3971ed1094cc41b3971ed1094cc4173971ed1094cc4163711ed1094cc4162db1ed109)) else (if block < 139 then 0x4cc42939727106e4cc4293972710564cc42839727101f4cc4273971ed1094cc4272711ed1094cc4263971ed1094cc4253971ed0564cc4243971ed109 else (if block < 140 then 0x4cc42e2711ed0534cc42e2711a901f4cc42e27119f06e4cc42e27119f0564cc42e27117c07b4cc42c2711ed1094cc42a41f3971094cc4293972710b3 else 0x4cc42f2711ed1094cc42e4271ed1094cc42e39712b01f4cc42e2711ed1024cc42e2711ed0e74cc42e2711ed07b4cc42e2711ed0744cc42e2711ed068)))))) else (if block < 165 then (if block < 153 then (if block < 147 then (if block < 144 then (if block < 142 then 0x4cc43a2711ed1094cc4372711ed1094cc4342711ed1094cc4342711ed02f4cc43227120501f4cc4322711ed1094cc4322711ed06e4cc4312711ed109 else (if block < 143 then 0x4cc43b2711ed1094cc43b2711ed0c84cc43b2711ed0b34cc43b2711ed07b4cc43b2711ed06e4cc43b2711ed02f4cc43b2711670654cc43b1ed1c7109 else 0x4cc4402711ed0674cc43d2711ed0aa4cc43c2711ed1094cc43b41f1ed1094cc43b3fa1ed1094cc43b2f41ed1094cc43b2861ed1094cc43b27120501f)) else (if block < 145 then 0x4cc4482711ed0734cc4482711ed06e4cc4482711ed0564cc4482711ed02f4cc44827119f06e4cc4482211ed06e4cc4472711ed1094cc4422711ed109 else (if block < 146 then 0x4cc44832b1ed1094cc4482891ed1094cc4482711ed0e44cc4482711ed0c84cc4482711ed0c04cc4482711ed0b34cc4482711ed07e4cc4482711ed07b else 0x4cc44927120501f4cc4492711ed1094cc4492711ed06e4cc4491ed1c71094cc44842927106e4cc4484241ed1094cc4483fa1ed1094cc4483df27106e))) else (if block < 150 then (if block < 148 then 0x4cc4522711ed0e74cc4522711ed0b34cc4522711ed06e4cc4522711ed0594cc4521ed1c71094cc4513971ed1094cc4503971ed1094cc44a2711ed109 else (if block < 149 then 0x4cc4552711ed1094cc4542711ed0734cc4542711ed06e4cc4542711ed02f4cc45241f1ed1094cc4523fa1ed1094cc4522f41ed1094cc45227120501f else 0x4cc4653771ed1094cc4652db1ed1094cc4652b71ed1094cc4623971ed1094cc45f4593971094cc45f39729e1094cc45f3971ed1094cc4563971ed109)) else (if block < 151 then 0x4cc4683971ed1094cc4673971ed1094cc46545f3971094cc4654271ed1094cc4653971ed0ac4cc4653971ed0674cc46539712b01f4cc4653931ed109 else (if block < 152 then 0x4cc4703971ed1094cc46c3971ed1094cc4694321ed1094cc46939720501f4cc4693971ed1094cc4693971ed06e4cc4693971ed02f4cc4692b31ed109 else 0x4cc47a2bb1ed0654cc4793971ed1094cc4763971ed1094cc4763971ed0b34cc4733971ed1094cc4723971ed1094cc4723971ed07b4cc4722bb1ed109)))) else (if block < 159 then (if block < 156 then (if block < 154 then 0x4cc47a3971670654cc47a3751ed1094cc47a35f1ed1094cc47a2dc1ed1094cc47a2db1ed1094cc47a2cd1ed1094cc47a2bb1ed1094cc47a2bb1ed0aa else (if block < 155 then 0x4cc47a39720501f4cc47a3971f81094cc47a3971ed1094cc47a3971ed0c84cc47a3971ed0b34cc47a3971ed07b4cc47a3971ed06e4cc47a3971ed02f else 0x4cc47a43b1ed1094cc47a3da3971094cc47a3af1ed1094cc47a3973571094cc47a3973191094cc47a3972d71094cc47a3972ac1094cc47a397239109)) else (if block < 157 then 0x4cc4843971ed0684cc48339727101f4cc48139727101f4cc47c3971ed1094cc47b3971ed1094cc47a4531ed1094cc47a4521ed1094cc47a4491ed109 else (if block < 158 then 0x4cc48839719f06e4cc4883771ed1094cc4882d72cc1094cc4882cc1ed06e4cc4882bb1ed1094cc4873971ed1094cc4863971ed1094cc4853971ed109 else 0x4cc4883971ed0c04cc4883971ed0b34cc4883971ed0994cc4883971ed07e4cc4883971ed07b4cc4883971ed0734cc4883971ed06e4cc4883971ed02f))) else (if block < 162 then (if block < 160 then 0x4cc4883df39706e4cc4883df2cc1094cc4883da3971094cc4883b11ed1094cc4883972d71094cc4883972ab1094cc4883971ed0e44cc4883971ed0c8 else (if block < 161 then 0x4cc48939720501f4cc4893971ed1094cc4893971ed06e4cc4892cd1ed1094cc4892bb1ed1094cc4884481ed06e4cc48843b1ed1094cc4883ea1ed109 else 0x4cc4932db1ed1094cc4923971ed1094cc48f39727101f4cc48c4883971094cc48c47a3971094cc48a3971ed1094cc4894491ed1094cc48943b1ed109)) else (if block < 163 then 0x4cc49c40f1ed1094cc49c3971ed1094cc49c2db1ed1094cc49c2b11ed1094cc49b3971ed1094cc4973971ed1094cc4963971ed1094cc4943971ed109 else (if block < 164 then 0x4cc4a439727101f4cc4a339727101f4cc4a339723401f4cc4a33971c701f4cc4a339712b01f4cc49c4521ed1094cc49c42e1ed1094cc49c4161ed109 else 0x4cc4a83972470b34cc4a839723401f4cc4a839722106e4cc4a839712b01f4cc4a82cc27106e4cc4a739727101f4cc4a639727101f4cc4a539727101f))))) else (if block < 177 then (if block < 171 then (if block < 168 then (if block < 166 then 0x4cc4a83972710c04cc4a83972710b34cc4a83972710af4cc4a839727106e4cc4a83972710684cc4a83972710564cc4a839727102a4cc4a8397271024 else (if block < 167 then 0x4cc4ac3972710b34cc4ab4723971094cc4a848839706e4cc4a84882cc1094cc4a844827106e4cc4a83fa3970b34cc4a83972710f34cc4a83972710e4 else 0x4cc4b23971ed1094cc4b03971ed1094cc4ad47a43b1094cc4ad47a3971094cc4ad47a2bb1094cc4ad3972710b34cc4ad39727106e4cc4ad3971c7109)) else (if block < 169 then 0x4cc4b839702e01f4cc4b639727101f4cc4b639712b01f4cc4b54883971094cc4b539727106e4cc4b43972710b34cc4b439727106e4cc4b339727101f else (if block < 170 then 0x4d63972711ed1094d34cc39712b01f4d339727116b01f4d03972711ed1094cd3972711ed1094cc4c939712b01f4cc4bc39729e1094cc4bb3971ed109 else 0x4dc43b2711ed1094dc3972711ed1094dc2bb2711ed1094db3972711ed1094da3972711ed1094d83972711ed0c84d82b12711ed0aa4d82b12711ed065))) else (if block < 174 then (if block < 172 then 0x4f04cc4883971094f04cc39727106e4f03972711ed06e4eb4cc39712b01f4e94cc39712b01f4e92bd2711ed0aa4de3972711ed1094dc47a3971ed109 else (if block < 173 then 0x4fd4cc3971ed1094fd4cc2db1ed1094fc4cc3971ed1094fb4933971ed1094fb3972e21ed1094fa4cc39712b01f4f44cc3971ed1094f13972711ed109 else 0x5014cc3972710b35014cc39727106e5014cc3971c71095004cc39727108b5004cc39727101f4ff4cc3971ed1094fe4cc3971ed1094fd4cc4521ed109)) else (if block < 175 then 0x5044cc3971ed1095034cc4a339701f5034cc39720501f5034cc3971ed1095024cc47a3971095014cc47a3971095014cc3972710e45014cc3972710c6 else (if block < 176 then 0x5103972711ed10950f4cc2711ed10950e4cc3971ed10950b4cc39729e1095094cc39712b01f5064cc3971ed1095054cc3971ed0995054cc3971ed02f else 0x5114cc2711ed0c85114cc2711ed07b5114cc2711ed0745113972f41ed1095113972711ed1095113972711ed0c85113972711ed07b5113972711ed074)))) else (if block < 183 then (if block < 180 then (if block < 178 then 0x5184cc3971ed1095174cc3971ed1095134cc2711ed1095123972711ed10951150e4cc1ed10951150e3971ed1095114cc2f41ed1095114cc2711ed109 else (if block < 179 then 0x51a4cc3971ed06e51a4cc3971ed02f51a4cc39717c07b51a4cc2db1ed10951a4cc2bb1ed10951a4cc2b11ed07b51a3972e21ed1095194cc3971ed109 else 0x51a4cc3971f710951a4cc3971ed10951a4cc3971ed0e751a4cc3971ed0c851a4cc3971ed0b351a4cc3971ed08651a4cc3971ed07e51a4cc3971ed07b)) else (if block < 181 then 0x51a4cc43b1ed10951a4cc42e1ed07b51a4cc3da39710951a4cc39735710951a4cc39730210951a4cc3972d710951a4cc39722d10951a4cc39720501f else (if block < 182 then 0x51e4cc43b1ed10951e4cc3971ed10951e4cc3971ed07b51e4cc2bb1ed10951d4cc3971ed10951b4cc3971ed10951a5114cc1ed10951a5113971ed109 else 0x52451a4cc3971095234cc3971ed1095224cc3973571095224cc3971ed07e5224cc3971ed07b5224cc3971ed06e5214cc3da39710951f4cc3971ed109))) else (if block < 186 then (if block < 184 then 0x52e4cc2f41ed10952e4cc2db1ed10952d4cc3971ed10952c4cc3971ed10952b4cc3971ed1095284cc3971ed1095264cc3971ed1095254cc3971ed109 else (if block < 185 then 0x53a4cc39727101f5394cc3972710845394cc39727101f5354933971ed1095353972f41ed1095353972e21ed1095304cc3971ed10952e4cc35d1ed109 else 0x53b4cc48839710953b4cc47a39710953b4cc3972710e753b4cc3972710c053b4cc3972710b353b4cc39727107e53b4cc39727106e53b4cc3971c7109)) else (if block < 187 then 0x53f4cc39727106e53e4cc39727101f53d4cc3971ed10953c51e4cc39710953c51a4cc39710953c4cc47a39710953b51a4cc39710953b51a4cc39707b else (if block < 188 then 0x54f51a4cc39710954e4cc3971ed1095484cc39712b01f5484cc2f42d710954553b51a4cc3975424cc39729e1095414cc3971ed10953f4cc3972710b3 else 0x5514cc3971ed1095504cc3971ed109))))))))
private def f4Key (i : Nat) : Nat := readPacked f4KeyBlocks 15 i
private def f4CutsBlocks (block : Nat) : Nat :=
  (if block < 94 then (if block < 47 then (if block < 23 then (if block < 11 then (if block < 5 then (if block < 2 then (if block < 1 then 0x800001034c600000010000001027c60000000080400002546000000008040000254600000000804000025460000000080400002546000000008040000254600000000804000025460 else 0x20000000000400156a000400088000010a54600000000800000024ce80000080000000008ee00000000c00000204ce80000000800001034ce000000000000c00208e80000000c00000206c68) else (if block < 3 then 0x8100000205e000000008000000082e10000000800000034ce00000000800040020de800000000040c002aca000000008000400209e800000000000c102a76000000008100000244e8 else (if block < 4 then 0x88000002244e00000000800000224ce80000000800000000ef80000000804000000ef000000008000002154c00000000800000234ce000020008100000210680000000800000024ce8 else 0x4000000800000204ce80000000800000234ce04000000800000004de80000000004000026da040000008000000048f84000000800000204ce800000080000400046a00000000800000435460))) else (if block < 8 then (if block < 6 then 0x1800000809a600000000800000224ce80000000800000024ce800000008000002244e84000000800000204ce80000000810000200ce80000000804000201ce04002000800000220068 else (if block < 7 then 0x35c202000008000000217c600000000800000234ce000000008000002344e0000000000005432106000000000000502210600008000000040028d600000000800000034d20 else 0x10000001027c600000000800001034ce00000001800000034c60004000080000022106000400000000512a10644000000800000004ce800000008000000066f80000010800000234460)) else (if block < 9 then 0x1000000000023442000000080040480064a44000000c0000422006040000008040000200e8001000080000001c6301000000000000027c600000000000000027c680000000810000016620 else (if block < 10 then 0x800000001f874000800800001020ec640000000000000335464000800000000001ce64000000800008021dca44000000c00000206c604000000c000102048c80040000800000221060 else 0x4008000400340f0400000080004022686000400008000000270704000000800048226a40000000880002401d464000000800000021fc64000000800000021fc640010008000000607c64)))) else (if block < 17 then (if block < 14 then (if block < 12 then 0x4000000c00000206c600000000c00010203c6000002018000080246c000000008000003201e040000008000802206e0400000080008422006040000008000402268600000000800040326860 else (if block < 13 then 0x4000207e604000000800001224860000000080000002546000100008000000254600000000804000201c600000000800000025460000000080000020ee604000000800040226860 else 0x4000000c00000206c6000000008440200214400000000800000217c8000000000000200174600000000800200306c6000000108000000254a000000008040001042700000000800000034460)) else (if block < 15 then 0x200000800000124ca00000400000010124ca200000000000001254e040000000000001244e000100000000002244e04000000c00000206c604000000000080604ce04000001800005220060 else (if block < 16 then 0x40000008000402248e0002800000000023e8a000000408000802012e00000000800000010ae040000008000402248e05000000800000204c604000000c00000204ce040000008000480248d0 else 0x40000008000402248e000000008000403248e000000008010401048f040000008000402248e000000008000403248e040000008000402248e0002000000000023eca040000008000402248e0))) else (if block < 20 then (if block < 18 then 0x80008000402348a00000000a00000034ce04000000c00000204ce040000018000052200604000000c00000204ce040000008000402248e00000000800000234ce040000008000402248e0 else (if block < 19 then 0x4000000800000204cc24000008800000204cc040000008200102206c0600200080200822044000000088000401048d000000088000401048d040000088000400048d00000008800000205cc0 else 0x2000000000008204cc00000021000088204cc400000008000002004d44000000c00000204ce04000000c00000204ce040000008000402248e00000000c00000001cf04000000800008224cc0)) else (if block < 21 then 0x2000018000000046b00200020810000004cf00000000800000206e640000008800000206c640000029000000206c640000000800000206e64000000080000020ee60000000880000020ccc0 else (if block < 22 then 0x8000000224ca00000008800000224ce00000009800000204ca00000208800000204c810000000800080220ca10100000000000024cb301000088000000044f10200000800000024eb0 else 0x4000000800000004278000000000c00020fc60000000000400022b6604000000800000204c684000000800000204c684000000800000204cc24000000c00000206c6000000018000002004d0))))) else (if block < 35 then (if block < 29 then (if block < 26 then (if block < 24 then 0x4000000800000204ce840000008000000048f840000008000000048f80200000800000124ca04000000800000204c68000101080000002544000000008000000344600000000800000025460 else (if block < 25 then 0x10000000400022f0600000008800000224ce00000009800000224ce00000008800000205cc00000009800000224ce000000008000002004d40000001808000204c822100000800000204ce0 else 0x4000000800000204c680000000800000124ca14000000800000204c680003000800000035040000000080000003446000000008000000254604000000800000204c68000000080c12400d060)) else (if block < 27 then 0x20fc6c4000000800000204cc840000008000000048f80000000800000010ae04000000800000204ce84000000800000204ce84000600000000004ce04000000800000204ce8 else (if block < 28 then 0x100008040002014e000000408040002018e0000002000400020b6604000000800000204ce84000000800000204cc840000008000000048f800000008000001048f840000008000000048f8 else 0x4000000800000204ce840000008000002206e8400040080000022006800180008040001000f040000008000002206c8400280080000022044800180008040001000d00000400804000125424))) else (if block < 32 then (if block < 30 then 0x180000002146000000408040000154600000040804000025040000804080000001144000000408000000344c000000408000000254c00100000800000000a610000002800000008a60 else (if block < 31 then 0x804000035460000000080400002546000000008000000082e11000000802100008a6000000008000000340e000000008000000082e1000000080004000cae100000008000000250e0 else 0x8000000344600000000800000025460000000080000002546000000008000000344600000800804000035460000000080410002546000000018000100254600000001800040025460)) else (if block < 33 then 0x801804000025460000000080c0000254600000000c000000354600000000800008035460000000180400002546000000008000000082e100000018000000214600000000800000015460 else (if block < 34 then 0x80000002546000000008040000254600000000804000024460100000080000022886001010008040012210600000000800000215cc0100084080200000c2600000000804000025460 else 0x8040000054600000000a040012210e00080000a0000022006100000008000000344600000000804000025460000000080000002546000000008040012210e40080002800000220064)))) else (if block < 41 then (if block < 38 then (if block < 36 then 0x18000002200e400000018000002200e40000000800000215cc020000008020002006a00000000800000215cc000000004022002006e000000008000000344600000000800000025460 else (if block < 37 then 0x2000000800000004ce40000000800000234ce00000000800000234ce00000000800000234ce00000000800000234ce02000000800000004ce4000100080000021466000008000020002200e4 else 0x40800000018cc00000040800000018cc00000040800140018cc00000040800040019cc00000000800000234ce00000008800000224ce00000000800000234ce00000000800000234ce0)) else (if block < 39 then 0x4000226ca000080008000012248e00000000804000201ce00010000801000204ce000000018001002248e00000000004000226ca000080008000012248e00000040800000018cc0 else (if block < 40 then 0x80080000001c8d02000000000008224ca00000020c00000204ce000080008040002248e000000218000000048f00000000800000234ce00010000801000204ce000000008041002248e0 else 0x82000804004221060000200080400122106420800008000002200640002000000004008670000000080400002146000000008040000214600000000800000234ce00000000800000234ce0))) else (if block < 44 then (if block < 42 then 0x8000000254604000000820004220060008000080000020446400000018000001048f0000200480000022006800000008100000205e000000008000000082e12000000800000025460 else (if block < 43 then 0x80000080000001ccc0400000082000422006040000008200000048f040000008200000048f000000408040002018e00000000800000010ae0002000800000023d8a04000000820004220060 else 0x8000000082e10000000c000000354604000000800000204ce840000008000000048f8200a000000008321420000800000000922c8a02000000000008000eb00000008000000235ca0)) else (if block < 45 then 0x20000008000020042700000000800000034460000000080000002546000000008000030042702000000800006220060008000180000020446000020008000002a006400000008000000614e0 else (if block < 46 then 0x80000080000001ccc0200000080000622006000000008040001048f000000018000001048f000000008000030048f000000618000002008e000002018001000048f02000000800006220060 else 0x20004000022a006000000004000001049f000000004000422248e00000020400000200de00000000880000304ce040000008200000048f000000008040001048f040000008200000048f0)))))) else (if block < 70 then (if block < 58 then (if block < 52 then (if block < 49 then (if block < 48 then 0x40000120046440000008000000048f800000018008002014a40002001800000200064000000180000020046420800008000002200640000000800000384ce000000008040001048f0 else 0x10000008000002280e000000008000000254600000000804000005460000000080000823546060020004000002200602002000800100321420200000080000020046400000018000001048f0) else (if block < 50 then 0x200080400002146000000008040000054600000801c0000022546000000008040002014e010000008000002280e000000008000000344600000000804000005460000000080c004025460 else (if block < 51 then 0x8000000054e210020008000002280600000000800000038c60000000180000002146000000008060003204c0100000080000020c4e010000008020002284c0100000080000020c4e0 else 0x800000008e601000000a000002200e0000000080000003446000000008000000254600000000800000125460001000080000002546000020808000002200680000000810000024462))) else (if block < 55 then (if block < 53 then 0x4000000800000004278000000080000002546000100008000000254600000000804000201c60000001000004002d42000400008000000276400000000800000008e600000000800000008e60 else (if block < 54 then 0x100086784000000800000204c684000000800000204c6840000008000002204680000000800000025460004000100001002506000000000000100086780000000000010008678 else 0x40000008000000048d840400008000000048d00000000804000201ce040000008000002200e800000008000010250e000000000000040086f000000018000000214600000001a00000024460)) else (if block < 56 then 0x8000000235ca0100000000004022c8e0002000800000023d8a01000000000040000eb0400200080000022006840020008000002204684000000800000204ce84002000802000220448 else (if block < 57 then 0x88000002546000000008040000054e00000000004000226ca0400200080000022006800020000000413314604000000800000204ce800020080000012354600000000004000226ca0 else 0x80108000000266400000000800000010e60000000000000001ae200000110800000020e440000000800000010e600000000800000010e600000000800000010e600002000880000228060)))) else (if block < 64 then (if block < 61 then (if block < 59 then 0x4000207e601000000a00000004270000000080000002546000100008000000254600000000804000201c60000000000001002446200080000000100244600000200800800034640 else (if block < 60 then 0x4018000040251600000000800000010eb00000000200100000eb01000000a00000204c601000000a00000204c600000000800000010eb000000008040001042700000000800000034460 else 0x10a000000048d00000000804000201ce01000000a000002200e000000008000001340e000000002000040006f0000000180000002146000000008040003204600000000800000034460)) else (if block < 62 then 0x1002000a000002200601002000a0000022046000020008060003204401000000a00000204ce000000008040001048d000000008000001148d00008000000000216c841000000a000000048d0 else (if block < 63 then 0x10201ce240000008000002200e800000008000011244600000010800800025420000000080000003446000000008000000254600000001800100008e200028000800000000e60 else 0x20008800003044600000000a80000204ce00000000880000304ce0000440000001000467000000008040001048f000004000000102208e20000000000010022cb00000000a800000048f0))) else (if block < 67 then (if block < 65 then 0x1010800000025440000000080000003446000000008000000254600000000002040018c600000000002040018c600000000880000304ce00002000a800002200600002000200011220062 else (if block < 66 then 0x80000003446000000008000000254600000000806100008c200000000800000025c6c0000000000000234ca20000008000000235ca040000008000002200e80000000100001015460 else 0x8000000154e000000008000000082e100000008000000082e10004400000010004670000440000001000467040000008000002200e8000000080000022542c0001001800800025400)) else (if block < 68 then 0x44000000100046700000000800100018e200000000a00000010e6010000000000100054e00000000000000a34ca00000002800000008e600000002800000008e6001000008000000154e0 else (if block < 69 then 0x408040002018e000000408040002018e00000000804000201ce00000000000000012eb000000408040002018e000000408040002018e00800000800000018c600800000800000018c60 else 0x810000200ce80000000004000002eb00000000800000201ce80000000810000200ce800000408100002008e80000000804000201ce00000000804000201ce00000000804000201ce0))))) else (if block < 82 then (if block < 76 then (if block < 73 then (if block < 71 then 0x8040001048f000000008040001048f000000008040001048d000000008040001048f000000008040001048f0000800100000023e8a000000008040001048d00000000810000200ce8 else (if block < 72 then 0x2800000000023e8a040000008000000048d840000008000000048f8002800000000023e8a040000008000000048d8000000000000002f89c40000008000000048f80000000804000304ce0 else 0x40000008000000048f8000800000400022e8a00010200001000206ca04000000800000204ce840000008000000048f84000000800000204ce80000000000000236ca040000008000000048f8)) else (if block < 74 then 0x804000201ce000000408040002018e04000000800000204ce84000000800000204ce80000000004000226ca04000000800000204ce80000000004000226ca00000000804024004ca0 else (if block < 75 then 0x8040001048d000000008040001048d000000008040001048d000000008040001048f00000000810000200ce80000000800000201ce80000000800000201ce80000000800000201ce8 else 0x804000304ce00000000804000304ce00000000804000304ce000000008040001048f000000008040001048f000000008040001048f000000008040001048f000000008040001048f0))) else (if block < 79 then (if block < 77 then 0x40008000241044e000000008000001048f800000008000001048f84000000800000204ce840000008000000048f840000008000000048d840000008000000048f840000008000000048f8 else (if block < 78 then 0x40000008000000048f8000800000400022e8a040000008000000048f80000000800000304ce80000000800000304ce80000000800000304ce80000000800000304ce80000000800000304ce8 else 0x4000000800000204ce840000008000000048f840000008000000048f840000008000000048f84000000800000204ce80000000004000226ca00000000804024004ca00000000004000226ca0)) else (if block < 80 then 0x40040000040240044e040040000040240044e00000000004000226ca00000000804024004ca00000000804024004ca04000000800000204ce84000000800000204ce840040000040240044e0 else (if block < 81 then 0x804024004ca000000008040001048f0000004080400000166040040000040240044e040000008000000048f800000408040000016604000000800000204ce84000000800000204ce8 else 0x40000008000002044e840000008000002044e84000000800000004c784000000800000004c7840000008000000048f84000000800000204c680000000804000104c704000000800000004c78)))) else (if block < 88 then (if block < 85 then (if block < 83 then 0x8400002314604000000840000030460000000180000002146000000008000003044e840000008000002044e80000000800000104c784000000800000004c7800000008040001048f0 else (if block < 84 then 0x40020000000112200624002000800000220468000200000004133146040020008000002204680002000900000015060000200080000013406040000010400002004680002000800001025060 else 0x40020008000002200684002000800000220068400200080000022006840020408000000000784002040800000000078400200080000022006840020000020150100600002000802005111460)) else (if block < 86 then 0x40000008000042200684000000800000004c780000000804000104c704000000800000004c78100000080000422806000000008000000154604000000800000204ce84002000800000220068 else (if block < 87 then 0x4000000800000004c780000000804000104c704000000800000004c78100000080000422806000000008000000154600000000004000226ca000000004000482054440000000000055021064 else 0x8000010204640000001800000020464000000080400002146000020008040000050600002000804001221064000000080010021554000000008040042210644000000800004220068))) else (if block < 91 then (if block < 89 then 0x1015460000000180000001542400000008041002248e000080008000012248e000000018001002248e000080008000012248e000000008001400154d000000008000400154d4 else (if block < 90 then 0x40000008000002206e800000008040002016e04000000800000204ce8400200080000022006840000008000002206e800000008040002016e040000008000002206e84000000800000204ce8 else 0x4000000800000204ce84000000800000204ce84000000800000204ce84000000800000204ce80000000804000225060000180000002000027440000008000002206e84002000800000220068)) else (if block < 92 then 0x40000008000000206e860000005020000004e04000000800000204ce84000000800000204ce840000008000000048f80001000008000000e344000000800000204ce840000008000002206e8 else (if block < 93 then 0x40000008000000048f8000000040000000067c40000008000002206e84000000800000204ce84000000800000204ce80000000004000226ca04000000800000204ce840000408000000006e8 else 0x100000002000067440008001020000200e040000408000000006e800000008040001206e040000001080000244a04000000800000204ce84000000800000204ce84000000800000204ce8))))))) else (if block < 141 then (if block < 117 then (if block < 105 then (if block < 99 then (if block < 96 then (if block < 95 then 0x2000000900000004ce400000018000002004e44000000800000204ce80000000004000226ca04000000800000204ce80000000800000304ce810000009000000288604000000800000020ce8 else 0x400000094000002006808000008040000058e0080080080000001c8c00000800804000001260400180080000000484840008408000000048e840000408020000002e840000408020000002e8) else (if block < 97 then 0x8000000254600000000800000008e600000000800000008e600000008800000024ce00400808800000004ae000000088000000354600000000800000234ce00000000800000234ce0 else (if block < 98 then 0x800000234ce00000000800000234ce000000008001402348e000000008001402348e000080008000402348e00000000800000234ce00000020c00000204ce000000018000003210e0 else 0x2000000000008224ca00000000400000000ef40000000800000206e6400000008000402248e41010000800000204e600002000a1000122006000020018000003210600000000800000234ce0))) else (if block < 102 then (if block < 100 then 0x800000234ce00010000801000204ce000000018001002248e00000000800000234ce00000000c00000224ce00000000420002204ce00000000800000206e6400000008000402248e4 else (if block < 101 then 0x8800000000ef000044000000100046700000000800000234ce00000000800000234ce00000000801000304ce00000000800000234ce00000008800000224ce00000000800000234ce0 else 0x8800000224ce00000008800000224ce00000008800000224ce00000008800000224ce000000018001002248e00000001000000226ca000000008000012248e40000008800000000ef0)) else (if block < 103 then 0x8800000224ce00000008800000224ce00000008800000224ce00000008800000224ce00000008800000224ce00000008800000224ce020020008000002200640000008800000224ce0 else (if block < 104 then 0x40000018000052200604000000800040224c600000000800040324c604000000800040224c6000000008000004354600000000800000234ce00000008800000224ce000000018000002206f0 else 0x4000000c00000204ce00000000c00002204ce00000000c00002204ce000000004280000006340100000008000000eb04000000c00000204ce02000000000008224ca00000000420000000674)))) else (if block < 111 then (if block < 108 then (if block < 106 then 0x4000000c00000204ce04000000c00000204ce04000000c00000204ce00000000800000234ce04000000c00000204ce040000008000402248e000000008000403248e040000008000402248e0 else (if block < 107 then 0x800000224ce80000040810000000ce80000040804000001ce00000000800000224ce80000000800000224ce800000008040000054640000800800000014ae04000000c00000204ce0 else 0x20020008000002200640000000800000234ce000000018001002248e000000018001002248e000080008000012248e000080008000012248e00000000800000234ce0000200080000022006c)) else (if block < 109 then 0x6000000000000214ce00000000804100025460000000080c0000254600000000800000034ce00000000800000034ce0000000080400002946020000008100000210602002000800000220064 else (if block < 110 then 0x8040002016e040180008009002000684000000800000204ce850000010000002206e0600200000000023006060000000000002306e000000000040002226b040000008000002206e8 else 0x6000000000000014cf0000000080400002556000020008001452340200000000000000a30670000040080000022016060000000000002306e0400200080000022006840000008000002206e8))) else (if block < 114 then (if block < 112 then 0x8008008106300000000800000004e724000040800000004ce8000004180000020046040000008000000048f860000000000000106f020000000000000116f040000400000080006e8 else (if block < 113 then 0x4000000800000204ce86000000000800604c6000000080000008046f440000200100000044e000000000000001254e000000010000001310e040000000000001244e00000000800800810630 else 0x400000000080012446040000200080001044c00000000000000a34c604000000800000204ce84000000800000204ce840000008000000048f840000008000002206e84000000800000204ce8)) else (if block < 115 then 0x800800924c2000000008008008146300000028800000000ef040080200100000004e000080000001001210e000000008000002046e400000000000001056e000081008040001010e0 else (if block < 116 then 0x8008040000058e06000000000000214ce000000000000002380e12000000000000215cc00000001800000901a600000001800000901a6000000018008008046300000400800000800270 else 0x800000035462000000080400002546200000008000000354220000000800000224c620000008000000227c60000000080000022446210000008000002280e00000000800000215cc0))))) else (if block < 129 then (if block < 123 then (if block < 120 then (if block < 118 then 0x4000000800000204ce80000000800000234ce0000000180000432106000000080000042354600000000004040220c601000000000040220c60000000080004000cae00000001800004321060 else (if block < 119 then 0x800000234ce00000000800000134ce020000208000000048f02000000800000224ce04000000200000000ee00000080800100010aa00000000200100100ae00000000000000237c60 else 0x80008000402348a00000000a000400348e00000000800000224ba00008000800000014e240000000800040225c600000000800000234ce000000008040001048f000000008000402258e0)) else (if block < 121 then 0x400000010220d200008000800040234c200008000000000236c200008000800040234c200000040800100210720000000080004021163000000008001002309a000080008000402348a0 else (if block < 122 then 0x18000000214600000000800900232920000000080010022036000080010000802312600000000800100230d200008000800040234c200000000800100230d200000000800100230d20 else 0x4000000000ef00000000804004221064000000180000432106000800008040003210600000000804004221064008000080400032106000004018000003210640000000840000230460))) else (if block < 126 then (if block < 124 then 0x20400008204ca42000000000008204cc000000014000002200e40000000800000234ce02000000000008224ca01010000800000204e6010000004000000006741000000400000000674 else (if block < 125 then 0x100000008000000eb00000004008000000eb020008008000022048e00000000000000234c6240000008000000048f840000008000000048f820000200000080048b42000000000008204cc0 else 0x8040001048f00000000c00000224ce00100000800000204c610100000800000204c610000000804000220464000200080000022006c000000040800080063400000040000200006f0)) else (if block < 127 then 0x10180008000002084c0000000880000020ccc0000000880000020ccc0000000080000020ee600000000800000234ce00000000800000234ce020020008000002200640000000800000234ce0 else (if block < 128 then 0x10000801000204ce000000008001012248e00000000800000234ce000000018001002248e00000000000000236ca000080008000012248e00000000800000010ef00000000800000010ef0 else 0x8000800000010ef000080008000002006e400080000000008186f00000000800000234ce020020008000002200640000000800000234ce000008008000002348e00000000800000234ce0)))) else (if block < 135 then (if block < 132 then (if block < 130 then 0x4018000002248e00000009800000204ca00000000800000234ce00000008800000224ce00000000800000234ce00000008800000224ce00000000800100230d200000000800800814630 else (if block < 131 then 0x2100000800000204ce00000000800000206e6400000018080002200a400000014000002200e4000040080000080027000000008000000344600000000800000234ce00000008800000224ce0 else 0x8040001048f00000000004000226ca000080008000012248e00000000804000201ce00000000800000034460000000080000002546000180008000002304e000180008040002014c0)) else (if block < 133 then 0x800000234ce00000000800000234ce00000000800000234ce00000000800000234ce00000000800000234ce00000000800000234ce00000000800000234ce00000000800200304ce0 else (if block < 134 then 0x80008000012248e00000008800000224ce00000000801000224ce00000000800000234ce00000000800000124ca101000008000000144b100000008008008146300000000800800134c60 else 0x808000206c4620000008020202200640000008800000224ce020020008000002200640000000800000234ce000000018001002248e00000000800000010ef000180018000002104a0))) else (if block < 138 then (if block < 136 then 0x1808000204c820000001808000204c820000001808000204c820000001408000204c822000000808000204cc20000000800000224c920000001808000204c820000001808000204c82 else (if block < 137 then 0x14080200001c8c000001008000002301a000001408020000058e800000008000000006750000001808100004872000002080000902487400000008000000354460000001808000204c82 else 0x800000234ce00000000800000234ce00000000800000234ce00000008800000224ce00000000800000234ce00000000800000234ce00000020400088204c800000020400088204c80)) else (if block < 139 then 0x8000000040228c600008000000040228c6000000000000543210600000000800000010eb04000000800000204cc80000000800000234ce000080018000002248e00000000800000234ce0 else (if block < 140 then 0x800100000023e86000000008000002244600000000800000000e700000000800000000e700000008000000224ca04000000800000204ce80000000800000234ce00008000000040228c60 else 0x4000000800000204ce80000000800000000ed000000008000004354600000000800024004c600000000000000226c600000000000000226c600000000000000226c60002800000000023e860)))))) else (if block < 165 then (if block < 153 then (if block < 147 then (if block < 144 then (if block < 142 then 0x4000000800000204ce86000000000000604c604000000800000204ce80000000804000201ce040020008000002200684000000800000204ce840000008000000048f86008000000000010270 else (if block < 143 then 0x4000000800000204ce80000000800000304ce800000008040001048f00000000004000226ca040000008000000048f80000000804000201ce000000008000000254600000000800000234ce0 else 0x40000008000000048d800000008000001254a84000000800000204cc80000000800000234ce00000000800000234ce00000008800000224ce04000000800000204ce84002000800000220068)) else (if block < 145 then 0x4000000800000204ce840000008000000048f800000008040001048f00000000804000201ce00000000800000010e6040000008200000048f04000000800000204ce84000000800000204ce8 else (if block < 146 then 0x4000000c00000204ce04000000800000204ce840000008000000048f80000000800000304ce840000008001002048e800000008041003048e04000000800000204ce80000000004000226ca0 else 0x40020008000002200684000000800000204ce840000008000000048f80000000800000234ce00008000000040228c600000000800000234ce00000000800000234ce00008000800040234c60))) else (if block < 150 then (if block < 148 then 0x4000226ca000000008040001048f040000008000000048f800000008040001048f00000000800000234ce00000004000000000ef0100000040000000067440000008000000048f8 else (if block < 149 then 0x4000000800000204ce84000000800000204ce840000008000000048f80000000804000201ce00000000800000234ce00000000800000234ce00000008800000224ce04002000800000220068 else 0x4000000000008204cc04000000000008204cc04000000800008206c404000000c00000204ce00400040002000005ae00400140802000014ae000000018000002200e40000000800000224ce8)) else (if block < 151 then 0x4000000c00000204ce02000000802000000274000000000000001c8e04000000000000214cc000000008000481048704000000800048004870000000040000103544040180000000082004c0 else (if block < 152 then 0x40000000067500002008100000006314000000c00000204ce060020008000002200604000000c00000204ce040000008000402248e00000000c00000001cf04000000800040226860 else 0x8000000254604000000c00000204ce04000000c00000204ce000000008000403248e04000000c00000204ce04000000c00000204ce00000000004000226ca04000000c00000206c60)))) else (if block < 159 then (if block < 156 then (if block < 154 then 0x8000000254604000000c00000206c604001000c00000204c604000000c00000204ce04000008800000204cc04000000c00000204ce04000000c00000206c600000000800000034460 else (if block < 155 then 0x60020008000002200604000000c00000204ce04000000c00000204ce00000000800200304ce000000008040001048f00000000004000226ca040000008000402248e00000000804000201ce0 else 0x4000000c00000204ce00000000800000234ce04000000c00000204ce00000000800000234ce04000000c00000204ce00000000800000234ce00000000800000234ce04000000c00000204ce0)) else (if block < 157 then 0x2800000000023e8a000000028000002200e4000000080000002546040000008000402248e02000000000008224ca04000000c00000204ce04000000c00000204ce04000000c00000204ce0 else (if block < 158 then 0x800000010e604000008800000204cc00000000800080230ca040000008000402248e04000000c00000206c604000000c00000204ce04000000c00000204ce04000000c00000204ce0 else 0x40000008000402248e000000008000403248e00000000c00000001cf04000000c00000204ce00000000000000236ca04000000c00000204ce040000008000402248e00000000c00000001cf0))) else (if block < 162 then (if block < 160 then 0x8000800040234c2000000008001002309a00000000800000234ce04000000c00000204ce00000000800000234ce00000000800000234ce04000800c000002048e00000000801000304ce0 else (if block < 161 then 0x60020008000002200604000000c00000204ce040000008000402248e04000000c00000204ce04000000c00000206c6040000008000402248e04000000c00000204ce04000000c00000204ce0 else 0xa204cc000000018000020048f020020008000002200640000000800000234ce00000000800000234ce040000008000402248e04000000c00000204ce04000000c00000204ce0)) else (if block < 163 then 0x20800000224cc40000001800000000eb000000018000002004d001000210000002204d40000000400000800eb00000000c00002204ce00000000c00002204ce00000221800000002e30 else (if block < 164 then 0x4000000840000220460400000000005522006000800000000502a0064000000000005502106420800000000502200640000001800000000eb00000000800000000ed00000000000000224cc4 else 0x403208e0000000100001002706040000000000402208e0000000100001002706040000000000402208e0000000000005502126000000010000543200600000001800000021460))))) else (if block < 177 then (if block < 171 then (if block < 168 then (if block < 166 then 0x4000000000040220c600000000000040320c600000000000040320c604000000000040220c60002000000000023bc200000000000040320c6000000400000402016600000040000040201660 else (if block < 167 then 0x800040324c604000000c00000204ce04000000000040220c6040000000000402208e04000000000040220c600000000000040220c644000000000040220c604000000000040220c60 else 0x800000234ce01010000800000204e604000000c00000204ce04000000c00000204ce04000000c00000206c6000000008040001048f040000008000402248e00000000800000234ce0)) else (if block < 169 then 0x354600000000c000000354600000000c000000354600000000800000010eb00008000800000014ae00000000000040320c600000000200040220c600000000000004334460 else (if block < 170 then 0x80100140442c000000180004002546004000018000012214604024000801010200068000000080000022da0c000000180001002546040008008040000048e00000000c00000004ce4 else 0x4000000801001006468400400080100100446800040108000010344604000000c010002044c800000008000004446ac000000080000023442800000090010c00154a20000018800081005461))) else (if block < 174 then (if block < 172 then 0x20000100086700000000800001008ae040000008800400008e8000000080000803546000000000000500210e100000000010000254e04000000800000204ce80004010800001034460 else (if block < 173 then 0x42000000067400000088000002004d400000000020002204e40200020400000206da000000014000882004b400000000800500210600000000c00000004ce44000000880000000ce8 else 0x8000403248e040000008000402248e00000000800000234ce0600200080000022006060020008000002200600100000000000000ef04001000820000204c600000000420000000674)) else (if block < 175 then 0x800000234ce0000000000005502106420020008000002200640000000800000234ce04000000c00000204ce04000000c00000204ce040000008000402248e000000008000403248e0 else (if block < 176 then 0xc00000604cc84000000000002000cf00000008800000224ce04000800c000000048e020000008000000154600000008800000224ce00000040800000010ee00000040800000010ee0 else 0x8000400304ce0000000800040020dca40010000000080604ce42000008c00400204ca00000000800400604ca80000008800400204ca80000008004400206ca00000000800080606ca8)))) else (if block < 183 then (if block < 180 then (if block < 178 then 0x4000000800000204ce84000000800000204ce84000000c00800204c6000000008000000446e80000028000000604cc42000008c00000604c800000028000400204ce44000000000400604ce0 else (if block < 179 then 0x40000008000000048f80000000804000201ce00000008000000235ca04000008800000204cc04000000c00000206c60000000800000021fc640000000800008204ce840000008000002206e8 else 0x4000000800000204ce84000000800000204ce84000000008200204ca80000000800000304ce800000008040001048f00000000804000201ce04000000800000204ce80000000004000226ca0)) else (if block < 181 then 0x4000000800000204ce80000000000000226c600000000800000234ce00000000800000234ce04000000c00000204ce00000000800000234ce04000000800000204ce84002000800000220068 else (if block < 182 then 0x4000000800000204ce84000000800000204ce80000000004000226ca04000000c00000206c604000000800000204ce84000000800000204ce84000008000400204ce00000008800400204ca8 else 0x800000234ce04000000800000204ce80000000800000234ce04000000800000204ce80000000004000226ca040000008000000048f80000000800000234ce02000000000008224ca0))) else (if block < 186 then (if block < 184 then 0x18000022204f000000018000002004d020000008000020048f00000001800000000eb020000008000020048f04000000820000204c6040000008200000048f00000000c00002204ce0 else (if block < 185 then 0x80400032046040020008000002200684002000800000220068000000000000a204cc00000008c00000204ce000000008000002004d42000000800002204c6000000004000022005b4 else 0x4000000c00000204ce04000000c00000204ce00000000004000226ca040000008000000048f800000008040001048f04000000800000204ce840000008000000048f80000000800000234ce0)) else (if block < 187 then 0x800000010e6000000008000000344602000000000008224ca04000000800000204ce84000000800000204ce84000000c00000204ce04000000800000204ce80000000004000226ca0 else (if block < 188 then 0x4000000800000204ce84000000008200204ca800000088000000354600000008800080204ce04000000800000204ce840008008000000048e82000000800000004ce40000000800000010e60 else 0x800000234ce00000000800000234ce0))))))))
private def f4Cuts (i : Nat) : Nat := readPacked f4CutsBlocks 19 i
private def f4MovesBlocks (block : Nat) : Nat × Nat :=
  (if block < 94 then (if block < 47 then (if block < 23 then (if block < 11 then (if block < 5 then (if block < 2 then (if block < 1 then (0x0, 0x0) else (0x40402000000000000, 0x4919)) else (if block < 3 then (0xe0c0c0a0a0a080600, 0x49391149230021) else (if block < 4 then (0x141212100e0c0c0200, 0x5344344b190039003149) else (0x0, 0x0)))) else (if block < 8 then (if block < 6 then (0xa0a0a080606040200, 0x694b645c59) else (if block < 7 then (0x181818181610020200, 0x4b4900611900690041007511) else (0x20202020202000000, 0x79))) else (if block < 9 then (0x20202020202020200, 0x84) else (if block < 10 then (0x30202000000000000, 0x2a5) else (0x0, 0x0))))) else (if block < 17 then (if block < 14 then (if block < 12 then (0x70705050505000000, 0x9c90089) else (if block < 13 then (0x20202020200000000, 0xb4) else (0x0, 0x0))) else (if block < 15 then (0x20202020202020200, 0x91) else (if block < 16 then (0x20202000000000000, 0x94) else (0x0, 0x0)))) else (if block < 20 then (if block < 18 then (0x20202020000000000, 0xa9) else (if block < 19 then (0x20202020000000000, 0xb1) else (0x80802020202020000, 0xbb00bcac))) else (if block < 21 then (0x60606060600000000, 0xc100ba) else (if block < 22 then (0x0, 0x0) else (0x0, 0x0)))))) else (if block < 35 then (if block < 29 then (if block < 26 then (if block < 24 then (0x0, 0x0) else (if block < 25 then (0x0, 0x0) else (0x0, 0x0))) else (if block < 27 then (0x0, 0x0) else (if block < 28 then (0x40200000000000000, 0xdcd4) else (0x40404020202000000, 0xe9e1)))) else (if block < 32 then (if block < 30 then (0x2e2e281d120b000000, 0xd503231c101c301c435d01c301c412d012e32d01050106) else (if block < 31 then (0x100d0a0a0707070000, 0x3191e91793360161) else (0x1b1b1b1b1b150e0e00, 0xe1031118101e1e90309018901d9))) else (if block < 33 then (0x1e1811110300000000, 0xc903691b10175d9033901b9015d379) else (if block < 34 then (0x90906060603030300, 0x28b1c11e9) else (0x90906060603030000, 0x1292d3101))))) else (if block < 41 then (if block < 38 then (if block < 36 then (0x0, 0x0) else (if block < 37 then (0x60303030303000000, 0x229209) else (0xc0906030000000000, 0x28c1c412c104))) else (if block < 39 then (0x60606030303030300, 0x1c42d4) else (if block < 40 then (0x0, 0x0) else (0x30300000000000000, 0x1c1)))) else (if block < 44 then (if block < 42 then (0x1212100d0d0a070700, 0xf91b91c12893810289) else (if block < 43 then (0x90906060603030300, 0x1c1104101) else (0x90906060603030000, 0x2d1109114))) else (if block < 45 then (0xc0c0c0c0c09060300, 0x1211b11c12d1) else (if block < 46 then (0x90906060606030300, 0x1c112c129) else (0x60303030000000000, 0x139144))))))) else (if block < 70 then (if block < 58 then (if block < 52 then (if block < 49 then (if block < 48 then (0x0, 0x0) else (0x100d0d0d0603000000, 0x1013410165189181)) else (if block < 50 then (0x1710100d0603030300, 0x1c101e93711c401c312917d) else (if block < 51 then (0x15120f0c0c09060300, 0x1c41c11c112a1fb1021f3) else (0x80806060606060300, 0xf11c11c1)))) else (if block < 55 then (if block < 53 then (0x40404040100000000, 0x1941) else (if block < 54 then (0x20202020000000000, 0xf9) else (0x60606030000000000, 0x1c4101))) else (if block < 56 then (0xc0c0c0c0906030300, 0x19c1c11911c1) else (if block < 57 then (0xf0c09090603030000, 0x1c11c4119111109) else (0x30303030303030300, 0x1c1))))) else (if block < 64 then (if block < 61 then (if block < 59 then (0x30303030300000000, 0x1a4) else (if block < 60 then (0x0, 0x0) else (0x90906030303030000, 0x1c4129121))) else (if block < 62 then (0x90603000000000000, 0x1c11a11c1) else (if block < 63 then (0x60300000000000000, 0x1ac131) else (0x30000000000000000, 0x139)))) else (if block < 67 then (if block < 65 then (0x60606060606060300, 0x149141) else (if block < 66 then (0x30303030303030000, 0x101) else (0x60303030303000000, 0x1c4129))) else (if block < 68 then (0x60606060303030300, 0x1bc1b4) else (if block < 69 then (0x110e0b080502000000, 0x13412c11c10c104f4) else (0x1815120f0c09060300, 0x26c26425c24c2441c414c13c)))))) else (if block < 82 then (if block < 76 then (if block < 73 then (if block < 71 then (0x30303030303030300, 0x28c) else (if block < 72 then (0x0, 0x0) else (0x0, 0x0))) else (if block < 74 then (0x60300000000000000, 0x29c294) else (if block < 75 then (0xc0c0c0c0c09060300, 0x2dc2d42b42ac) else (0x0, 0x0)))) else (if block < 79 then (if block < 77 then (0x0, 0x0) else (if block < 78 then (0x0, 0x0) else (0x0, 0x0))) else (if block < 80 then (0x0, 0x0) else (if block < 81 then (0x60606030303000000, 0x169151) else (0x60300000000000000, 0x2be276))))) else (if block < 88 then (if block < 85 then (if block < 83 then (0xc0906060300000000, 0x1811c12c627e) else (if block < 84 then (0xf0c09060303030000, 0x1a91a1199191189) else (0x1815120f0c09060300, 0x2252152051d11c91c11b91b1))) else (if block < 86 then (0x90606060603030300, 0x289289235) else (if block < 87 then (0x90909090606060300, 0x2d12b92d1) else (0x15120f0f0f0c090300, 0x10212a1c12797902892d1)))) else (if block < 91 then (if block < 89 then (0x60606060606060300, 0x12c104) else (if block < 90 then (0x90906060303000000, 0x1d41d91cc) else (0x30303030303030300, 0x1e1))) else (if block < 92 then (0x30000000000000000, 0x1cc) else (if block < 93 then (0x30303030303030300, 0x161) else (0x60606030000000000, 0x1791d4)))))))) else (if block < 141 then (if block < 117 then (if block < 105 then (if block < 99 then (if block < 96 then (if block < 95 then (0x60603030303030300, 0x1c41c4) else (0xc0c0c0c0906060300, 0x1c41e9179161)) else (if block < 97 then (0x18181818150f000000, 0x2e9a102e113902e901a902e5) else (if block < 98 then (0x60606060606060600, 0x490241) else (0xc0c0c0c0c0c060000, 0x510251490249)))) else (if block < 102 then (if block < 100 then (0x0, 0x0) else (if block < 101 then (0x30000000000000000, 0x201) else (0x30303030303030300, 0x254))) else (if block < 103 then (0x30303030303030000, 0x209) else (if block < 104 then (0x30000000000000000, 0x259) else (0x0, 0x0))))) else (if block < 111 then (if block < 108 then (if block < 106 then (0x0, 0x0) else (if block < 107 then (0x10100d0a0a0a030000, 0x28c1c41a1034d2f1) else (0x60303030303030300, 0x1c11c1))) else (if block < 109 then (0x25251e1714110a0300, 0x12103611a103553012f912a03012f902f5215) else (if block < 110 then (0x60303030300000000, 0x324309) else (0x90906030303030000, 0x319319311)))) else (if block < 114 then (if block < 112 then (0xf0c0c0c0909060300, 0x37c35a34433c334) else (if block < 113 then (0x30303030303030300, 0x384) else (0x0, 0x0))) else (if block < 115 then (0x0, 0x0) else (if block < 116 then (0x60303000000000000, 0x349329) else (0xd0603030303030000, 0x2890381379359)))))) else (if block < 129 then (if block < 123 then (if block < 120 then (if block < 118 then (0x1212120c0606060600, 0x490269490261210289) else (if block < 119 then (0x0, 0x0) else (0x20202020000000000, 0x11))) else (if block < 121 then (0x80808060603000000, 0x29279271) else (if block < 122 then (0x0, 0x0) else (0x23231d17110b050300, 0x6902894902896100413902f959003119281)))) else (if block < 126 then (if block < 124 then (0x0, 0x0) else (if block < 125 then (0x0, 0x0) else (0x60606060603000000, 0x12a1c1))) else (if block < 127 then (0x30303030303030000, 0x1c1) else (if block < 128 then (0x60606060606060300, 0x28c1c4) else (0x30303030300000000, 0x1f1))))) else (if block < 135 then (if block < 132 then (if block < 130 then (0x0, 0x0) else (if block < 131 then (0x0, 0x0) else (0x30303030000000000, 0x211))) else (if block < 133 then (0x0, 0x0) else (if block < 134 then (0x0, 0x0) else (0x60606060303030000, 0x219211)))) else (if block < 138 then (if block < 136 then (0x0, 0x0) else (if block < 137 then (0x20000000000000000, 0x71) else (0x0, 0x0))) else (if block < 139 then (0x60606000000000000, 0x4902d9) else (if block < 140 then (0x0, 0x0) else (0x0, 0x0))))))) else (if block < 165 then (if block < 153 then (if block < 147 then (if block < 144 then (if block < 142 then (0x60606060300000000, 0x39c389) else (if block < 143 then (0x30303030303000000, 0x3ac) else (0x30303030303030300, 0x391))) else (if block < 145 then (0x30303030000000000, 0x394) else (if block < 146 then (0x0, 0x0) else (0x30000000000000000, 0x3a1)))) else (if block < 150 then (if block < 148 then (0x0, 0x0) else (if block < 149 then (0x60606060303030300, 0x3a43a9) else (0x0, 0x0))) else (if block < 151 then (0x0, 0x0) else (if block < 152 then (0x60606060303030000, 0x239231) else (0x0, 0x0))))) else (if block < 159 then (if block < 156 then (if block < 154 then (0x0, 0x0) else (if block < 155 then (0x60303030303030300, 0x1fa231) else (0x0, 0x0))) else (if block < 157 then (0x30300000000000000, 0x101) else (if block < 158 then (0x0, 0x0) else (0x60606030303030300, 0x2d41c4)))) else (if block < 162 then (if block < 160 then (0x0, 0x0) else (if block < 161 then (0x30000000000000000, 0x1c1) else (0x30303000000000000, 0x1c1))) else (if block < 163 then (0x20000000000000000, 0x81) else (if block < 164 then (0xb0805050202020200, 0x2c92d13d181) else (0x60606060606030000, 0x2d12b2)))))) else (if block < 177 then (if block < 171 then (if block < 168 then (if block < 166 then (0x60606060606060300, 0x2c12b9) else (if block < 167 then (0x0, 0x0) else (0x0, 0x0))) else (if block < 169 then (0x60603030303030300, 0x2d12a9) else (if block < 170 then (0x161607060606060300, 0x389008903b100f993c93c1) else (0x50505050505050500, 0x30001)))) else (if block < 174 then (if block < 172 then (0x28282828190a000000, 0x399009903bd0191391009103c101011500120084) else (if block < 173 then (0x181818181812030000, 0x2c002b3a100a903d103dd3d1) else (0x60606060300000000, 0x2351c1))) else (if block < 175 then (0x60603000000000000, 0x2d11c1) else (if block < 176 then (0x181818181506060300, 0x3d93a900b103cd01912d41c4) else (0x0, 0x0))))) else (if block < 183 then (if block < 180 then (if block < 178 then (0x0, 0x0) else (if block < 179 then (0x30300000000000000, 0x221) else (0x30303030303000000, 0x2a4))) else (if block < 181 then (0x30303030303030300, 0x229) else (if block < 182 then (0x0, 0x0) else (0x0, 0x0)))) else (if block < 186 then (if block < 184 then (0x0, 0x0) else (if block < 185 then (0x90603000000000000, 0x2922a1299) else (0x0, 0x0))) else (if block < 187 then (0x0, 0x0) else (if block < 188 then (0x1f1f1f100606030000, 0x3e1010903ed0199bb00b900c13e93e1) else (0x0, 0x0)))))))))
private def f4Moves (i : Nat) : Nat := readVariable f4MovesBlocks 2 i
def level4 : IndexedLayer := ⟨1506, fun i => unpackKey wordDictionary 8 (f4Key i), fun i => readCuts cutDictionary (f4Cuts i), f4Moves⟩

private def f5KeyBlocks (block : Nat) : Nat :=
  (if block < 149 then (if block < 74 then (if block < 37 then (if block < 18 then (if block < 9 then (if block < 4 then (if block < 2 then (if block < 1 then 0x4cc2bb2711ed1090004cc2bb2711ed0aa0004cc2bb2711ed0650004cc2b32711ed1090004cc2b12711ed07b0003973172711ed1090003972d22711ed1090000004cc39712b01f else 0x4cc39712202e01f0004cc3832711ed1090004cc37d2711ed1090004cc35f2711ed1090004cc2f42db1ed1090004cc2cd2711ed1090004cc2cc2711ed06e0004cc2c42711ed0aa) else (if block < 3 then 0x4cc3972211ed06e0004cc3972051c701f0004cc39720512b01f0004cc3971ed1c71090004cc3971ed1c002f0004cc3971ed19d1090004cc3971ed1621090004cc39712b10901f else 0x4cc39727119f06e0004cc39727117c07b0004cc39727117501f0004cc39727116b01f0004cc3972711670650004cc39727113e01f0004cc39727112b01f0004cc3972471ed0b3)) else (if block < 6 then (if block < 5 then 0x4cc3972711ed02f0004cc3972711ed02a0004cc3972711ed0240004cc3972711ba0c80004cc3972711ae01f0004cc3972711a901f0004cc3972711a20aa0004cc3972711a2065 else 0x4cc3972711ed07e0004cc3972711ed07b0004cc3972711ed0730004cc3972711ed06e0004cc3972711ed0680004cc3972711ed0670004cc3972711ed0560004cc3972711ed04e) else (if block < 7 then 0x4cc3972711ed0cb0004cc3972711ed0c80004cc3972711ed0c00004cc3972711ed0b80004cc3972711ed0b30004cc3972711ed0af0004cc3972711ed0ac0004cc3972711ed099 else (if block < 8 then 0x4cc3972711fe01f0004cc3972711ed1090004cc3972711ed1050004cc3972711ed1020004cc3972711ed0f80004cc3972711ed0f30004cc3972711ed0e70004cc3972711ed0e4 else 0x4cc3972891ed1090004cc3972861ed1090004cc39727f1ed1090004cc39727b1ed1090004cc3972761ed1090004cc3972741ed1090004cc39727125201f0004cc39727120501f)))) else (if block < 13 then (if block < 11 then (if block < 10 then 0x4cc3973541ed1090004cc39732b1ed1090004cc3972f42d71090004cc3972f41ed1090004cc3972f41ed0c80004cc3972ef1ed1090004cc39729e29a1090004cc3972911ed109 else 0x4cc3e43971ed1090004cc3e239727101f0004cc3df3972710b30004cc3df39727106e0004cc3b62711ed1090004cc3af2711ed1090004cc39f2711ed1090004cc39b2711ed109) else (if block < 12 then 0x4cc40f2db1ed1090004cc40c3971ed1090004cc4083da3971090004cc4003971ed1090004cc3fa3971ed1090004cc3fa3971ed0b30004cc3f73971ed1090004cc3ed3971ed109 else 0x4cc4652db1ed1090004cc4492711ed1090004cc4482711ed06e0004cc43b2711ed1090004cc4322711ed1090004cc42e2711ed07b0004cc41f3971ed1090004cc40f3711ed109)) else (if block < 15 then (if block < 14 then 0x4cc49c3971ed1090004cc4893971ed1090004cc4883971ed06e0004cc47a43b1ed1090004cc47a3971ed1090004cc47a2bb1ed1090004cc4723971ed1090004cc4693971ed109 else 0x5113972711ed1090005034cc3971ed1090004fd4cc3971ed1090004dc3972711ed1090004cc4ad47a3971090004cc4a83972710b30004cc4a839727106e0004cc4a339727101f) else (if block < 16 then 0x3972d12711ed1090653972b12711ed18f1093972b12711ed16b10900053b51a4cc39710900051e4cc3971ed10900051a4cc3971ed10900051a4cc3971ed07b0005114cc2711ed109 else (if block < 17 then 0x3bf3972d22711ed1093973172712051ed1093973162711ed1090903973162711ed1090653973062711ed18f1093973062711ed16b1093972d22712051ed1093972d12711ed109090 else 0x42e3062b12711ed10942e2b12711ed1090aa42e2b12711ed10904542d39730e2711ed10942d3972bd2711ed1093e23973172711ed1093e23972d22711ed1093bf3973172711ed109))))) else (if block < 27 then (if block < 22 then (if block < 20 then (if block < 19 then 0x4363973062711ed1094363972b12711ed10942e39730e2711ed10942e3973062711ed10942e3972f42b11ed10942e3972bd2711ed10942e3972b12711ed10942e3972b12711ed0c8 else 0x4a33972711ed18f1094a33972711ed16b10949f3973062711ed10949f3972b12711ed10949342e3972711ed10946544f39733c1ed10944f3972f92711ed10944f3972a12711ed109) else (if block < 21 then 0x4c03972711ed1090904c03972711ed1090654c03972711ed0900654c03972711ed0650454c03972711ed06501f4b14653972711ed1094a83972711ed18f1094a83972711ed16b109 else 0x4c23972711ed10905c4c13972711ed1090904c13972711ed1090654c04363972711ed1094c03973852711ed0654c039730e2711ed1094c03972bd2711ed1094c03972711ed1de065)) else (if block < 24 then (if block < 23 then 0x4c442e2711ed1090aa4c43972711ed1090904c43972711ed1090814c43972711ed1090654c43972711ed1090504c43972711ed0aa0904c24653971ed1090d24c23972711ed109088 else 0x4c83972711ed1090904c83972711ed1090654c63972711ed1090904c63972711ed1090654c63972711ed1090384c63972711ed1090314c63972711ed0650454c62b12711ed109045) else (if block < 25 then 0x4cc2b12711ed0650454cc2b12711ba1090aa4cc2b12711ba1090454cc2b02711ed1090aa4cc2b02711ed1090454c93972711ed1090124c93972711ed10900d4c93972711ed06501f else (if block < 26 then 0x4cc2b12711ed1090164cc2b12711ed1090094cc2b12711ed0c80aa4cc2b12711ed0c80454cc2b12711ed0c80384cc2b12711ed0aa0904cc2b12711ed0aa0454cc2b12711ed0aa01f else 0x4cc2b12711ed1090f14cc2b12711ed1090dc4cc2b12711ed1090be4cc2b12711ed1090aa4cc2b12711ed1090814cc2b12711ed10907b4cc2b12711ed1090454cc2b12711ed109038)))) else (if block < 32 then (if block < 29 then (if block < 28 then 0x4cc2bb2711ed1090654cc2bb2711ed1090454cc2bb2711ed1090384cc2bb2711ed10901f4cc2b32711ed10901f4cc2b12711ed1de0aa4cc2b12711ed1a91094cc2b12711ed14e109 else 0x4cc2bd2711ed1090aa4cc2bd2711ed1090454cc2bb2b12711ed1094cc2bb2a32711ed1094cc2bb2712051ed1094cc2bb2711ed1090d24cc2bb2711ed1090aa4cc2bb2711ed109090) else (if block < 30 then 0x4cc2cc2711ed1090324cc2c42bb2711ed1094cc2c42b12711ed0aa4cc2c42b12711ed0454cc2c42711ed1090aa4cc2c42711ed1090454cc2c22b12711ed1094cc2c22711ed1090aa else (if block < 31 then 0x4cc2d82bb2711ed1094cc2cd2712051ed1094cc2cc2711ed1090d24cc2cc2711ed1090aa4cc2cc2711ed1090904cc2cc2711ed10906e4cc2cc2711ed1090654cc2cc2711ed109045 else 0x4cc2f42b11ed1090aa4cc2f42b11ed1090454cc2db2a12711ed1094cc2db2712051ed1094cc2db2711ed1090d24cc2db2711ed1090c44cc2db2711ed1090884cc2db2711ed10901f))) else (if block < 34 then (if block < 33 then 0x4cc31d2a12711ed1094cc30b2b12711ed1094cc3062f42b11ed1094cc3062bb2711ed1094cc3062b12711ed1094cc3062b12711ed0c84cc3052bb2711ed1094cc2f42db2b11ed109 else 0x4cc36a2711ed1a91094cc36a2711ed14e1094cc3662b12711ed1094cc35d3062711ed1094cc35d2711ed1090aa4cc35d2711ed1090454cc3432b12711ed1094cc33c2bb2711ed109) else (if block < 35 then 0x4cc37b3062711ed1094cc37b2711ed1090aa4cc37b2711ed1090454cc37833c2711ed1094cc37133c2711ed1094cc36d33c2711ed1094cc36b2711ed1a91094cc36b2711ed14e109 else (if block < 36 then 0x4cc38530b2711ed1094cc3852bb2711ed1094cc3852711ed1090aa4cc3852711ed1090454cc3852711ed0aa0454cc3852711ed0650454cc3852711a21090aa4cc3852711a2109045 else 0x4cc3882711ed1090814cc3882711ed1090454cc3882711ed1090384cc3882711ed0aa0904cc3872711ed1090a14cc3872711ed10903e4cc3862711ed1090aa4cc3862711ed109045)))))) else (if block < 55 then (if block < 46 then (if block < 41 then (if block < 39 then (if block < 38 then 0x4cc38c2711ed1090504cc38c2711ed1090454cc38c2711ed1090314cc38c2711ed0650454cc38a2711ed1090d24cc38a2711ed1090884cc3892711ed1090904cc3882711ed1090aa else 0x4cc3932711ed10901a4cc3922711ed1090164cc3922711ed1090094cc3922711ed0aa01f4cc3912711ed1090654cc38e2711ed1090aa4cc38e2711ed1090454cc38c2711ed1090aa) else (if block < 40 then 0x4cc3971ed13e1090d24cc3971ed13b1090d24cc3971ed12b10901f4cc39712210902e01f4cc3942711ed10901f4cc3942711ed10900d4cc3932711ed1090d24cc3932711ed10901f else 0x4cc3971ed1c01090a14cc3971ed1c010905c4cc3971ed1c010902f4cc3971ed1c00fb0d24cc3971ed1c002e01f4cc3971ed1c002e01a4cc3971ed1ae19d1094cc3971ed175162109)) else (if block < 43 then (if block < 42 then 0x4cc3971ed1c71090654cc3971ed1c71090454cc3971ed1c710901f4cc3971ed1c51090aa4cc3971ed1c31090654cc3971ed1c11090d24cc3971ed1c01090d24cc3971ed1c01090cd else 0x4cc3971ed1c716b1094cc3971ed1c71601094cc3971ed1c714e1094cc3971ed1c71491094cc3971ed1c71090d24cc3971ed1c71090cd4cc3971ed1c71090aa4cc3971ed1c7109090) else (if block < 44 then 0x4cc3971ed1d61090d24cc3971ed1cd1090d24cc3971ed1cb1c71094cc3971ed1cb1090d24cc3971ed1c71a91094cc3971ed1c719b1094cc3971ed1c718f1094cc3971ed1c7189109 else (if block < 45 then 0x4cc39721c1ed10901f4cc39721b1ed10901f4cc39721a1ed10903e4cc39721a1ed10901a4cc3972051ed1c71094cc3972051c710901f4cc39720512b10901f4cc3971fd1c01090d2 else 0x4cc39723f1ed1090884cc39723f1ed10903e4cc39723f1ed10901a4cc3972291ed10901f4cc3972211ed10906e4cc39721f1ed1090d24cc39721e1ed1090d24cc39721d1ed1090d2)))) else (if block < 50 then (if block < 48 then (if block < 47 then 0x4cc3972601ed1090d24cc3972501ed10901f4cc3972471ed1090b34cc3972451ed1090d24cc3972441ed1090d24cc3972431ed1090d24cc3972421ed10901f4cc3972401ed10901f else 0x4cc39726b1ed10905c4cc3972681ed1090d24cc3972681ed1090884cc3972671ed1090d24cc3972671ed1090a14cc3972651ed1090d24cc3972641ed1090d24cc3972631ed1090d2) else (if block < 49 then 0x4cc3972701ed10900d4cc39726f1ed10901f4cc39726f1ed1090164cc39726e1ed1090d24cc39726e1ed10901a4cc39726c1ed1090d24cc39726c1ed10903e4cc39726b1ed1090d2 else 0x4cc3972711671090654cc3972711671090454cc3972711661090454cc39727116406501f4cc39727116402e01f4cc39727113e10901f4cc39727112b10901f4cc3972701ed10901f)) else (if block < 52 then (if block < 51 then 0x4cc39727119f02e01f4cc39727117c10907b4cc39727117c1090654cc39727117c1090454cc3972711761090654cc3972711761090454cc39727117510901f4cc39727116b10901f else 0x4cc3972711a21090aa4cc3972711a21090904cc3972711a21090654cc3972711a21090454cc3972711a11090904cc39727119f10906e4cc39727119f0aa01f4cc39727119f06501f) else (if block < 53 then 0x4cc3972711ba1090314cc3972711af1090aa4cc3972711af1090904cc3972711af1090654cc3972711af1090454cc3972711af10903e4cc3972711ae10901f4cc3972711a910901f else (if block < 54 then 0x4cc3972711de0aa01f4cc3972711de06501f4cc3972711de02e01f4cc3972711ba1090c84cc3972711ba1090aa4cc3972711ba1090904cc3972711ba1090654cc3972711ba109045 else 0x4cc3972711e41090904cc3972711e41090814cc3972711e31090d24cc3972711e31090904cc3972711e31090884cc3972711e10aa01f4cc3972711df1090cd4cc3972711de0fa01f))))) else (if block < 64 then (if block < 59 then (if block < 57 then (if block < 56 then 0x4cc3972711e91090654cc3972711e91090454cc3972711e91090314cc3972711e81090d24cc3972711e81090454cc3972711e810903e4cc3972711e606501f4cc3972711e41090aa else 0x4cc3972711ed02f01a4cc3972711ed02e01f4cc3972711ed02e01a4cc3972711ed02e0164cc3972711ed02e00d4cc3972711ec1090654cc3972711eb1090aa4cc3972711ea02e01f) else (if block < 58 then 0x4cc3972711ed05001f4cc3972711ed04d01f4cc3972711ed04502f4cc3972711ed02f0294cc3972711ed02f0274cc3972711ed02f0234cc3972711ed02f0204cc3972711ed02f01f else 0x4cc3972711ed0650384cc3972711ed06502f4cc3972711ed06501f4cc3972711ed0650124cc3972711ed0650094cc3972711ed0650054cc3972711ed06301f4cc3972711ed050045)) else (if block < 61 then (if block < 60 then 0x4cc3972711ed06e05e4cc3972711ed06e0544cc3972711ed06e0454cc3972711ed06e0324cc3972711ed06e01f4cc3972711ed06e0124cc3972711ed06504a4cc3972711ed065045 else 0x4cc3972711ed07b0454cc3972711ed07b0384cc3972711ed07b01f4cc3972711ed07b00f4cc3972711ed07205c4cc3972711ed07201f4cc3972711ed07200e4cc3972711ed06e065) else (if block < 62 then 0x4cc3972711ed0900654cc3972711ed0900504cc3972711ed09002f4cc3972711ed08e06e4cc3972711ed08107b4cc3972711ed07b0754cc3972711ed07b0654cc3972711ed07b050 else (if block < 63 then 0x4cc3972711ed0a801f4cc3972711ed09d0654cc3972711ed09d0504cc3972711ed09805c4cc3972711ed09801f4cc3972711ed0950654cc3972711ed09007b4cc3972711ed09006e else 0x4cc3972711ed0aa0454cc3972711ed0aa0384cc3972711ed0aa02f4cc3972711ed0aa01f4cc3972711ed0aa0124cc3972711ed0aa0094cc3972711ed0aa0054cc3972711ed0a804a)))) else (if block < 69 then (if block < 66 then (if block < 65 then 0x4cc3972711ed0b301f4cc3972711ed0b30094cc3972711ed0aa09d4cc3972711ed0aa0954cc3972711ed0aa0904cc3972711ed0aa07b4cc3972711ed0aa06e4cc3972711ed0aa04a else 0x4cc3972711ed0b70174cc3972711ed0b30aa4cc3972711ed0b30a34cc3972711ed0b30904cc3972711ed0b30824cc3972711ed0b30654cc3972711ed0b30524cc3972711ed0b3045) else (if block < 67 then 0x4cc3972711ed0c80194cc3972711ed0be0904cc3972711ed0be0454cc3972711ed0be0384cc3972711ed0be01f4cc3972711ed0b70a14cc3972711ed0b703e4cc3972711ed0b701f else (if block < 68 then 0x4cc3972711ed0c80aa4cc3972711ed0c80904cc3972711ed0c80654cc3972711ed0c80504cc3972711ed0c80454cc3972711ed0c80384cc3972711ed0c80314cc3972711ed0c801f else 0x4cc3972711ed0d70654cc3972711ed0d20c84cc3972711ed0d20b34cc3972711ed0d207b4cc3972711ed0d206e4cc3972711ed0d202f4cc3972711ed0cd02f4cc3972711ed0c80c2))) else (if block < 71 then (if block < 70 then 0x4cc3972711ed0ec0aa4cc3972711ed0ec0654cc3972711ed0e20904cc3972711ed0e20454cc3972711ed0e201f4cc3972711ed0dc0aa4cc3972711ed0dc0654cc3972711ed0d70aa else 0x4cc3972711ed0fa0b34cc3972711ed0fa0954cc3972711ed0fa06e4cc3972711ed0fa04a4cc3972711ed0fa01f4cc3972711ed0f10904cc3972711ed0f10454cc3972711ed0f101f) else (if block < 72 then 0x4cc3972711ed0fd01f4cc3972711ed0fd0124cc3972711ed0fc0d24cc3972711ed0fc01f4cc3972711ed0fc0164cc3972711ed0fb0d24cc3972711ed0fb01f4cc3972711ed0fb01a else (if block < 73 then 0x4cc3972711ed1000454cc3972711ed10001f4cc3972711ed1000054cc3972711ed0ff01f4cc3972711ed0ff0094cc3972711ed0fe0d24cc3972711ed0fe01f4cc3972711ed0fe00d else 0x4cc3972711ed1090074cc3972711ed1090064cc3972711ed1090054cc3972711ed1090044cc3972711ed1090034cc3972711ed1090024cc3972711ed1090014cc3972711ed100090))))))) else (if block < 111 then (if block < 92 then (if block < 83 then (if block < 78 then (if block < 76 then (if block < 75 then 0x4cc3972711ed10900f4cc3972711ed10900e4cc3972711ed10900d4cc3972711ed10900c4cc3972711ed10900b4cc3972711ed10900a4cc3972711ed1090094cc3972711ed109008 else 0x4cc3972711ed1090174cc3972711ed1090164cc3972711ed1090154cc3972711ed1090144cc3972711ed1090134cc3972711ed1090124cc3972711ed1090114cc3972711ed109010) else (if block < 77 then 0x4cc3972711ed10901f4cc3972711ed10901e4cc3972711ed10901d4cc3972711ed10901c4cc3972711ed10901b4cc3972711ed10901a4cc3972711ed1090194cc3972711ed109018 else 0x4cc3972711ed10902a4cc3972711ed1090294cc3972711ed1090284cc3972711ed1090274cc3972711ed1090244cc3972711ed1090234cc3972711ed1090214cc3972711ed109020)) else (if block < 80 then (if block < 79 then 0x4cc3972711ed1090384cc3972711ed1090374cc3972711ed1090344cc3972711ed1090334cc3972711ed1090324cc3972711ed1090314cc3972711ed1090304cc3972711ed10902f else 0x4cc3972711ed1090414cc3972711ed1090404cc3972711ed10903f4cc3972711ed10903e4cc3972711ed10903d4cc3972711ed10903b4cc3972711ed10903a4cc3972711ed109039) else (if block < 81 then 0x4cc3972711ed1090494cc3972711ed1090484cc3972711ed1090474cc3972711ed1090464cc3972711ed1090454cc3972711ed1090444cc3972711ed1090434cc3972711ed109042 else (if block < 82 then 0x4cc3972711ed10905b4cc3972711ed1090564cc3972711ed1090544cc3972711ed1090524cc3972711ed1090504cc3972711ed10904f4cc3972711ed10904e4cc3972711ed10904a else 0x4cc3972711ed1090654cc3972711ed1090644cc3972711ed1090614cc3972711ed1090604cc3972711ed10905f4cc3972711ed10905e4cc3972711ed10905d4cc3972711ed10905c)))) else (if block < 87 then (if block < 85 then (if block < 84 then 0x4cc3972711ed1090764cc3972711ed1090754cc3972711ed1090734cc3972711ed10906e4cc3972711ed10906c4cc3972711ed10906a4cc3972711ed1090684cc3972711ed109067 else 0x4cc3972711ed1090844cc3972711ed1090834cc3972711ed1090824cc3972711ed1090814cc3972711ed1090804cc3972711ed10907e4cc3972711ed10907b4cc3972711ed109077) else (if block < 86 then 0x4cc3972711ed10908f4cc3972711ed10908d4cc3972711ed10908c4cc3972711ed10908b4cc3972711ed10908a4cc3972711ed1090894cc3972711ed1090884cc3972711ed109087 else 0x4cc3972711ed10909a4cc3972711ed1090994cc3972711ed1090954cc3972711ed1090944cc3972711ed1090934cc3972711ed1090924cc3972711ed1090914cc3972711ed109090)) else (if block < 89 then (if block < 88 then 0x4cc3972711ed1090a34cc3972711ed1090a24cc3972711ed1090a14cc3972711ed1090a04cc3972711ed10909e4cc3972711ed10909d4cc3972711ed10909c4cc3972711ed10909b else 0x4cc3972711ed1090af4cc3972711ed1090ad4cc3972711ed1090ac4cc3972711ed1090aa4cc3972711ed1090a94cc3972711ed1090a74cc3972711ed1090a54cc3972711ed1090a4) else (if block < 90 then 0x4cc3972711ed1090c04cc3972711ed1090be4cc3972711ed1090bc4cc3972711ed1090ba4cc3972711ed1090b94cc3972711ed1090b84cc3972711ed1090b34cc3972711ed1090b1 else (if block < 91 then 0x4cc3972711ed1090cf4cc3972711ed1090ce4cc3972711ed1090cd4cc3972711ed1090cb4cc3972711ed1090c84cc3972711ed1090c44cc3972711ed1090c34cc3972711ed1090c2 else 0x4cc3972711ed1090d74cc3972711ed1090d64cc3972711ed1090d54cc3972711ed1090d44cc3972711ed1090d34cc3972711ed1090d24cc3972711ed1090d14cc3972711ed1090d0))))) else (if block < 101 then (if block < 96 then (if block < 94 then (if block < 93 then 0x4cc3972711ed1090e04cc3972711ed1090de4cc3972711ed1090dd4cc3972711ed1090dc4cc3972711ed1090db4cc3972711ed1090da4cc3972711ed1090d94cc3972711ed1090d8 else 0x4cc3972711ed1090ec4cc3972711ed1090eb4cc3972711ed1090ea4cc3972711ed1090e94cc3972711ed1090e74cc3972711ed1090e44cc3972711ed1090e24cc3972711ed1090e1) else (if block < 95 then 0x4cc3972711ed1090f84cc3972711ed1090f44cc3972711ed1090f34cc3972711ed1090f14cc3972711ed1090f04cc3972711ed1090ef4cc3972711ed1090ee4cc3972711ed1090ed else 0x4cc3972711ed1111094cc3972711ed10c1094cc3972711ed10b1094cc3972711ed1091074cc3972711ed1091054cc3972711ed1091034cc3972711ed1091024cc3972711ed109100)) else (if block < 98 then (if block < 97 then 0x4cc3972711ed1351094cc3972711ed1331094cc3972711ed1301094cc3972711ed11e1094cc3972711ed11c1094cc3972711ed1181094cc3972711ed1171094cc3972711ed113109 else 0x4cc3972711ed1411094cc3972711ed1401094cc3972711ed13f1094cc3972711ed13e1094cc3972711ed13e0904cc3972711ed13e0454cc3972711ed13b1094cc3972711ed138109) else (if block < 99 then 0x4cc3972711ed14b1094cc3972711ed14a1094cc3972711ed1491094cc3972711ed1481094cc3972711ed1471094cc3972711ed1461094cc3972711ed1451094cc3972711ed142109 else (if block < 100 then 0x4cc3972711ed1531094cc3972711ed1521094cc3972711ed1511094cc3972711ed1501094cc3972711ed14f1094cc3972711ed14e1094cc3972711ed14d02f4cc3972711ed14c109 else 0x4cc3972711ed15e1094cc3972711ed15d1094cc3972711ed15c1094cc3972711ed1591094cc3972711ed1581094cc3972711ed1541094cc3972711ed1540904cc3972711ed154045)))) else (if block < 106 then (if block < 103 then (if block < 102 then 0x4cc3972711ed16b1094cc3972711ed1670654cc3972711ed16402f4cc3972711ed1631094cc3972711ed1621094cc3972711ed1611094cc3972711ed1601094cc3972711ed15f109 else 0x4cc3972711ed1751094cc3972711ed1750d24cc3972711ed1750aa4cc3972711ed1750654cc3972711ed1741094cc3972711ed1721094cc3972711ed1711094cc3972711ed170109) else (if block < 104 then 0x4cc3972711ed1851094cc3972711ed1841094cc3972711ed1831094cc3972711ed18207b4cc3972711ed1801094cc3972711ed17e1094cc3972711ed1791094cc3972711ed177109 else (if block < 105 then 0x4cc3972711ed18e06e4cc3972711ed18e02f4cc3972711ed18d0654cc3972711ed18c1094cc3972711ed18b1094cc3972711ed18a1094cc3972711ed1891094cc3972711ed186109 else 0x4cc3972711ed1931094cc3972711ed1930904cc3972711ed1930454cc3972711ed1921094cc3972711ed1911094cc3972711ed1901094cc3972711ed18f1094cc3972711ed18e07b))) else (if block < 108 then (if block < 107 then 0x4cc3972711ed19e1094cc3972711ed19d1094cc3972711ed19c1094cc3972711ed19b1094cc3972711ed19a1094cc3972711ed1991094cc3972711ed1981094cc3972711ed197109 else 0x4cc3972711ed1ad1094cc3972711ed1ab1094cc3972711ed1a91094cc3972711ed1a20aa4cc3972711ed1a20654cc3972711ed19f07b4cc3972711ed19f06e4cc3972711ed19f02f) else (if block < 109 then 0x4cc3972711ed1b71094cc3972711ed1b61094cc3972711ed1b21094cc3972711ed1b11094cc3972711ed1ae1094cc3972711ed1ae0d24cc3972711ed1ae0aa4cc3972711ed1ae065 else (if block < 110 then 0x4cc3972711ed1c10654cc3972711ed1c00c84cc3972711ed1c00b34cc3972711ed1c007b4cc3972711ed1c006e4cc3972711ed1c002f4cc3972711ed1be1094cc3972711ed1bd109 else 0x4cc3972711ed1ce1094cc3972711ed1cb1094cc3972711ed1cb0d24cc3972711ed1cb0aa4cc3972711ed1cb0654cc3972711ed1ca1094cc3972711ed1c71094cc3972711ed1c10aa)))))) else (if block < 130 then (if block < 120 then (if block < 115 then (if block < 113 then (if block < 112 then 0x4cc3972711ed1de02f4cc3972711ed1dc1094cc3972711ed1db1094cc3972711ed1d81094cc3972711ed1d71094cc3972711ed1d31094cc3972711ed1d21094cc3972711ed1cf109 else 0x4cc3972711ed1de0c84cc3972711ed1de0be4cc3972711ed1de0b34cc3972711ed1de0aa4cc3972711ed1de07b4cc3972711ed1de06e4cc3972711ed1de0654cc3972711ed1de050) else (if block < 114 then 0x4cc3972711ed1ea0aa4cc3972711ed1ea0654cc3972711ed1e70aa4cc3972711ed1e70654cc3972711ed1e507b4cc3972711ed1e20aa4cc3972711ed1e20654cc3972711ed1e00c8 else 0x4cc3972711f506501f4cc3972711f41ed0654cc3972711f310901f4cc3972711f31090094cc3972711f21090d24cc3972711f210903e4cc3972711f01ed02f4cc3972711f010901f)) else (if block < 117 then (if block < 116 then 0x4cc3972711f910901f4cc3972711f91090124cc3972711f81090d24cc3972711f81090884cc3972711f61ed07b4cc3972711f51ed06e4cc3972711f510901f4cc3972711f510900d else 0x4cc3972711fd10901f4cc3972711fd10901a4cc3972711fc1ed0c84cc3972711fb1ed0b34cc3972711fb10901f4cc3972711fb1090164cc3972711fb0aa01f4cc3972711fa1ed0aa) else (if block < 118 then 0x4cc39727120501f01a4cc39727120501f0164cc39727120501f0124cc39727120501f00d4cc39727120501f0094cc39727120501f0054cc3972711fe1ed1094cc3972711fe10901f else (if block < 119 then 0x4cc39727120512b01f4cc39727120510901f4cc3972712050fa01f4cc3972712050d201f4cc3972712050aa01f4cc39727120509001f4cc39727120506501f4cc39727120504501f else 0x4cc3972712051ed06e4cc3972712051ed04a4cc3972712051ed02f4cc3972712051c701f4cc3972712051a901f4cc39727120518f01f4cc39727120516b01f4cc39727120514e01f)))) else (if block < 125 then (if block < 122 then (if block < 121 then 0x4cc3972712051ed1094cc3972712051ed0ec4cc3972712051ed0dc4cc3972712051ed0d74cc3972712051ed0c84cc3972712051ed0b34cc3972712051ed0954cc3972712051ed07b else 0x4cc3972712161ed1094cc39727121510901f4cc3972712131ed1094cc3972712121ed1094cc3972712111ed02f4cc39727120d10901f4cc39727120a20501f4cc3972712051fe01f) else (if block < 123 then 0x4cc3972712281ed1094cc3972712271ed0244cc3972712251ed1094cc3972712241ed1094cc3972712231ed02f4cc39727121a20501f4cc39727121a1ed0244cc39727121910901f else (if block < 124 then 0x4cc39727123a10901f4cc3972712381ed1094cc3972712371ed1094cc3972712361ed02f4cc39727123210901f4cc39727122f20501f4cc39727122f1ed06e4cc39727122e1ed06e else 0x4cc39727124b1ed1094cc39727124a1ed1094cc3972712491ed02f4cc39727123f20501f4cc39727123f1ed06e4cc39727123f1ed02a4cc39727123e10901f4cc39727123b1ed109))) else (if block < 127 then (if block < 126 then 0x4cc39727125710900d4cc3972712570fa01f4cc3972712570aa01f4cc39727125706501f4cc39727125220501f4cc39727125210901f4cc39727124e1ed1094cc39727124d1ed02a else 0x4cc39727125720501f4cc3972712571ed0b34cc3972712571ed06e4cc3972712571090954cc39727125710904a4cc39727125710901f4cc39727125710901a4cc397271257109016) else (if block < 128 then 0x4cc39727126210901f4cc39727125f10901f4cc39727125d10901f4cc39727125c1090d24cc39727125c10901f4cc39727125910901f4cc39727125810901f4cc39727125725201f else (if block < 129 then 0x4cc3972712661ed0b34cc39727126425701f4cc3972712641ed0b34cc3972712641ed0a14cc3972712641ed0954cc3972712641ed06e4cc3972712641ed05c4cc3972712641ed04a else 0x4cc3972761ed1090aa4cc3972761ed10901f4cc3972761ed1090164cc3972741ed1090654cc3972741ed10901f4cc3972741ed10900d4cc39727126e20501f4cc39727126a1ed06e))))) else (if block < 139 then (if block < 134 then (if block < 132 then (if block < 131 then 0x4cc39727b1ed1090654cc39727b1ed1090454cc39727b1ed1090314cc39727927120501f4cc3972791ed1090d24cc3972791ed10901a4cc3972791ed1090054cc3972791ed02e01f else 0x4cc3972861ed1090904cc3972861ed1090814cc3972842711ed06e4cc3972831ed1090d24cc3972831ed10905c4cc3972811ed1090d24cc3972811ed10903e4cc39727f1ed109045) else (if block < 133 then 0x4cc3972911ed1090d24cc39728f2711ed0b34cc39728e1ed1090d24cc39728e1ed1090a14cc39728b1ed1090d24cc39728b1ed1090884cc3972891ed1090904cc3972861ed1090aa else 0x4cc3972932641ed0d24cc39729325c1090d24cc3972931ed1c71094cc3972931ed1090d24cc3972931ed02e01f4cc3972921ed1090d24cc3972921ed1090cd4cc3972912711ed0d2)) else (if block < 136 then (if block < 135 then 0x4cc39729d2711ed0454cc39729d2711ed02f4cc3972991ed1090d24cc3972961ed1090d24cc3972932911ed1094cc39729327120501f4cc3972932711ed0b34cc3972932711ed06e else 0x4cc39729e2711ed04e4cc39729e2711ed02f4cc39729e1ed1c002f4cc39729d2711ed0d24cc39729d2711ed0cd4cc39729d2711ed0aa4cc39729d2711ed0904cc39729d2711ed065) else (if block < 137 then 0x4cc39729e2831ed1094cc39729e2711ed0c84cc39729e2711ed0b84cc39729e2711ed0b34cc39729e2711ed0994cc39729e2711ed07b4cc39729e2711ed0734cc39729e2711ed06e else (if block < 138 then 0x4cc3972a12711ed0c84cc3972a02711ed1094cc39729f27120501f4cc39729f2711ed1094cc39729f2711ed02f4cc39729f1ed1c71094cc39729e2921ed1094cc39729e28e1ed109 else 0x4cc3972a82711ed1094cc3972a72711ed1094cc3972a62711ed1094cc3972a52711ed1094cc3972a42711ed1094cc3972a32711ed1094cc3972a22711ed1094cc3972a12711ed109)))) else (if block < 144 then (if block < 141 then (if block < 140 then 0x4cc3972b12711ed06e4cc3972b12711ed02f4cc3972b12711ba0c84cc3972b11ed1c71094cc3972b02711ed0c84cc3972ae2711ed1094cc3972ad2711ed0cb4cc3972ad2711ed0b3 else 0x4cc3972b127b1ed1094cc3972b127120501f4cc3972b12711ed1094cc3972b12711ed0f84cc3972b12711ed0cb4cc3972b12711ed0c84cc3972b12711ed0b34cc3972b12711ed07b) else (if block < 142 then 0x4cc3972bc2711ed1094cc3972bb2711ed1094cc3972bb2711ed0aa4cc3972bb2711ed0654cc3972b92711ed1094cc3972b62711ed1094cc3972b42711ed1094cc3972b32711ed109 else (if block < 143 then 0x4cc3972c42711ed0454cc3972c42711ed0314cc3972c32711ed1094cc3972c22711ed1094cc3972c02711ed1094cc3972bd2711ed1094cc3972bd2711ed0904cc3972bd2711ed045 else 0x4cc3972cd2711ed1094cc3972cc2711ed06e4cc3972c42711ed1094cc3972c42711ed0d24cc3972c42711ed0c84cc3972c42711ed0aa4cc3972c42711ed0904cc3972c42711ed065))) else (if block < 146 then (if block < 145 then 0x4cc3972d72711090d24cc3972d72711090344cc3972d727110901f4cc3972d32711ed1094cc3972d22711ed1094cc3972d127110901f4cc3972d02711ed1094cc3972ce2711ed109 else 0x4cc3972f41ed1090454cc3972f41ed1090314cc3972f41ed10901f4cc3972ef2b11ed1094cc3972ef2ad1ed1094cc3972e21ed1090d24cc3972d92711ed1094cc3972d72711ed0c8) else (if block < 147 then 0x4cc3972f42931ed1094cc3972f42051ed1094cc3972f41ed1090d24cc3972f41ed1090c84cc3972f41ed1090c24cc3972f41ed1090aa4cc3972f41ed1090904cc3972f41ed109065 else (if block < 148 then 0x4cc3972f42e21ed1094cc3972f42db1ed1094cc3972f42d72b11094cc3972f42c41ed1094cc3972f42b11ed1094cc3972f42b11ed0c84cc3972f42ad1ed1094cc3972f42a11ed109 else 0x4cc3972fc2711ed1094cc3972fb2711ed1094cc3972fa2711ed1094cc3972f92f41ed1094cc3972f92711ed1094cc3972f82711ed1094cc3972f72f41ed1094cc3972f42ec1ed109)))))))) else (if block < 224 then (if block < 186 then (if block < 167 then (if block < 158 then (if block < 153 then (if block < 151 then (if block < 150 then 0x4cc3973042711ed1094cc3973032711ed0c04cc3973032711ed0b34cc3973032711ed06e4cc3973002711ed1094cc3972ff2711ed1094cc3972fe2711ed1094cc3972fd2711ed109 else 0x4cc3973062711ed0b34cc3973062711ed07b4cc3973062711ed06e4cc3973062711ed02f4cc3973061ed1c71094cc3973052711ed0be4cc3973052711ed0aa4cc3973052711ed065) else (if block < 152 then 0x4cc3973092711ed1094cc3973082711ed1094cc3973072711ed1094cc3973062f41ed1094cc39730627120501f4cc3973062711ed1094cc3973062711ed0c84cc3973062711ed0c0 else 0x4cc3973112711ed0384cc3973102711ed1094cc39730f2711ed1094cc39730e2711ed1094cc39730d2711ed1094cc39730c2711ed1094cc39730b2711ed1094cc39730a2711ed109)) else (if block < 155 then (if block < 154 then 0x4cc3973182711ed1094cc3973172711ed1094cc3973152711ed1094cc3973142711ed1094cc3973132711ed1094cc3973112711ed1094cc3973112711ed0904cc3973112711ed045 else 0x4cc3973322711ed02f4cc3973312711ed1094cc3973302f91ed1094cc3973301ed1090d24cc39732b3061ed1094cc39732b3031ed1094cc39731b2711ed1094cc39731a27110901f) else (if block < 156 then 0x4cc3973372711ed1094cc3973362711ed1094cc3973352711ed1094cc3973342711ed1094cc3973332711ed1094cc3973322711ed1094cc3973322711ed0b84cc3973322711ed0b3 else (if block < 157 then 0x4cc39733c2711ed0b34cc39733c2711ed07b4cc39733c2711ed06e4cc39733c2711ed02f4cc39733c1ed1c71094cc39733b2711ed1094cc39733a2711ed1094cc3973392711ed109 else 0x4cc39733c2e21ed1094cc39733c28b1ed1094cc39733c2811ed1094cc39733c2791ed1094cc39733c27120501f4cc39733c2711ed1094cc39733c2711ed0c84cc39733c2711ed0b8)))) else (if block < 162 then (if block < 160 then (if block < 159 then 0x4cc3973422711ed1094cc3973412711ed1094cc3973402711ed1094cc39733f2711ed1094cc39733e2711ed1094cc39733d2711ed1094cc39733c3301ed1094cc39733c2f41ed109 else 0x4cc3973482711ed1094cc3973472711ed1094cc3973462711ed1094cc3973452711ed1094cc3973442711ed1094cc3973432711ed1094cc3973432711ed0aa4cc3973432711ed065) else (if block < 161 then 0x4cc39734d2711ed0654cc39734d2711ed0454cc39734d2711ed03e4cc39734c2711ed1094cc39734b2711ed1094cc39734a2931ed1094cc39734a2711ed1094cc3973492711ed109 else 0x4cc3973531ed1090d24cc3973502711ed1094cc39734f2711ed1094cc39734e2711ed1094cc39734d2711ed1094cc39734d2711ed0d24cc39734d2711ed0aa4cc39734d2711ed090)) else (if block < 164 then (if block < 163 then 0x4cc3973582711ed1094cc3973572711090d24cc3973572711090414cc39735727110903e4cc39735727110901f4cc3973552711ed1094cc3973542711ed1094cc3973542051ed109 else 0x4cc3973652711ed1094cc3973642711ed1094cc3973612711ed1094cc3973602711ed1094cc39735f2711ed1094cc39735d2711ed1094cc39735b2711ed1094cc3973592711ed109) else (if block < 165 then 0x4cc39736b1ed1c71094cc39736a27120501f4cc39736a2711ed0b34cc39736a1ed1c71094cc3973692711ed1094cc3973682711ed1094cc3973672711ed1094cc3973662711ed109 else (if block < 166 then 0x4cc39736b27f1ed1094cc39736b27120501f4cc39736b2711ed0f34cc39736b2711ed0cb4cc39736b2711ed0c04cc39736b2711ed0b34cc39736b2711ed06e4cc39736b2471ed0b3 else 0x4cc3973792711ed1094cc3973742711ed0af4cc3973701ed1c71094cc39736e2711ed0d24cc39736e2711ed0b34cc39736b32b1ed1094cc39736b2f41ed1094cc39736b2ef1ed109))))) else (if block < 176 then (if block < 171 then (if block < 169 then (if block < 168 then 0x4cc3973852711a20654cc3973832711ed1094cc3973802711ed1094cc39737f2711ed1094cc39737e2711ed1094cc39737d2711ed1094cc39737b2711ed1094cc39737b2711ed0ac else 0x4cc3973852711ed0b34cc3973852711ed0aa4cc3973852711ed07b4cc3973852711ed06e4cc3973852711ed0654cc3973852711ed0504cc3973852711ed02f4cc3973852711a20aa) else (if block < 170 then 0x4cc3973882711ed0c84cc3973882711ed0aa4cc3973882711ed0654cc3973852711ed1004cc3973852711ed0f14cc3973852711ed0e24cc3973852711ed0c84cc3973852711ed0be else 0x4cc3993972711ed1094cc3973952711ed1094cc39739227120501f4cc3973922711ed0b34cc39738e2711ed0aa4cc39738e2711ed0654cc39738d2711ed02f4cc39738b2711ed06e)) else (if block < 173 then (if block < 172 then 0x4cc39f2711ed1090d24cc39f2711ed10901f4cc39f2711ed10901a4cc39d3972711ed1094cc39b3972711ed1094cc39b2711ed1090654cc39b2711ed10901f4cc39b2711ed10900d else 0x4cc3a13972711ed1094cc3a13062711ed1094cc3a12711ed1090aa4cc3a12711ed1090454cc3a12711ed1090164cc3a12711ed1090094cc3a12711ed0aa01f4cc39f3972711ed109) else (if block < 174 then 0x4cc3aa2711ed0650454cc3a93972711ed1094cc3a73972711ed1094cc3a73972711ed0904cc3a73972711ed0654cc3a63972711ed1094cc3a63972711ed02f4cc3a139727120501f else (if block < 175 then 0x4cc3aa3972711ed07b4cc3aa3972711ed0454cc3aa33c2711ed1094cc3aa2b12711ed1094cc3aa2711ed1090aa4cc3aa2711ed1090504cc3aa2711ed1090454cc3aa2711ed109031 else 0x4cc3af2711ed1090d24cc3af2711ed1090904cc3af2711ed1090884cc3ad3972711ed1094cc3ab3972711ed1094cc3ab3972711ed06e4cc3aa3972711ed1094cc3aa3972711ed090)))) else (if block < 181 then (if block < 178 then (if block < 177 then 0x4cc3b33972711ed1094cc3b33062711ed1094cc3b32711ed1090aa4cc3b32711ed1090814cc3b32711ed1090454cc3b32711ed1090384cc3b32711ed0aa0904cc3af3972711ed109 else 0x4cc3b83972711ed1094cc3b73972711ed1094cc3b63972711ed1094cc3b63972711ed0aa4cc3b63972711ed0454cc3b62711ed1090aa4cc3b62711ed1090454cc3b43972711ed109) else (if block < 179 then 0x4cc3ba3972711ed1094cc3b93972711ed1094cc3b933c2711ed1094cc3b92b12711ed1094cc3b92711ed1090aa4cc3b92711ed1090a14cc3b92711ed1090454cc3b92711ed10903e else (if block < 180 then 0x4cc3bf2711ed0aa0904cc3bf2711ed0aa0454cc3bf2711ed0aa01f4cc3bf2711ed0650454cc3be3972711ed1094cc3bd33c2711ed1094cc3bc3972711ed1094cc3bb3972711ed109 else 0x4cc3bf2b12711ed0454cc3bf2712051ed0454cc3bf2711ed1de0aa4cc3bf2711ed1a91094cc3bf2711ed14e1094cc3bf2711ed1090aa4cc3bf2711ed1090454cc3bf2711ed0d2045))) else (if block < 183 then (if block < 182 then 0x4cc3bf3971ed1c71094cc3bf3852711ed0aa4cc3bf3852711ed0454cc3bf3662711ed1094cc3bf3432711ed1094cc3bf33c2711ed0454cc3bf30b2711ed1094cc3bf2bb2711ed109 else 0x4cc3bf3972711ed0954cc3bf3972711ed0904cc3bf3972711ed07b4cc3bf3972711ed06e4cc3bf3972711ed04a4cc3bf3972711ed0454cc3bf3972711ed0384cc3bf3972711ed02f) else (if block < 184 then 0x4cc3bf39727120501f4cc3bf3972711ed1094cc3bf3972711ed0ec4cc3bf3972711ed0dc4cc3bf3972711ed0d74cc3bf3972711ed0c84cc3bf3972711ed0b34cc3bf3972711ed09d else (if block < 185 then 0x4cc3c539727110901f4cc3c53971ed1090d24cc3c52711ed1090aa4cc3c52711ed1090454cc3bf3b62711ed1094cc3bf3973541ed1094cc3bf3972f41ed1094cc3bf39727125701f else 0x4cc3d13972711ed1094cc3d03972711ed1094cc3cf2711ed1090aa4cc3cf2711ed1090454cc3cd3972711ed1094cc3cc3972711ed1094cc3cb39727110901f4cc3c93972711ed109)))))) else (if block < 205 then (if block < 195 then (if block < 190 then (if block < 188 then (if block < 187 then 0x4cc3da39727110901f4cc3d93972711ed0aa4cc3d93972711ed0654cc3d939727110901f4cc3d83972711ed1094cc3d73972711ed1094cc3d73971ed1c71094cc3d63971ed1090d2 else 0x4cc3df3972710aa01f4cc3df3972710a801f4cc3df39727106501f4cc3df3432711ed1094cc3df2bb2711ed1094cc3de39727110901f4cc3dd39727110901f4cc3da3972711090d2) else (if block < 189 then 0x4cc3df3972711090d74cc3df3972711090b34cc3df39727110906e4cc3df39727110901f4cc3df3972711090124cc3df3972711090094cc3df3972710fa04a4cc3df3972710fa01f else 0x4cc3df39736b2710b34cc3df3972711ed0c84cc3df3972711ed0b34cc3df3972711ed07e4cc3df3972711ed07b4cc3df3972711ed06e4cc3df3972711ed04e4cc3df3972711ed02f)) else (if block < 192 then (if block < 191 then 0x4cc3e239727110901f4cc3e23971ed1c71094cc3e22711ed1a91094cc3e22711ed14e1094cc3df3bf39727101f4cc3df3bf2711ed0454cc3df3b92711ed1094cc3df3aa2711ed109 else 0x4cc3e939733c1ed1094cc3e93971ed1090d24cc3e439733c1ed1094cc3e23bf39727101f4cc3e23973541ed1094cc3e239727120501f4cc3e23972711ed1094cc3e23972711ed04a) else (if block < 193 then 0x4cc3fa3971ed1090454cc3fa3971ed10901f4cc3f739736b1ed1094cc3f739736a1ed1094cc3f73972051ed1094cc3f339727110901f4cc3ed39733c1ed1094cc3ed33c2711ed109 else (if block < 194 then 0x4cc3fa3972711ed0b34cc3fa3972051ed1094cc3fa3971ed1090d24cc3fa3971ed1090b34cc3fa3971ed1090aa4cc3fa3971ed1090a34cc3fa3971ed1090904cc3fa3971ed109065 else 0x4cc3fa3973321ed1094cc3fa3973211ed1094cc3fa3973061ed1094cc3fa3973031ed1094cc3fa3972df1ed1094cc3fa3972b11ed1094cc3fa3972ad1ed1094cc3fa3972931ed109)))) else (if block < 200 then (if block < 197 then (if block < 196 then 0x4cc3fa3f33971ed1094cc3fa3bf3971ed1094cc3fa3973711ed1094cc3fa39736e1ed1094cc3fa39736b1ed1094cc3fa39736b1ed0b34cc3fa39736a1ed1094cc3fa39733c1ed109 else 0x4cc4083851ed1090aa4cc4083851ed1090454cc4073972711ed0d24cc4073972711ed0a14cc4073971ed1090d24cc40439727110901f4cc4003973741ed1094cc3fd3fa3971ed109) else (if block < 198 then 0x4cc40839736b1ed1094cc4083972931ed1094cc4083971ed1090d24cc4083971ed1090aa4cc4083971ed1090904cc4083971ed1090654cc4083971ed1090454cc4083971ed10903e else (if block < 199 then 0x4cc40c3971ed10901f4cc40b3971ed1090d24cc4093971ed1090904cc4083f13971ed1094cc4083da3973851094cc4083bf3971ed1094cc4083973851ed0aa4cc4083973851ed065 else 0x4cc40f3971ed1090d24cc40f3971ed1090884cc40f3971ed10903e4cc40f3971ed10901a4cc40f3971ed1090054cc40f3971ed02e01f4cc40f3871ed1090d24cc40c3973921ed109))) else (if block < 202 then (if block < 201 then 0x4cc40f3972831ed1094cc40f39727120501f4cc40f3972711ed0b34cc40f3972711ed06e4cc40f3971ed1c71094cc40f3971ed1091004cc40f3971ed1090f14cc40f3971ed1090e2 else 0x4cc40f39735733c1094cc40f39734a1ed1094cc40f39733c1ed1094cc40f3972f91ed1094cc40f3972f41ed1094cc40f3972db1ed1094cc40f3972921ed1094cc40f39728e1ed109) else (if block < 203 then 0x4cc40f3fa3971ed1094cc40f3ed3971ed1094cc40f3e43971ed1094cc40f3b92711ed1094cc40f3b91ed1090d24cc40f39737b1ed1094cc40f3973711ed1094cc40f39735d1ed109 else (if block < 204 then 0x4cc4143972711ed1094cc4133fa3971ed1094cc4133972711ed04e4cc4133972711ed02f4cc41139734a1ed1094cc4113971ed1090d24cc40f4073971ed0d24cc40f4023971ed109 else 0x4cc41a3972711ed1094cc4193972711ed1094cc4183972711ed1094cc41639733c1ed1094cc4163972f41ed1094cc4163972711ed1094cc4163971ed1090d24cc4153972711ed109))))) else (if block < 214 then (if block < 209 then (if block < 207 then (if block < 206 then 0x4cc42d2711ed1090454cc42b3972711ed1094cc42939727110901f4cc4213fa3971ed1094cc4203972711ed1094cc41f3972711ed1094cc41d3972711ed1094cc41c3972711ed109 else 0x4cc42e2711ed0aa01f4cc42e2711ed0650454cc42e2711ed0500454cc42d3972711ed09d4cc42d3972711ed0904cc42d3972711ed0454cc42d30b2711ed1094cc42d2711ed1090aa) else (if block < 208 then 0x4cc42e2711ed10907b4cc42e2711ed1090454cc42e2711ed1090384cc42e2711ed1090164cc42e2711ed1090094cc42e2711ed0aa09d4cc42e2711ed0aa0904cc42e2711ed0aa045 else 0x4cc42e2711ed1de0aa4cc42e2711ed1a91094cc42e2711ed14e1094cc42e2711ed1090f14cc42e2711ed1090dc4cc42e2711ed1090be4cc42e2711ed1090aa4cc42e2711ed109081)) else (if block < 211 then (if block < 210 then 0x4cc42e3972711ed0564cc42e3972711ed02f4cc42e3971ed1c71094cc42e3662711ed1094cc42e3432711ed1094cc42e30b2711ed1094cc42e3062711ed1094cc42e2bb2711ed109 else 0x4cc42e3aa2711ed1094cc42e3972f41ed1094cc42e39727120501f4cc42e3972711ed1094cc42e3972711ed0c84cc42e3972711ed0b34cc42e3972711ed07b4cc42e3972711ed06e) else (if block < 212 then 0x4cc4323972711ed1094cc4322711ed10901f4cc4303972711ed1094cc42e42d2711ed0454cc42e41f3971ed1094cc42e3fa3971ed1094cc42e3bf2711ed0454cc42e3b92711ed109 else (if block < 213 then 0x4cc43842e2711ed1094cc4383972711ed1094cc4382711ed1090454cc4363972711ed1094cc4362711ed1090aa4cc4362711ed1090454cc4353972711ed1094cc4333972711ed109 else 0x4cc43b2711ed1090d24cc43b2711ed1090aa4cc43b2711ed1090904cc43b2711ed1090814cc43b2711ed1090654cc43b2711ed1090454cc43b2711ed10901f4cc4393972711ed109)))) else (if block < 219 then (if block < 216 then (if block < 215 then 0x4cc43b41c2711ed1094cc43b3bf2711ed1094cc43b3972711ed1094cc43b33c2711ed1094cc43b3062711ed1094cc43b2bb2711ed1094cc43b2b12711ed1094cc43b2712051ed109 else 0x4cc43f3972711ed0aa4cc43f3972711ed0654cc43f3972711ed0504cc43f2711ed1090aa4cc43f2711ed1090454cc43e3972711ed1094cc43d3972711ed1094cc43b42e2711ed109) else (if block < 217 then 0x4cc4453972711ed1094cc4443972711ed1094cc4433fa3971ed1094cc4433972711ed0b34cc43f43b2711ed1094cc43f42e2711ed0aa4cc43f41f3971ed1094cc43f3972711ed109 else (if block < 218 then 0x4cc4482711ed1090d24cc4482711ed1090aa4cc4482711ed1090904cc4482711ed10906e4cc4482711ed1090654cc4482711ed1090544cc4482711ed1090454cc4463972711ed109 else 0x4cc44e3972711ed1094cc44d43b2711ed1094cc44c3972711ed0564cc44b3972711ed1094cc4493972711ed1094cc4492712051ed1094cc4483bf2711ed1094cc4483972711ed06e))) else (if block < 221 then (if block < 220 then 0x4cc4524162711ed1094cc45233c2711ed1094cc4522f92711ed1094cc4522712051ed1094cc4522711ed1090d24cc4522711ed10909b4cc4522711ed1090884cc4522711ed10901f else 0x4cc45b3972711ed1094cc45a3972711ed1094cc4593972711ed1094cc4593972711ed0994cc4593972711ed02f4cc4583972711ed1094cc4574163971ed1094cc45740f3971ed109) else (if block < 222 then 0x4cc4652bb2711ed1094cc4643972711ed1094cc4633971ed1090d24cc4613972711ed1094cc4603972711ed1094cc45e3972711ed1094cc45d3972711ed1094cc45c3972711ed109 else (if block < 223 then 0x4cc4653971ed1090e24cc4653971ed1090d24cc4653971ed1090884cc4653971ed10903e4cc4653971ed10901a4cc4653971ed1090054cc4653971ed02e01f4cc46533c31d1ed109 else 0x4cc4653972711ed0b34cc4653972711ed0994cc4653972711ed07b4cc4653972711ed06e4cc4653972711ed02f4cc4653971ed1c71094cc4653971ed1091004cc4653971ed1090f1))))))) else (if block < 261 then (if block < 242 then (if block < 233 then (if block < 228 then (if block < 226 then (if block < 225 then 0x4cc4653972f41ed1094cc4653972db1ed1094cc4653972921ed1094cc46539728e1ed1094cc4653972831ed1094cc46539727120501f4cc4653972711ed1094cc4653972711ed0c8 else 0x4cc4653fa3971ed1094cc46539737b1ed1094cc4653973711ed1094cc46539735d1ed1094cc46539735733c1094cc46539734a1ed1094cc46539733c1ed1094cc4653972f91ed109) else (if block < 227 then 0x4cc46d3972711ed1094cc46b3972711ed1094cc46a3972711ed1094cc4693972711ed1094cc4693971ed10901f4cc4663972711ed1094cc4654573971ed1094cc46543b2711ed109 else 0x4cc4743972711ed1094cc4723972711ed1094cc4723971ed1090454cc4714653971ed1094cc4713972711ed1094cc46f3972711ed1094cc46f3971ed1090d24cc46e3972711ed109)) else (if block < 230 then (if block < 229 then 0x4cc47a3971ed1090884cc47a3971ed1090654cc47a3971ed1090454cc47a3971ed10901f4cc47a2bb2711ed1094cc4783972711ed1094cc4773972711ed1094cc4753972711ed109 else 0x4cc47a3972b11ed1094cc47a3972a31ed1094cc47a3972931ed1094cc47a3972711ed1094cc47a3972051ed1094cc47a3971ed1090d24cc47a3971ed1090aa4cc47a3971ed109090) else (if block < 231 then 0x4cc47a42e3971ed1094cc47a41c3971ed1094cc47a40f3971ed1094cc47a3bf3971ed1094cc47a39736b1ed1094cc47a39733c1ed1094cc47a3973061ed1094cc47a3972bb1ed109 else (if block < 232 then 0x4cc47f3972711ed05c4cc47f3971ed1090d24cc47e3972711ed1094cc47d3972711ed1094cc47a4653971ed1094cc47a45c3971ed1094cc47a43b3971ed1094cc47a43b2711ed109 else 0x4cc4813972711ed1094cc48039727110901f4cc47f47a3971ed1094cc47f4653971ed0d24cc47f3972711ed1094cc47f3972711ed0d24cc47f3972711ed0aa4cc47f3972711ed065)))) else (if block < 237 then (if block < 235 then (if block < 234 then 0x4cc4883971ed1090aa4cc4883971ed1090904cc4883971ed10906e4cc4883971ed1090654cc4883971ed10905e4cc4883971ed1090454cc4833972711ed1094cc4823972711ed109 else 0x4cc4884593971ed1094cc4883bf3971ed1094cc48839736b1ed1094cc48839731c1ed1094cc4883973031ed1094cc4883972931ed1094cc4883972711ed06e4cc4883971ed1090d2) else (if block < 236 then 0x4cc4913972711ed1094cc4903972711ed1094cc48f3972711ed1094cc48e47a3971ed1094cc48d39727110901f4cc48b3972711ed1094cc4893972711ed1094cc4893972051ed109 else 0x4cc49c4653971ed1094cc49c3972711ed1094cc4993972711ed1094cc4983972711ed1094cc4953972711ed1094cc49339733c1ed1094cc4933972711ed1094cc4933971ed1090d2)) else (if block < 239 then (if block < 238 then 0x4cc4a339727110901f4cc4a33971ed1c71094cc4a23972711ed1094cc4a13972711ed1094cc4a03972711ed1094cc49f3972711ed1094cc49e3972711ed1094cc49d3972711ed109 else 0x4cc4a83972710fa0954cc4a83972710fa01f4cc4a83972710aa01f4cc4a839727106501f4cc4a839727106301f4cc4a83971ed1c71094cc4a339727120501f4cc4a33972711ed095) else (if block < 240 then 0x4cc4a83972711ed0b34cc4a83972711ed06e4cc4a83972711090d74cc4a83972711090b34cc4a839727110906e4cc4a839727110901f4cc4a83972711090124cc4a8397271109009 else (if block < 241 then 0x4cc4a847a3971ed1094cc4a83fa3971ed1094cc4a83bf39727101f4cc4a839736b2710b34cc4a83972f41ed1094cc4a83972ef1ed1094cc4a839727120501f4cc4a83972711ed0cb else 0x4cc4af3971ed1c71094cc4ae39727110901f4cc4ad47a3971ed1094cc4ad3972711090d24cc4ad39727110901f4cc4aa39727110901f4cc4a939727110901f4cc4a84a339727101f))))) else (if block < 251 then (if block < 246 then (if block < 244 then (if block < 243 then 0x4cc4bc3972711ed1094cc4b93972711ed1094cc4b83972711ed1094cc4b839727110901f4cc4b83971ed1090d24cc4b63972711ed1094cc4b439727110901f4cc4b13971ed1090d2 else 0x4cc4c03972711ed02f4cc4c03852711ed0454cc4c02bb2711ed1094cc4c02b12711ed0454cc4c02b02711ed0454cc4bf3972711ed1094cc4be3972711ed1094cc4bd3972711ed109) else (if block < 245 then 0x4cc4c03972711ed09d4cc4c03972711ed0954cc4c03972711ed0904cc4c03972711ed07b4cc4c03972711ed06e4cc4c03972711ed04a4cc4c03972711ed0454cc4c03972711ed038 else 0x4cc4c03fa3971ed1094cc4c03bf2711ed0454cc4c039727125701f4cc4c03972711ed0ec4cc4c03972711ed0dc4cc4c03972711ed0d74cc4c03972711ed0c84cc4c03972711ed0b3)) else (if block < 248 then (if block < 247 then 0x4cc4c43972711ed0904cc4c43972711ed0454cc4c33972711ed0b34cc4c04a839727101f4cc4c047a3971ed1094cc4c043b2711ed1094cc4c042e2711ed0454cc4c042d2711ed045 else 0x4cf4cc3972711ed1094ce4cc3972711ed1094cc4ca3972711ed1094cc4c939727120501f4cc4c73972711ed02f4cc4c53972711ed0aa4cc4c53972711ed0454cc4c43972711ed0c8) else (if block < 249 then 0x4d34cc2b32711ed1094d33972711ed1090904d33972711ed1090654d33972711ed1090124d33972711ed10900d4d33972711ed06501f4d24cc3972711ed1094d14cc3972711ed109 else (if block < 250 then 0x4d44cc40f3971ed1094d34cc4693971ed1094d34cc4322711ed1094d34cc39727120501f4d34cc3972711ed1094d34cc3972711ed0aa4d34cc3972711ed06e4d34cc3972711ed065 else 0x4d83972711ed1090384d83972711ed1090314d83972711ed0650454d82b12711ed1090454d74cc3972711ed1094d54cc3972711ed1094d54cc3972711ed02f4d44cc4653971ed109)))) else (if block < 256 then (if block < 253 then (if block < 252 then 0x4d84cc3972711ed07b4d84cc3972711ed0654d84cc2bb2711ed1094d84cc2b12711ed1094d83973062711ed1094d83972b12711ed1094d83972711ed1090904d83972711ed109065 else 0x4dc4cc3972711ed0654dc3972711ed1090904dc3972711ed1090654d94cc3972711ed1094d84cc4723971ed1094d84cc42e2711ed1094d84cc3972711ed1094d84cc3972711ed0aa) else (if block < 254 then 0x4e03972711ed1090814e03972711ed1090654e03972711ed1090504e03972711ed0aa0904df4cc3972711ed1094dd4cc3972711ed1094dc4cc3972711ed1094dc4cc3972711ed090 else (if block < 255 then 0x4e14cc3972711ed0b34e04cc43b2711ed1094e04cc42e2711ed1094e04cc3972711ed1094e04cc2b12711ed1094e042e3972711ed1094e042e2711ed1090aa4e03972711ed109090 else 0x4e44653971ed1090d24e43972711ed1090904e43972711ed1090884e43972711ed1090654e43972711ed10905c4e34cc3972711ed1094e24cc3972711ed1094e14cc3972711ed109))) else (if block < 258 then (if block < 257 then 0x4e74cc3972711ed1094e64cc3972711ed1094e54cc3972711ed1094e44cc47a3971ed1094e44cc4653971ed1094e44cc40f3971ed1094e44cc3972711ed1094e44653972711ed109 else 0x4e93972711ed1090904e93972711ed1090654e93972711ed0aa0904e93972711ed0900654e93972711671090654e92bb2711ed1090904e92bb2711ed1090654e84cc3972711ed109) else (if block < 259 then 0x4e943b2711ed1090904e943b2711ed1090654e94363972711ed1094e93bf3972711ed0904e939730e2711ed1094e93972bd2711ed1094e93972711ed18f1094e93972711ed16b109 else (if block < 260 then 0x4e94cc2bb2711ed0aa4e94cc2bb2711ed0654e94cc2b12711ed0aa4e94c03972711ed0904e94c03972711ed0654e947a3971ed1090904e947a3971ed1090654e946f3972711ed109 else 0x4e94cc3972711ed0654e94cc3972711ed0504e94cc3972711ed02f4e94cc3972711670654e94cc3971ed1c71094e94cc35f2711ed1094e94cc2cd2711ed1094e94cc2bb2711ed109)))))) else (if block < 280 then (if block < 270 then (if block < 265 then (if block < 263 then (if block < 262 then 0x4e94cc3972711ed0f14e94cc3972711ed0e24e94cc3972711ed0c84e94cc3972711ed0be4e94cc3972711ed0b34e94cc3972711ed0aa4e94cc3972711ed07b4e94cc3972711ed06e else 0x4e94cc43b2711ed0654e94cc42e2711ed0aa4e94cc3fa3971ed1094e94cc3bf2711ed0aa4e94cc3972f41ed1094e94cc39727120501f4e94cc3972711ed1094e94cc3972711ed100) else (if block < 264 then 0x4e94cc47a43b1ed1094e94cc47a3971ed1094e94cc47a3971ed0aa4e94cc47a3971ed0654e94cc47a2bb1ed1094e94cc4492711ed1094e94cc43b2711ed1094e94cc43b2711ed0aa else 0x4ef4cc3972711ed1094ee4cc3972711ed1094ed4cc3972711ed0684ec4cc3972711ed1094ea4cc3972711ed0674e94dc3972711ed1094e94cc4ad47a3971094e94cc4893971ed109)) else (if block < 267 then (if block < 266 then 0x4f74cc3972711ed06e4f74cc3972711ed0654f74cc3972711ed0454f64cc3972711ed1094f54cc3972711ed1094f54cc3971ed1c71094f34cc3972711ed1094f24cc3972711ed109 else 0x4f94cc2cc2711ed06e4f94cc2bb2711ed1094f93972711ed18e06e4f84cc3972711ed0aa4f84cc3972711ed0654f74cc3972711ed0d24f74cc3972711ed0aa4f74cc3972711ed090) else (if block < 268 then 0x4f94cc3972711ed0b34f94cc3972711ed07e4f94cc3972711ed07b4f94cc3972711ed0734f94cc3972711ed06e4f94cc3972711ed02f4f94cc39727119f06e4f94cc3972211ed06e else (if block < 269 then 0x4f94cc43b2711ed1094f94cc3fa3971ed1094f94cc3df39727106e4f94cc39732b1ed1094f94cc3972891ed1094f94cc3972711ed0e44f94cc3972711ed0c84f94cc3972711ed0c0 else 0x4fa4cc2bb2711ed1094fa3972711ed18f1094fa3972711ed16b1094f94cc4a839727106e4f94cc4883df3971094f94cc4883971ed06e4f94cc47a3971ed1094f94cc4482711ed06e)))) else (if block < 275 then (if block < 272 then (if block < 271 then 0x4fa4cc47a3971ed1094fa4cc4492711ed1094fa4cc43b2711ed1094fa4cc39727120501f4fa4cc3972711ed1094fa4cc3972711ed06e4fa4cc3971ed1c71094fa4cc2cd2711ed109 else 0x5014cc39727110908b5014cc3972711090885014cc39727110901f4fd4cc4653971ed1094fd4653972711ed1094fb4cc4653971ed1094fb4cc40f3971ed1094fa4cc4893971ed109) else (if block < 273 then 0x5054cc4653971ed1095054cc4593971ed1095054cc40f3971ed1095054cc3971ed1090d25034cc4a83971ed1095034cc4a33971ed1095034cc3972051ed1095014cc3972711090d2 else (if block < 274 then 0x5094cc3972711ed06e5094cc3971ed1c71095094cc2f42db1ed10950940f3973221ed10950940f3972e21ed1095084cc3972931ed1095074cc3972711ed0d25074cc3972711ed088 else 0x5094cc3973301ed1095094cc3972f41ed1095094cc3972e21ed1095094cc39728b1ed1095094cc3972811ed1095094cc3972791ed1095094cc39727120501f5094cc3972711ed0b3))) else (if block < 277 then (if block < 276 then 0x5094cc4524161ed1095094cc45240f1ed1095094cc4163971ed1095094cc40f3971ed1095094cc40f2db1ed1095094cc3fa3971ed1095094cc3e93971ed1095094cc3af2711ed109 else 0x5094fd4cc3971ed1095094e43972711ed1095094cc49c3971ed1095094cc4933971ed1095094cc47a3971ed1095094cc4654521ed1095094cc4653971ed1095094cc4652db1ed109) else (if block < 278 then 0x5113973062711ed1095113972b12711ed10950d4cc3972711ed10950c4cc3972711ed07350c4cc3972711ed06e50c4cc3972711ed02f50a4cc47a3971ed1095095014cc465397109 else (if block < 279 then 0x5164cc3972711ed1095154cc3972711ed1095144cc3972711ed1095114cc42e2711ed1095114cc3972711ed1095114cc3062711ed1095114cc2b12711ed10951142e3972711ed109 else 0x51a4cc3971ed1090aa51a4cc3971ed10909051a4cc3971ed10908151a4cc3971ed10907b51a4cc3971ed10907551a4cc3971ed10906551a4cc3971ed10904551a4cc3971ed10901f))))) else (if block < 289 then (if block < 284 then (if block < 282 then (if block < 281 then 0x51a4cc3973061ed10951a4cc3972f91ed10951a4cc3972b11ed10951a4cc3972931ed10951a4cc3972711ed10951a4cc3972711ed07b51a4cc3972051ed10951a4cc3971ed1090d2 else 0x51a4cc4a83971ed10951a4cc4653971ed10951a4cc42e3971ed10951a4cc4163971ed10951a4cc40f3971ed10951a4cc3bf3971ed10951a4cc39736b1ed10951a4cc39733c1ed109) else (if block < 283 then 0x5204cc3972711ed10951e4e94cc3971ed10951e4cc3bf3971ed10951e4cc3972711ed10951c4cc3972711ed10951a5144cc3971ed10951a5094cc3971ed10951a4e94cc3971ed109 else 0x52e4cc3971ed1090d252e4cc33c2711ed10952e4cc2b12711ed10952e4cc2a12711ed10952a4cc3972711ed1095294cc3972711ed1095274cc3972711ed10952051a4cc3971ed109)) else (if block < 286 then (if block < 285 then 0x52f4cc3972711ed10952e51a4cc3971ed10952e5094cc3971ed10952e4cc46533c1ed10952e4cc42e2711ed10952e4cc4162711ed10952e4cc39733c1ed10952e4cc3972711ed109 else 0x5353972f92711ed1095353972b12711ed1095353972a12711ed1095344cc3972711ed1095334cc3972711ed1095324cc3972711ed1095314cc47a3971ed1095314cc3972711ed109) else (if block < 287 then 0x5364cc3972711ed10953551a4cc3971ed1095354cc4653971ed1095354cc40f3971ed1095354cc3972711ed10953546539733c1ed1095354653972711ed1095353973062711ed109 else (if block < 288 then 0x5404cc3972711ed0b353f4cc39727110901f53b51a4cc3971ed10953b4cc3972711090d253b4cc39727110908453b4cc39727110901f5384cc3972711ed1095374cc3972711ed109 else 0x5454cc3972711ed0815454cc3972711ed07b5454cc3972711ed0655454cc3972711ed0455444cc3972711ed1095434cc3972711ed1095424cc3972711ed1095404cc3fa3971ed109)))) else (if block < 294 then (if block < 291 then (if block < 290 then 0x5474cc3972711ed0aa5474cc3972711ed0655464cc3bf2711ed1095464cc3972711ed0905464cc3972711ed0455454cc3972711ed0d25454cc3972711ed0aa5454cc3972711ed090 else 0x5483973062711ed07b5483972f42b11ed1095483972bd2711ed1095483972b12711ed1095483972b12711ed0c85483972b12711ed07b5483062b12711ed1095474e93972711ed109) else (if block < 292 then 0x5484cc2b12711ed1095484cc2b12711ed0c85484cc2b12711ed07b5484933972711ed10954842e3062711ed10954842e2b12711ed10954839730e2711ed1095483973062711ed109 else (if block < 293 then 0x5484cc3972711ed06e5484cc3972711ed02f5484cc39727117c07b5484cc3971ed1c71095484cc37b2711ed1095484cc35d2711ed1095484cc2f42b11ed1095484cc2bb2711ed109 else 0x5484cc3972861ed1095484cc39727120501f5484cc3972711ed1095484cc3972711ed0e75484cc3972711ed0c85484cc3972711ed0b35484cc3972711ed07e5484cc3972711ed07b))) else (if block < 296 then (if block < 295 then 0x5484cc47a3971ed1095484cc43b2711ed1095484cc42e2711ed1095484cc42e2711ed07b5484cc3fa3971ed1095484cc3b32711ed1095484cc3a12711ed1095484cc3972f41ed109 else 0x54851a4cc3971ed10954851a4cc3971ed07b54851a4cc2b11ed10954851a3973061ed10954851a3972b11ed1095485114cc2711ed1095485113972711ed1095484e03972711ed109) else (if block < 297 then 0x54b4cc2bb2711ed10954b39730e2711ed10954b3972bd2711ed10954a4cc3972711ed1095494cc3972711ed10954853b51a4cc39710954851e4cc3971ed10954851a4cc42e1ed109 else (if block < 298 then 0x54c4cc3972711ed07b54c4cc3972711ed06e54b51e4cc3971ed10954b51a4cc3971ed10954b4cc47a3971ed10954b4cc43b2711ed10954b4cc3972711ed10954b4cc3972711ed07b else 0x55351a4cc3971ed1095524cc3fa3971ed10954d4cc3972711ed10954c4cc3972711ed07e)))))))))
private def f5Key (i : Nat) : Nat := readPacked f5KeyBlocks 18 i
private def f5CutsBlocks (block : Nat) : Nat :=
  (if block < 149 then (if block < 74 then (if block < 37 then (if block < 18 then (if block < 9 then (if block < 4 then (if block < 2 then (if block < 1 then 0x4200000804000224e700000000804000324ce00000010800001227c604200000000080234a70000000800008023fe744000000800000224ef8000000080000002dee80000000804000025460 else 0x408000000351404100000800000224cf84100000800000224c784000000800000224e782000008800000224ef44000000804000224ef15000000800040224af00200000804000125ef0) else (if block < 3 then 0x4000000820000224af020020008040002254642080000800000224464000000080400022def10000040804000039ee00000000804000225ef5000000080400022def1100000080000000c6e0 else 0x8000000000814e74200000800000023deb440000008000002244e800000008000012254680000000800000227c68100200080000022c46000000008040002054600000001800000324af0)) else (if block < 6 then (if block < 5 then 0x804000201ef00000000804000201af00000000804000201af00000400880000324ef01000000a000002244e000000008040003244640000000804800324c601000000800000227c60 else 0x4000000800000224ef8000000000400022feb44000000800000224ef84000000800000224af8000000000000023fabc4000000800000224ad80000000804000324af00000000810000200ef8) else (if block < 7 then 0x800000324ef80000000800000324ef84000000800000224af80000000804000324ef00000000804000324af00000000804000324af00000000804000324ad00000000800000201ef8 else (if block < 8 then 0x20008440002214604000000800000224ef84004000004024224ce0000000080402422dca44000000800000224ef84000000800000224af8000000000400022feb44000000800000224af8 else 0x4000000800000224ef84000000800000224ef84000000800000224ef84000000800000224ef840000008000002206f840000008000002206f820020008040002254644002000800000224468)))) else (if block < 13 then (if block < 11 then (if block < 10 then 0x80000022def85000001800000224ef00000000000000224ff32000000800000224ef62000000800000224ef6100000180000022cef4180080080400000dae02001000900000020674 else 0x4000082a06f40000000804004325460000000000410022cf70100800080004022ce7040000008108000346784000000800000224ef840000008000002206f860000000000002307f0) else (if block < 12 then 0x2000000808000224ed62000000800000234ef40000000804000225ef12000000800000224ef6100000180000022cef4000000100000022caf6000000080400022def120000048080002206b0 else 0x6000000800008224ed04000000800000224ef84000000800000224af84000000800000224ef84000000800000224ef8200000000000023fe740000000804000225ef52000000808000224ed6)) else (if block < 15 then (if block < 14 then 0x21000208000002206b04000000804000224ef14000000000001224af24000000804000224ef14000000804000224ef14200000804000224e704000000804000224ef16000000800000234ef0 else 0x8800400624eb8000000080400022def100000004202002206f440040108000010256784000000804000224ef11000000800040324e705000000800040224e704000000804005224460) else (if block < 16 then 0x800000c002efe120000088000002b5ce0200000a8000010a5ce04000000800000224ef84000000800000224ef84000000800000224ef8000000000400022feb44000008000400624ef0 else (if block < 17 then 0x81000080cee84000000800000204cf84004000800000004ef1000000080000002fef10000000800000635ce00000000800000435ce00000000800000024ce8000008080004022cfe1 else 0x8000400635ca0220000080000043ceb0000000880400020eea1000400000040000cef002000008100000066f80000000800000224cfc0000000800000024ce8000000081000080cef8))))) else (if block < 27 then (if block < 22 then (if block < 20 then (if block < 19 then 0x800000635ce00000018800000225ce90000000800400225ce00000000000000225ce00000009400400224ca10000000001000c376f02000008000000634ca02000008001400234ca0 else 0x6000000080000280ef07000002800001084ce00000000800000635ce00000009c00000225ce10000001800280614ce00000000400000030cf40000001800000614cea0000008820000634ce8) else (if block < 21 then 0x4000000000000004ef040040008040000066700000000800000827c690000010800000036c680000001800001a236604000000c80018210ce04000001800010224ce02000000800011025ce0 else 0x40000008010082056e840040008000002206f04000001000040022ff100040108004000146f1000000000100002fce84004000000000004ef102040008000008166f00004000800001a1c670)) else (if block < 24 then (if block < 23 then 0x60000008000004346b0000400000100001cef020000088000480546e440040088002000066f160040080000000346f00000000801000834cf0000000040000021d6d040200088010082144e8 else 0x4004000000000014ef00004000c0000000f6f14004000801000004ef0000000000100043e6f1000000080000040c6f14000001801000614ce80000010000000036c6102000088000000146b4) else (if block < 25 then 0x81000002ec650208000a0001002ceb40000008a1001020eee4020000080000012cca5020000081000001c6b540040000010102204f050040018000102306e00000000800001223461 else (if block < 26 then 0x80008023dee4000000880004001fef40210000001000024eb6000000881000020eee502100088010000056b40010000801000025c64020000081000003c4e400000008000003395f4 else 0x20000800000003ded4000000880000021f6f4020000080000042def4020000080000003deb4000000880008021dce4020000800000001d6f4000000881000021eee4000000880000060fea4)))) else (if block < 32 then (if block < 29 then (if block < 28 then 0x4200000800000027e70020000001000001ce700010000800000417e704000001800001220e704200000800080224a70020000080000013deb40000008800002035ce40000088810002234ce4 else 0x2100008100000256f0000000081000002fef00000008800000217ee0000000080c000227ce04000000800000206e704000000800024217e60020000080000003cef04204000800000004e70) else (if block < 30 then 0xa1004001caf1020000081000001ce700210000000000035eb2020000881000001c6f002000008100000246b00200000800000014e30020000080000042def002100008100000246f0 else (if block < 31 then 0x81800000227de04000000c00000204cf05001000800040015af0100000080084002cef04004002800000004af150000008000400042f04000002800000027af1000000081004001eef0 else 0x300001800000024eb40100009800000206ee40000009800000225ce060000008000082206d06000008000020225ec0000000080080802ced54000008800008224cc060000008000082206d0))) else (if block < 34 then (if block < 33 then 0xc80000062dce0000000881000023cce40000028000400224ca40000000800000617ee0000000800000062dca40010008000400225ca44200000c00000206c600000009800080204ce4 else 0x800002124cec000008081000200c67c0000028800000234ce4000000080800863dce0000000080000002de9c000000081c00022ecc40100008800000216ee4000000080c000227ce0) else (if block < 35 then 0x80814843d8f0010000080000002d89c010000081c10022e8c4000800080800022cce8000800080800022ccc80000000a0800022cce80000000a00002025cec0000000814102224ce4 else (if block < 36 then 0x800c0021eee4020000080080021ee60000000080080012ccac000000081080001c63c000000081000003c4e5000000081000002f4e51000000a0080012cc241000000a1080001c634 else 0x200000880080020dc64000000881080000ce75000000880080020de2c0210000801000025ce4000000080000012ccc24018000800000214cc8000000080000012ccf8200000081000001deb0)))))) else (if block < 55 then (if block < 46 then (if block < 41 then (if block < 39 then (if block < 38 then 0x80000012cce0000000081000040deb14010000800000605ce800000008100000274a14001008800000225ec84000008800000204cc84004002800000004af1000000000080002deb7 else 0x40180008000002306c8001800080090020d86c000000080090023d82c00004008040003290e44000020800000007ef1000000080080002de9c000000081c80022ec440000000800000124ce8) else (if block < 40 then 0x20010008000000206e42000800c000002254e420000008000000206e4100004080000022da4040000008000002206f850180018000002206e040190008000002316c840000008000002206d8 else 0x21802000224ef20000000002000235ef010000008000000086f00001020800000038c500100040804000031e6000110408000000184402000000800000004ef42000000000000004ef6)) else (if block < 43 then (if block < 42 then 0x80000002fef1000000080000001cef120000008000002206f4100000080080002cef0000000080000002fef10001000804000221c600101800800010235ec00000800804000201ae0 else 0x800000025ce00000000c00000235ce01000000800000004ef0000000080c000225ce00001000804000205ee00000000804000225ce0100000080080002cef0000400080000000cef1) else (if block < 44 then 0x2000000000000231ce00100001800000231ca0100100080000000cef52000000800000020cf40000000800000034ce00000000800000235ce20000000800000225ce00000000800008235ce0 else (if block < 45 then 0x4000000820000220e704000000820000224a7000000008000082114f40000000800008214cf42000000800000220cf420000008000002002e420000008000000002f40100000800000235ed0 else 0x1c080002004f000000008040002014f02000000c08000204cf020000000000082296b040000008200000042f040000008200000206f000000000200002154e000000008000002254e0)))) else (if block < 50 then (if block < 48 then (if block < 47 then 0x20000000000002358d400000004000022a06f020000008000020042f020000008000020206f001000018000002154a000000008000002344e02000000800002220e702000000800002224a70 else 0x500000015cc10000000000020835cf400010008200002104740000000900000015ca50000005900000005cc200000009040000058f00000000800000020cf50100000804000225894) else (if block < 49 then 0x50000014020202206e020000008000002296b020000008020202206b02000000d000000258f42000800d000000048f40001000804000225c1401010008040002014700000000100000815ce0 else 0x280000002fe70000000281000001ce70000000201004001de3000400010000012296710000041804000208c7010000408000002282e0100000080000020c4f060000004000002206f0)) else (if block < 52 then (if block < 51 then 0x804000201e74000000800000001d6b1020001000004002deb1000000001004001deb14000000820000027ed10020000810000028edc4000002800000200a70000000280000120c6f0 else 0x1000000a00800024e700004000a00000004e710000000a00000027e710000000a10000014e710004000200010004e7100080002000000046f300004008040003296300000000800101b23670) else (if block < 53 then 0x8000a80010204ce01000000a00800024ed41004000a00000020ed11008000a00000026ed11000000a10000030ed41008000a00000214cc01000000a00000200a700000000200000b146f0 else (if block < 54 then 0x100000080000012c6f0000000080000102d6f1100004080000000ce600000000a800000046f00000400200010824ef20004000200010804ef00008000200010826ef00000000210010804ef0 else 0x214000000040005eb10000000000040a34ca04021000800000225ec85004000800000020ed14020000800000204cc8000000080000012d0a100000008440000214e000000018000000296f1))))) else (if block < 64 then (if block < 59 then (if block < 57 then (if block < 56 then 0x4008000000010026ef1000000001001080cef04008000800010204ce84009000800000234ec81000000810000038ed44008000800000214cc800000010000010250e1100000000084002deb0 else 0x1000804000211ee00000000804000201e7000110408000000154500010000804000204ee40000011800000205ee040000000020140076f1100000080280400d6b01000040800000028e40) else (if block < 58 then 0x18000003314f00000000810000200e780000000814000000ef00000000804800001ef00004000804000001ef00000000804000003ef00000000804000011ef000000008040002016f0 else 0x1080000002f4610000000800000003ef100000008000012234f10004000000001027471000001080000122fce00000010800001207cf000000018000010214600000000810000036460)) else (if block < 61 then (if block < 60 then 0x4001000800000015af80000000a0080002caf82000000a1000023c8e00000000a1000101caf040000008000002242f84004000800001004af1000000081000022a4f1000001081000002ece1 else 0x1000001feb00010000800000017eb120000080000002396b0000000000400023b6b04000000800000225ee840000008000002206d840000008000002206d84000000800001027af1) else (if block < 62 then 0x400000000002746000140000000000274600004000800000001ef140000008000010048f80000000000000a36ca00001000004000207ea4000001000000003feb1000000000400002fef0 else (if block < 63 then 0x1800000121560000400001000002ece1000400001100002e4e000000000010002056e00000000800000201e7800000008000002234f10204000000000207ee140040028000002248e1 else 0x81080003442000000008018000354200000000804800100ef000000018008003284f00010400801800224de0000000080084013d4300010000804800224ee40000000810000020574)))) else (if block < 69 then (if block < 66 then (if block < 65 then 0x8040003242f0000000080400011daf0000400000080083cce020000008008003204f00214000801800024ce0000000000080083feb00000000a0080002caf820000008008002284f0 else 0x8040003206d0000000080480012caf00001000804000114af000040028000003248e10004001800000104af10000000800001126af50000001800000126af10000000a1400022c8e0) else (if block < 67 then 0x8000003206f80214000800800025ca1000001081080002cca1001001081080002442100000008008012294b00000000804000324ee24010000804000204cc000000008040003206d0 else (if block < 68 then 0x10000800800024ef80004000801000104ef0001000080000002eef10000000801000126ef0000000081100020cee10010000801000005ef04010000801000204ce800000008000003206f8 else 0x90000120f2f14011000800000204eea4001000804000104af00001000004000207ea40001000800000215af80001000804000201ee00000000804000201ce00001000800000304eea))) else (if block < 71 then (if block < 70 then 0x182021c6f2000400000002020f6f11005000000020027cc1000100001002003ecc400010000000012316d0000000080482020d6b0000001080002020f6b10000000b0080020c2f8 else 0x40020008040003248f020020008000002614f000020008000012258f800020008100002205f400020018000000210601205000800820025c85000100181082802cc84000100080080022969c) else (if block < 72 then 0x20010000002230f100020010000002278610001000844024001ca40000000804000229e3000000008040242206b00001000840010231ec04000000800000220e5840100008400000306d0 else (if block < 73 then 0x300081402400c8e400030008040002212d0000300080400020585020020008008002290b0000200080084023d8200005000044020201ce04004001000000220e715004001000004220ee0 else 0x80000001def84000000800000214ce84000000800000204cf80000000800000224ce86000000800020034cf06000000800000214ce0000000080000022deec00070008010240058e8))))))) else (if block < 111 then (if block < 92 then (if block < 83 then (if block < 78 then (if block < 76 then (if block < 75 then 0x20000080000002396f040000008000002206f85000001800000224ee04000000800000234ee86000000800000234ee040000008000000046f8000000080000001def84000000800000214ce8 else 0x40000008000002206f80000000800000224ef84000000800000224eea60000000000000146f040000008000000046f84000001800000004ef14000000800000214ce80000000800000234de0) else (if block < 77 then 0x40000008000002206f80000000800100225eec60000000000042306e06000000000000034e7000000008000042396e84000000800000234ee840000008000002206f80000000800100225ee8 else 0x40000008000000006f80000000810000025ef840000008000000206f84004000800000004ef140000008000000006f84000000804000024ef140000008000000206f80000000800000115ef1)) else (if block < 80 then (if block < 79 then 0x100008100000146f14000000800000214ce840000008000002206f85000000800000225fe02000000a1000001cef04000000800000215ce84000000800000215ce840000008000000006f8 else 0x40000008000002206f84000000800000235ee82000000a1000001cef04000000800000215ce84000000804000205ce840000008000000206f84004000800000004ef10000000800000117ef0) else (if block < 81 then 0x8100002386f160000000000000146f00000000010000a386f040000008000000046f8000000081000001cef14000000800000035678000000081400020eee0000000080c000225ce0 else (if block < 82 then 0x4000000804000225ce840000008000000042f8000000080080002cef84000000800000027ef14000000801000027ef04000000800000225eea40000008000000006f140000008000000206f8 else 0x4000000800000027ef14004000800000035ef04000000800000027ef14000000800000235ee800000008000000042fc4001000800000215ee84000000800000225ee04000000800000235ee8)))) else (if block < 87 then (if block < 85 then (if block < 84 then 0x80400020f2b00001000804000205ee040000008000000046f840000008000000042f8000000000000083ded0000000080000002deb8002000000000081d2b440000008000000242d8 else 0x40000008000002206f80000000800000224ef84000001800000004ef10000000800000a34ce04000000800000204cea40000008000000046f820000080000000396b0000000000000083ded0) else (if block < 86 then 0x40000008000002346e81000001800080225ce4000000080000001d6f140000008000002206f84000000800000234ee84000001800000004ef14000000800000214ce84000000804000204ce8 else 0x80400020dce040000008000000006f840000008000000206f860000000000000306f040000008000000206f860000000000000146f040000008000000046f84004000800000004ef1)) else (if block < 89 then (if block < 88 then 0x4001000800000215ee80000000800000224ee84000000800000225eea4000000800000225ce840000008000000206f860000000000000146f060000000000000146f0000000081400020eee0 else 0x40000008000000042f8000000080080002cef840000008000000242f8000000080080002cef84000000800000025efa0000000000000234ee26000000000000035ef2000800080000000c2f8) else (if block < 90 then 0x40000008000000042f8000000080000002deb8000000080000002deb86000000000000025ef24000000800000225eea40000008000000046f840000008000000042f8000000080080002cedc else (if block < 91 then 0x804000225ee04000000800000215ee84000000804000225ce840000008000000046f840000008000000046f8000000080080002cedc200000000000000c6f24001000800000205eea else 0x8000000042fc0001000800000005ebc00200000000008142f46001000000000215ee0200000080000001d2b04001000800000215ee84000000800000225eea0000000804000205ee0))))) else (if block < 101 then (if block < 96 then (if block < 94 then (if block < 93 then 0x4000000004000825ef06000000000000035e5040000008000000046f8000000080000001d6b14001000800000015af800000008000000196b1000000080400020f2b00001000804000205ee0 else 0x81c6f00001000804000205af000000000040008086f02001008000000015eb420000080000000396b040000008000000042f8000000000000083ded0000400080400002ded0) else (if block < 95 then 0x40000008000000046f8000000080000002de1c40000008000000042f8000000080000002de1c4000000800000035e58000000080000002deb8000000000000081c6f040000008000000046f8 else 0x100001080000002dce04000000800000004ef800000008000002146e0000000080000002da9c000000000000081c6f04020000000000835a50000000080000001d6b84000000800000035a58)) else (if block < 98 then (if block < 97 then 0x4000000800000224ce84000000800000024ce84000000800000224ce240000008000000046f8001000000000083cce05000000000000004ff000000008000002056e040000008000000046f8 else 0x800000827ef40000000814020022cf44000000800000215ce84000000800000004ef85004000800000224c60100000081000023cc6040008008000002246e84000000800000024ce8) else (if block < 99 then 0x804020205ee00001001810000022cf44000000804000205ce04000000004000804ef040000008000002046e00000000804000224ce02000000800000234ce040000008000000046f8 else (if block < 100 then 0x800000031eb400000808040002052b44000000800000004af86000000000000234ce00020080000000815ab40000001800000020cf000000808040002116f040000008000000046f8 else 0x800000034ce00000000800000025ce00000000800000025ce44000000800000004ef84000000800000024ce84000000800000004ef84004000801000804670000000081000001ee70)))) else (if block < 106 then (if block < 103 then (if block < 102 then 0x800000025ce00000000800001223ce00000001800040209ef04000000004020004ef10000000804000205ce00000000800000025cf00000000420000235cc00000000004000004ef5 else 0x6000000000020004cf200010008040002054e000000008018002344e400000008000002274e50000001000010025cf8200000000000021ce60000000100000002cca64000000800000224c68) else (if block < 104 then 0x1000080000002cef84000000801000204ee10000008800000235ce00000008000000237ca04000000800000204cf82000008000000215cb44000000800000204cf840000008000002206f8 else (if block < 105 then 0x8800012258e000000018000102016f000000008000000254e140000008000000046f80000000804020205ee04004000800000204ee14000000800000214ce840000008000000046f8 else 0x6000000000000004ef26004000800000004670000000081000001ee704000001000000020ef800000000000002143f44000000800000004af80000000800000021cf0000000100009022fca0))) else (if block < 108 then (if block < 107 then 0x800020020efc0000000804000205ce00000000800000034cf04000000800000225cea4000000800000004ef82000000000000014ef44000000800000004ef84000000800000024ce8 else 0x2000000800000025cb40000000800000205e2c0000000800000034ce00000000804800320ce00000000800001223ce0000800000400022fea00008000800001235ae00000000804100201ef0) else (if block < 109 then 0x4000000800020004cf82000000000000025ca64000000800000204cf840000008000002206f80000000800000004efc00010008040002054e0000000080080022c4e8000000080000022f4e1 else (if block < 110 then 0x10800001221cf00010800801000324ce8000000080600033c8f0000080000400023fca4400000080200023c8f80000040804000219ce04000000800000204cf84000000800000204cf8 else 0x804000225cb44001000800000004ef800010008040002056e000000008008002246fc00000008000002276f500000008040000258f04000000800000215ce80010001800000320cf0)))))) else (if block < 130 then (if block < 120 then (if block < 115 then (if block < 113 then (if block < 112 then 0x20008040002096f14001000800000004cf80000000800000025cac4000000800000204ef86000000000000234cf04001000800000004cf82000000000000035ce04000000800000204ef8 else 0x100200080000030c6f0000000080000102deb1000000080600030c6f1000000180180002cef00002000000000a1d6b0400000080200020c6f9000000080000002fef1000000080100002fef0) else (if block < 114 then 0x10000800010234ec4000001080000122dec0000000080400032dea0000000080000122fea0000200000400022b6b00010000001000324fe0000400000000122dee100120008010003046f8 else 0x8000012254f500040000000002274e140000008000002242f8200000081000023d8e04001000800000214ee84000000800000214ce80000000804000201cf040000008000002042f8)) else (if block < 117 then (if block < 116 then 0x40000008000002242f860000008000102208e04001000800000215ee84000000800000214ce8200000000400022bcb440000000020012148f040000028000002006f14000040800040004cf8 else 0x40000008000002206f84008840800000230ce80000000800000304cf800000008060003048f00000000a000002086f84000040802100000cf8000000080400032c4f0000000180080022c4a0) else (if block < 118 then 0x40028008000002344680002000800100325468000000180001532546040020018000412244600000000800004335468000000084000032546800020018000002296f11002000800000228670 else (if block < 119 then 0x400000084000020446840000008000002002f820020018000002214744002000900000215468000200080000032c478400000280000426446000020008000012254750000000a0000423c468 else 0x60000000020002048f240000008000002204f84000000800000200cf84002000900000215468200200000000033456420000008000043654602002000800001225464000000081000423446c)))) else (if block < 125 then (if block < 122 then (if block < 121 then 0x4000000800000204cf860040000040242044e020000008040242054a440008008000002048f84000000800000204cf80000000800000220cfc40000008000002204f82000000004000207cb4 else 0x4000000800000204cf840000008000002242f84000000800000004ef80000000804000224ce00000000804000010ef0100000080000022c4f000020058000003254682000000804000021064) else (if block < 123 then 0x4000000800000204ce800000008040002018f04000000800000204ce80000000800000224ce40000000800000009ef0400200080000823446c0000000804008211af400000018000002282f5 else (if block < 124 then 0x40000008000002242f84000000800000004ef84000000800000224ce00000000800000001ef0100000080000022c4f04002000c000002344684020000c000000348f040000008000010048f8 else 0x4000000800000204ce80000000800000234ce00000000800000010ef00002000808000325468000000080800022d8f8000000080c000209af010000008000002283f44000000800000204cf8))) else (if block < 127 then (if block < 126 then 0x20000800000224be4000200180000022527400000018000003246f410000008000012254f4600000094000022006c20000008000002082e44000000800000204ce800000008040002018f0 else 0x400004184000022047c00000018060003248f440000008020012248fc10000008000000286f010000008000000286f010000018000002286f40008800800000230ef01000000802000220ef0) else (if block < 128 then 0x420000003154f000000008000082056b510020008000000082600001000804000205ee020000008000002206f4100200080000020c27010020408000003054702000040800000020474 else (if block < 129 then 0x1001804000104af42000840c000002254f40001000804000104af500100008000002256c220000008000000216f42001000800000024af40000000c000002356e020000008100000206f4 else 0x8008002286f840000008000002206f800000008000002206f840000008000002236f140000008000002206f850000018000002206e0400080184000022446c4001000800001004afc))))) else (if block < 139 then (if block < 134 then (if block < 132 then (if block < 131 then 0x4000000800000026ef1000000181000000cef14000001800000204ce8400200080000022446800010008040002016e04000000c000002206e840800008000002206c80000040804000221c70 else 0x4004000800000004ef10000000800000a34ce04000000800000004af840010208020082206c840000000000082056e04001000c00000204ee84000000c00000204ce8000000081000001cef1) else (if block < 133 then 0x10008000000156f50000000804000104af0010100080c0002246c040000008080002046ea0001000c00000215ee04000000c00000204ce84004000800000004ef1000000080080002cef8 else 0x1000900000215ec0100100080000002c470180000080000000cef040010008000000206784000040900000020e684001820800000234ec84000820804000220ce80001000800000015ec0)) else (if block < 136 then (if block < 135 then 0x81000001cef100000008040000096f10000000804020205ee00000000804020205ee010010008000000086f54002000800000220a684000000800000004af84000000800000004af8 else 0x810000200ce80000000804000201ce000000408040000216700001000800000215ee00000000844000225cc0100000080080002cef0000400080000000cef1000000080000002fef1) else (if block < 137 then 0x40000008020002206e80000000800000324ce80000000804000324ce000000008040003248f00000000800000201ce8000000000400022f6a04000000800000224ce840000008000002248f8 else (if block < 138 then 0x10008801000224ce00000000804000235ce040020008000002200684000000800000204ce84000000800000200ce848000009000002208e84000800800000220ce840000008020002206e8 else 0x20000008000000206f40001000804000205ee00000000810000027ef10000000000000235ee00000000804000206ee4000000080c000225ce00000008800000235ce00000008800000235ce0)))) else (if block < 144 then (if block < 141 then (if block < 140 then 0x88000402358e00000008800000011ef00000408880000224ce00000008800000235ce0000000080100030cce10000008800000235ce02000000800000334ce000000018001403348e0 else 0x980000022cce000020088000002354600000008800000235ce00000008800000235ce00000008800000334ce00010008801000224ce000000088001403348e00000008000000237ca0) else (if block < 142 then 0x235ee00000000804000226ce000000008048000244200000010800000026ce00000000008000235de000000108000002317f00000000800080225ff00000000800040236ce0 else (if block < 143 then 0x81400020eee00000010800000235ce00001000804000205ee00000000810000c2def00000000000000a35ce00000000810000827ef00004000000000027460000000081000002ece0 else 0x1000000800000004ef000000008000402348e0000000081000081c6f00001000804000205ee000100088000008056f00000000805800024ef00014000800000805ef00000000800000027ef1))) else (if block < 146 then (if block < 145 then 0x100100080000021cee00000000a000002287f110000008000002297f0000000080000000eef50000000800000025ce000000008000402087f0000000081000081cef0000000081004082daf0 else 0x1800000004ef50000009800000224ce020000008000002206f4000000880000023cce00000001800000234ce40000000800008224ef62000000800000234cf40010080801000320de0) else (if block < 147 then 0xc820000224ee02000000800000220cf40001008800000205ee220000008000000206f40101008800000204ee22000000800800024ef40004000800000004ef50000000800000026ef5 else (if block < 148 then 0x800008224cf60000001800000224ce20000008800000224ce100000088000008046f40000009800000224ce40000008800000224ce50000009800000224ce4000000c820000224ce0 else 0x81400020eee0000000080400020dce00010000800000215ee10000001808000224ce24000000800000214ce24000000c04000204ce00000008800000224ee00000801800000224ee4)))))))) else (if block < 224 then (if block < 186 then (if block < 167 then (if block < 158 then (if block < 153 then (if block < 151 then (if block < 150 then 0x4000000800048034cf040000008000412248e000000018000403248e040000008000412248e020000008000000206f40000000000020215fe04004000800000204ee14000000800008234ce0 else 0x80004073c8e00000000000400237ca0000000080004063d8e00000000800000411ef00000000800000635ce000000108008000254a100000008010000344e000000008000000254e1) else (if block < 152 then 0x40000008000002207f00000000800000225ce00000000800000234ce00000001800400224ce400020008000007354600000000800000635ce000100008014002046e0000000080004063d8e0 else 0x10000801000017e70000000080400020d6b04000000800000804ef04000000800000224ce00000000800400235ce00000000000000815eb40000000000000a146e00000000000000a146e0)) else (if block < 155 then (if block < 154 then 0x4004000800000004ef14000000800000224ce04000000800000804e704000000800000a206f00000000000000030df04000000004000804ef04004000800000004671000000081000001ee70 else 0x804000001ef04000000800000224ce84000000c00000204ce22000000000020205ee20000000800000635ce04000001800040224ce06000000c00000204cf040000008000002243f1) else (if block < 156 then 0x100000080000000c6f00001000800000205ee80000000800000225ce8000000080000020cee8000000080000020dce80000000800000225ce80000000804000324ce000000008041003248e0 else (if block < 157 then 0x80c1001248f00000020004000227ca400000008080000258fc000000080c000001ef01000000808000225ce00000000800000225ce8000000080000020dce80000000800000225ce8 else 0x48000082204f41000020000000225de0000000080800022cce800000208000002216f8000200080a00022146c0000000808000225ce80010200800000224ce8000000080c000324ce0)))) else (if block < 162 then (if block < 160 then (if block < 159 then 0x808100025cf80000000800000204eec0000000808000225ce820000008000002206f40000020800000225ef80000000800000224cec0000001c08008225ce00000005828008224ce0 else 0x2000000000000234ce40000020000000235de00000000014000025ef10000000800020205ee80000000800000004ef50000000800000204eec00000008048000244200000010800000026ce4) else (if block < 161 then 0x800000027ef5000000181002002acf00000000814000205ce00002000800000221ed81000001800000025eb401000008000202246e80000000800020205ee80000000800000205ee8 else 0x101020806000224ed02000000800000020ef400000018000002042f40000000800000224ce800000008000000206fd0001000804000205ee02000000800800024ef400040008010000046f5)) else (if block < 164 then (if block < 163 then 0x2000000800000220cf4100100080000021cee020000008000002206f4000000080000021cce020000008000002206f42001000800000020ef4000000080000021cce00000000800000220cfc else 0x808100025cf80000000004000a04ee0000000081000080c6f80000000014000825ef00000000800000224ce80000000008000235de00000000808000225ce80000000004000a25ce0) else (if block < 165 then 0x804100225ce0000000080000432106c00000008000001048fc200000080000000c6740000000800000804e740000000000000a146f40000000000000814ef00000000000000814ef0 else (if block < 166 then 0x800100224cec0000000a0000422946800000008001002258e80000000800100324ce800000008001002258e800000008041003248e000080000000012258e200000018001003248e0 else 0x808000225ce800100010001002248e20000001800000235ce00001000804000205ee0000000080410000c2f12000000800100225ce02000000800100224ce42000000800100224ce4))))) else (if block < 176 then (if block < 171 then (if block < 169 then (if block < 168 then 0xa000000274e10000000800000004ef80000000008100035df0000000081000000c6f90000000810000025ad80000000800000224ce80000000808100025cf8001000080c1000248d0 else 0x80000010c2f8000000080000002c4e8000000000400000fef1000800080080022c8e8000000080000002f4e1000000080000002f4a10000000810000201ce81000000a000000244e0) else (if block < 170 then 0x10000001800004ff000100008000000244e80000000800000027ce1000000080402400d8e1000000080080002d688000000000000003f6c1000000080000030cce8001000080000002c4e8 else 0x800000225cea0000000808900225ee800000008001042254680000000804900104af000102008048000246c00000010808020027cc00000000804800001ef0000800080080000caf8)) else (if block < 173 then (if block < 172 then 0x40010008000002116e840000008000002206f840000008000002306e81000000000000225de00000000000000a306f040000000000002336f160000000000002306f050000010000002306e0 else 0x8000002317b000000008000002307b000000008008002287f80000000810000831eb000000008001802216e800000008000012397b0000000080080032856000000008000002206f8) else (if block < 174 then 0x3fce500000008000002046f80000000011800827ef100040000010008274e00000000001000027ce10000000800000801ef80000000804000801ef00002000800000225568 else (if block < 175 then 0x1400000feb0000000000000001f63010000210000000096f4000000800000081d6f0000000801080083d6b040000080110000266f0020000001000001cef140000000100000354e0 else 0x4001000800000215ee84004000800000004ef14000000800000214ce80000000000000a25ce1000000081000080cef8000800081000080caf80000000014000805ef00000000001000807ef0)))) else (if block < 181 then (if block < 178 then (if block < 177 then 0x4000a25ce00000000800400030cb00000000000800c3cef00000000000000e34ce0000000001000081deb00010000010000c146b00000000001800834c600000000800000004ef8 else 0x800000010ef00000000800824205ee8000000081080003cef1000000081480002cca0000000081480002cca0000000081080092c4e0000000081080003ce710000000800000a316b0) else (if block < 179 then 0x80000021c7b000000008000002146f0000000080800020d6f8000000880000021d6f0000000080880020d6b840000008180002046ea00000008100002166f040080008140000044e0 else (if block < 180 then 0x210000801800025c64020000080080003cc640300001800800329460000000080080002fc650000000810000005ef80000020800000009ef80000000000000a1c6b00000000010000815ef0 else 0x881080081c6702000000810800016e340000000800000b2c6300000000a10000814ee4000000081000080cef100000008108008246300000000800000814eb0000000080480020fc60))) else (if block < 183 then (if block < 182 then 0x80000080cef1000000081080012cca8000000081080081c6b1000000081000081cef0000000081000080cef8000000081c80022ec600000000810000814ef0000000081000081cef0 else 0x800000921e710014000801000805670000000001400080cef0000800081000082caf80000000810000828e71000000080400080c67000100008010008146700000000804000901ef0) else (if block < 184 then 0x2002000800000a09a70000000081000080cef8000000001000081cef0000000081000081ce70000800181000080caf00010000800000805ef80000000804100905af0000000001000081c670 else (if block < 185 then 0x10000008000002254f20000000800000235ee2001000080000002ccea000000081000023fca2000000081080082c6f0000000081000080cef80000000800000804ef50000001800000b21e70 else 0x81000080cef80000000800000635ce0001000000100003cff0000000001000001dfb10000000800000a24cfc0000008800000235cf0000000000000123c7f0000000081000002cef8)))))) else (if block < 205 then (if block < 195 then (if block < 190 then (if block < 188 then (if block < 187 then 0x18000003216f1000000080080002cef8000000080000002fef100000008000040082610000000800000a24efc0000000808000225cf8000000080c000225cf00000000804000220cf0 else 0x180080032c5700000000000004138160000000080000122f4700000080800000225de80000081800000227de0100000080000022c6f000000008000042086710001000804000205ee0) else (if block < 189 then 0x800080000000c3f1100000080014002c6f0000800000004002c6f3000000080000022d3f100080008000112289e0000000080000023b9e00000000a000042285600000001800004229570 else 0x80804100220da00000080800000324de800000808040003249e00000080800000225ce8000008000400022fca000000808000002258e800000808100002007f800000808040002017f0)) else (if block < 192 then (if block < 191 then 0xa000002082f10000000800000234cf40000004a00000124cec00000848000002086750000001800000a2df700000001800800227d6000080a08000002117e020080800100800396e0 else 0x4000008204ce80000000000028214ee600000040000082104f40000001800000a09a700000000800000224cfc000200081000022106c0000000800000224cfc20000008100002204f4) else (if block < 193 then 0x80000001cef120000008000002206f40000000804100225ce0200000080000000c6742000000800000220cf400000008000002286fc00000058080002304f000000048080022214cc else (if block < 194 then 0x80410001c8f02000000800000220cf40001000800000215ee0100000080014000c2f0100000080080002cef0100100080000021cee0000400080000000cef1000000080000002eef1 else 0x8048000002208ec0000000c0000023cce0000000080000061cee00000001800040224ce4000000080000823ccf4000000880000023cce00000001800000234ce40000000800000028ef8)))) else (if block < 200 then (if block < 197 then (if block < 196 then 0x18020002246e4000000080000080cef1000000180000023cce0100000080000000c6f02000000800100224ce400000018001002248e4200000080000000c674100080080800022cce0 else 0x2100000800800124ca4010000080080001463500010008000002156e010000008000202256e20000000800000020cf510000008000002046f40000001000100024cf6100000080000020cee0) else (if block < 198 then 0x804100225ce000010048000002246e80000000800020215ee02000000800800024ef40004000800000004ef50000000800000027ef50000000804000206ee4000000080c000225ce0 else (if block < 199 then 0x20000008000002206f40000000900000034ce00004000800000004ef50000801804000225ce40000000800800004ef10000000800000804ef500000008000000344e500000008000000274e5 else 0x800020215ee20000021c00008224ce00000000808000214ca20000020800000234ef22000020800000224ec60000000804000221e760100001800000205ea22000000800900224ce4))) else (if block < 202 then (if block < 201 then 0x10000248000082244e0000200480000022546e00000048041001248f200000048000000258fe0000000800000235ce20004021800000024af60000000800800025eb70000020400000024ef7 else 0x808000214ca20000004800020215ee20000004808000204caa0000001c08000204ca22000000000000224ce20000001800000204cc20000024802000034cf200000048080082344e0) else (if block < 203 then 0x80000023cce20000005808000224cf200000000080002a4cd600000048180002054f2000000080000020569220000008081000048f6000000180000020ccc20000000408000204ca6 else (if block < 204 then 0x4000000800000224ce80000000800000034ef00000000810000000ef80000000804000001ef001000008000202246e801000008000202156c00000200800000214ee2200000080a000224ae6 else 0x800000025cf00000000420000235cc00000000800000025cf40000024800008204ca80000001c00000224ce20000004800000225cea0000000800020215ee20000000800000025ef8))))) else (if block < 214 then (if block < 209 then (if block < 207 then (if block < 206 then 0x200000800000014eb10000000800000235ce2000000080000022d3f10000000c0000023cce00000000800020020efc0000000800000215ce80000000800000034cf00000004800000225cea else 0x100018000003384f0000001001000003fc610010000010000436460000400081000080c6f00010000800000805670000000080000001e6700000000010000805ef00210000810000024638) else (if block < 208 then 0x800000001d6f1000000081000001deb10010000800000415eb10000000800000635ef0200000080000023dca00210000001000034ce00200000000000034c60001000081000003cc61 else 0x1000080100023cef00000000800000435ce00000000800000431cf00000000800000035ed5000000080000021d6f1000000080000042def1001000080100043cef00000008000000624ce0)) else (if block < 211 then (if block < 210 then 0x18000007348e00000000800000411ef00000000800000635ce00000000800000635ce00000000800000215ee500000008000006156e00000000800000234ca00000010800000415ef0 else 0x80110004156f00000001800400224ce420020008000006354600000000800000635ce00010000801400224ce000000018001007348e00000000000400237ca000200008000006358e0) else (if block < 212 then 0x800000224ce840000008000002206f80000001800400225ce0000000080000041d6700000000800000635ce0000000080000063cce0000000081080001de3100000008004002156f0 else (if block < 213 then 0x1000800000021de61201002800000021dce0201000001000021ce640000000800000005ef00010000800000125ce0000000081000000def10000000800000225ce00018000800000225ce8 else 0x4001000800000215ee8001000080000002cef8000000080100000cef10000008800000235ce04000000800000027ef1000000081000001cef140000008000002206f82000000000000225ce2)))) else (if block < 219 then (if block < 216 then (if block < 215 then 0x4800000225cea0000000810c0000c6f80000000800000224ce80000000808000225ce80000000800400234ce00000000804000226ce000000088000002156e04000000800000204cf8 else 0x80180003c4e0000000080000002f4e1000000080000002f4e1001020080000012ccac001000081000001c63c2000000000000235ce00000000800000225ce80000000800000635ce0) else (if block < 217 then 0x10000800100225ce80000000800000225ce0000000080000022cce0000000180210020c2e0001000000000000cef3000000080100003cce00010000000000004ef7001000000000000cef3 else (if block < 218 then 0x4001000800000215ee8000000080080002cef84004000800000004ef140000008000000042f84000000800000027ef1000000080080002cef8000000081000001cef1200000000000020cce6 else 0x800000224cec0000000800100225ce800080010000003248e2000000080080022cce80000000800000224ce84000000800000204cf8000000081000080cef800000008000002248e8))) else (if block < 221 then (if block < 220 then 0x4800000225ce80000000808000225ce84000000808000614ce04000000800000204cf84001000800000215ee8000000081000001cef14000000800000214ce840000008000002206f8 else 0x4000000800000026ef14000000800000234ee04000000c04000024cf00000000c00000001cf80000000c04000001cf04000000c00000204ce80000024800008214ce00000024800008234ce0) else (if block < 222 then 0x4000000c00000236c604000000c04010224ce050000008000200206714000000c00000224ce24000000c00000034cf0400000080000000c6f14001000804000204ee04000000804000224ce0 else (if block < 223 then 0x40000003def10000000c00020215ee04000000400008204ce04000000c00008225ce04000000c00010234ee06000000800000214cd02000000800000231e704000020000008204ce4 else 0xc000401348f00000000c00000011ef00000001400000237ca44000000c000400348f00000000c00000011ef00000000c00000235ce0000400180000003daf00000000800008025eb5))))))) else (if block < 261 then (if block < 242 then (if block < 233 then (if block < 228 then (if block < 226 then (if block < 225 then 0x5c00000224ce20000001800008224ce04000000c02000034cf00000000c0000822c4e04000000c000082244e06002000c000002344604000000c00000234ce00000000801200324ce0 else 0xc0000023cce001000018001080258f0000000180000822cce00000000c00008225ce00000021c0000822cce00000000c00020215ee00000021c00008225ce04000000400008204ce0) else (if block < 227 then 0x4000000800000024cf04000000800200234ce02000000c000002258740000000800000215ce060000008000002206f040000018000002a4ce00000021c00008225ce04000000c00000234ce0 else 0x804000227c344000000804000204ce0000000081000001cef10000020800028024e752000020802028020ef44000000800000024cf00000000900000025ce04000000000000034cf0)) else (if block < 230 then (if block < 229 then 0x4000000800008234ce04000000800000027ef1000000081000001cef160000008000002206f04000000800000216c604000000004000a24ce02000000800000025cb46000000000000224ce2 else 0x8800000235ce0000000080c000225ce04001000c000002846e00000000804000205ce06000000800000220cf06000000000020215ee0200000080080002cef04004000800000004ef1) else (if block < 231 then 0x800000635ce00000004800000235ce20000004800000235ce2000000081000080cef10000000804100225ce0000100080c000225ce00000000800000635ce00000000804000226ce0 else (if block < 232 then 0x202356e00000000800000020cf500000018000000258f02000000000000235c744000000c00000234ce04000000804000224ce00000000804000224ce00000000804000205ce0 else 0x4000000800000024ce0000000180000120c6f04000000004020004ef50000000000000215ee0000000000002000cef700010008000002156e020000008008002246f400000008000002276f5)))) else (if block < 237 then (if block < 235 then (if block < 234 then 0x100000080080002cef04004000800000004ef150000008000400042f04000000800000027ef15001000800000215ee0000000081000001cef12000000000000004ef62000800800000224e64 else 0x4000000c00000024cf0000000081000080cef12000000800100225ce00000005800000235ce04000001800040224ce05000000800000004ef050000008000400048f04001000800000215ee0) else (if block < 236 then 0x4000000c00000234ce00000000000000035ef02000000800000220cf44000801804000224ce420000008000002206f42001000800000020ef40000000804000205ce06000000800000220cf0 else 0x21820000225cb00000021820200225cf04000000004020804ef4001000080c000227c700000000800000025cf0000000080000a225ce04000000800200234ce00000000800220215ee0)) else (if block < 239 then (if block < 238 then 0x40000028000002002f12000000000000204ef4000000000000000c6f70000005800000235ce00000000800000225ce00000000800000225ce04000000000000234ce00000000800000225ce0 else 0x2000004221ce00000001800004221471000000180080032c471000000080000122747100000000000150230600000001800010225ce0600200180000026006060000008000002604f0) else (if block < 240 then 0x18800003248e040000008800012248e040200008000002046f1000800080004002c6f140000008000400246f140000018000002242f140000018000102208e1000000080004023f8e0 else (if block < 241 then 0x4000001800010224ce00000001800010224ce40000001800000b25a700008000880040334ce00000001800010224ce40000001800010224ce440020018000002240710000000800010324de0 else 0x800008235cf400000008000040082610000000804000221ce04001000804000205ee040000018000012206f0000000080000420867140000008000002246f14000001000010226070))))) else (if block < 251 then (if block < 246 then (if block < 244 then (if block < 243 then 0x4000000804000224ce04000000800000224ce04000000000000234ce0000000080000023c4f10000000000000235ce04000000c00000034ce00000000a00000a346f00000000800000221cf0 else 0x4000000804000000ef1001000081000001eeb44204000800000004e70000000881000001ee74001000001000000f6744000000800000224ce00000000000000235ce04000000000000204ef3) else (if block < 245 then 0x400080000000c6f14004000800000020ef14000000800000004671000000880000001feb04004000800041004af00004000800000028ef1000000081000001ee70000000080000041f670 else 0x400080000000cef1000000081080001ce310000001800001228e74000400080000000cef1000000080000001feb04000001800001004a704000000801000004ef14000000804001004af0)) else (if block < 248 then (if block < 247 then 0x10000801000004670000000081000000eef00004001800040104af04000001800010224e714004000800000004ef14000000801000004ef1000000081000041de710000000000000005e71 else 0x2001880000023dce04000000800048236ee04000000000000234ce040020018000102244600004000804000001ef00000000800800034ca0001000081000003cca00004000801000104ef0) else (if block < 249 then 0x40000008000c02268604204000800040006a7902000110000000278f94000001004040a228604020011804040a168601040001800001a210e04000000c00000234ce00000000800000431cf0 else (if block < 250 then 0x20c00008226c644000001800040226ce04000001800040226ce040000018000442244604000001800040226ce000104008010402348e04000000800041006af000400008000010270f0 else 0x10018810000004638000001980000101542c0000000800000037ca802000008000480146750000000c00000235ce04000000c04000206ce00000000804000003ef04000000c00008206c60)))) else (if block < 256 then (if block < 253 then (if block < 252 then 0x10018000000017eb0000001000000003f4a00010018800000215e60000000880008021dc640010018800048617e2000000098000c8217c610214018000000015e39020001080000102dca9 else 0x4000000000027ce10004000801000067c6100040108000010274e14000000c00000206de00010018800000215ee00010018000000615e600010018800000215ee00010000800000035ca0) else (if block < 254 then 0x800048e36ca0000000000000003fef10000000000400027ef000040008010008254a04000000800000224ce2000000080000023cce0000400080000002fef10004000000000027ce1 else (if block < 255 then 0x1800040106af000000008000006156e00000000800000234ca000000008000006156e0000000800000060d6a40000000000400a056e0020000080100003cef00014000800000405ef1 else 0x1000000000000215ee04004000400000030ef14020018c00000214cc8000001080000002def10000010c00000225ce04000000800000224ce04000000800000014ef04000001800040226ce0))) else (if block < 258 then (if block < 257 then 0x1800000235ce40010018800000215ee04000001800040226ce04000000c00000234ce04000000800000214cc00000020c00000224ce64000000c00000234ce05000000c00000224ce0 else 0x42040000000000066790200010000001027ce900040028010008344e002040008000000254e90400012000001027c6142040000000000066710200010000001027c614000001800000034cf0) else (if block < 259 then 0x42000000010000066790200010000001027ce90000010800000a344e900100020010008076f04000000c00400a06ce00000000800000816ef16000000ca0000206ce02000000820001034ce1 else (if block < 260 then 0x2000008000000344e002000008000000254e00210000000000035ce440040000010000466f10004010000001027ce152040020000000066711200012000001027ce15200002c00001006ce1 else 0x8000000254e100100008010000254e00000000804000201ce100000028000000254e0000000080000000eef14200000800000006e704000000800000006ef14200000800000006e70)))))) else (if block < 280 then (if block < 270 then (if block < 265 then (if block < 263 then (if block < 262 then 0x800020037c8500000000000000376c10000000801000106ef0000001080000002d4a100000008040001042f100000008018000344e00000000004000207ca540000008000012248e1 else 0x8000000254e10000000801000024ce0000000080000000eef10010000801000034ca40000000800000006ef540000018000052200e14000000800000006ef100040008040240250c0) else (if block < 264 then 0x4000000800000006ef14000000800000006ef100000008008000344e100000008000000254e14200000800000006e704000000800000006ef14000000800000006ef100000008010000344e0 else 0x4000000c00000a04ce00000008800000235ce0002000800000023f8a05000000c00000204ce040000108000480248d00004010800001036c614000000800000006ef14000000800000006ef1)) else (if block < 267 then (if block < 266 then 0x50000008000400042f04000000800000027ef1000000081000001cef15000000800000204ce14000000c00000234ce00000000c00000235ce04000000c00000206ce10000000800000635ce0 else 0x40000008000402248e04000001800040226c6040000010a00412208e00214000801800024ce000040000000000274604001000804000205ee0100000080080002cef060040008000000046f0) else (if block < 268 then 0x18000403248e04000001800040224ce0002000100000023fca04000001800040224ce040000008000412248e000000018000402016f00008000800001010ee040000008200402248e0 else (if block < 269 then 0x4000001800040224ce00000001800040224ce40008000800041234ce04000001800040224ce04000001800040224ce040000008000412248e00000000800040324de040000008000412248e0 else 0x4000000c00000206c606000000ca0000244ce02000000820001034ce04000000080040220ce00008000800050234ce040000008000412248e04000001800040224ce040000008000412248e0)))) else (if block < 275 then (if block < 272 then (if block < 271 then 0x6000000c00000204ce06000000c00000204ce06000000c00000204ce060000018000052200606000000c00000204ce060000008000402248e02000000800000234ce04000000c00000204ce0 else 0x60000008000002206f05000000800000214ce060000008000002206f00000000c00008225cf46000000c00008214ce00000001420080205ca40000021400080224ca46000000c00000204ce0) else (if block < 273 then 0xc0200003ccf040000000220002206f00000020802000034cf20101000802010235ec00000001800010225ce02000000000000204ef42000000800000220cf45001000800000215ee0 else (if block < 274 then 0x40000008000480348f00000000800008235ce00000029800008224c800000020000008204ce60000000400008224cf640000008200302206e00001000804000205ee04001000801000214ce0 else 0x4000000c00008224ce00000021800008224ce200000008000002004f64000000c00008224ce04000000c00008224ce04000000c200102206e0400200080000923446000000008000481348f0))) else (if block < 277 then (if block < 276 then 0x20400008204ce40000021c00008224ce00000020400008204ce40000021c00008224ce00000021800008224ca2000080080000823cce02000000400008224ce44000000800008234ce0 else 0xc000082204f44020018c00008234cc000000218002002204f0000000000020a204ce04001000800008234ce04000000400008204ce04000000400008204ce04000000000208204ce0) else (if block < 278 then 0x8800048637ca000000088000c8616ce04000000c00000204ce84000000c00000204ce840000008000402248e80000000c04000001cf04001000c00000284ce04000000400008204ce0 else (if block < 279 then 0x4000000004000a24ce00000000800000205ee84000000800000224ce80000008000000635ce00000008800000635ce0000000880000062dce40000008800080605ce02000008800000634ce0 else 0x80080002cef84004000800000004ef10000000800000a34ce020000080000000396b04001000800000215ee84000000800000027ef1000000081000001cef140000008000002206f8))))) else (if block < 289 then (if block < 284 then (if block < 282 then (if block < 281 then 0x800400235ce04000000800008234ce00000008800000235ce04000000800000204ee84000000800000204ce80000000004000207ca44000000800000204cf80001000804000205ee0 else 0x4000001800010224ce04000000c00000234ce00000000800400235ce00000004800000225ce80000004808200224ce8000000081000080cef80000000800100225ce80000020800000235ce0) else (if block < 283 then 0x2001000800000020ef44000000800000006ef1000000081000080cef84000000800000204ce82001008000000015eb44000000800000224ce84000000808208224ce04000000800000006ef1 else 0x20804000225ef001000208000002294f8000000880000023dcf400000018000022394f040000008000000248f80000000800000010ef00000000800000225cfc4001000800000004efd)) else (if block < 286 then (if block < 285 then 0x4000a24ef00000020800000225cf80000021c000002204f00010000800000235ce40000021800000635cf0000002cc00000204ce400000000000002115f00000020800000225cf8 else 0x4000008c00000214cca0000009800000235ce80000008c00000215ce80000000800000225ce06000000000000234ce04000000800000a04efc000000080c000225cf00000000808000225cf8) else (if block < 287 then 0x10018800000215ee00000000c00000235ce00000000800000215cc00000000c08000224ce40000000c00000235ce000000004000082b5ce40000000c00000225ce20000000c00000635ce4 else (if block < 288 then 0x18800003248e000080008000003016f14000000800000220ce84001000800000215ee840000008000002206f840000008000002206f84000000800000204ce94000000c00000234ce0 else 0x4004000800800204ce820000080000000396b04000000800000027ef1000000081000001cef10000001800000035cf00000000800000224ef84000000800000224ce80000001800010224ce4)))) else (if block < 294 then (if block < 291 then (if block < 290 then 0x10000801800024ce00000000001000027460021000081100000d6f00014000801000024ce000100008100000344204001000800000215ee8000000080080002cef840040008000000046f1 else 0x8800400226ca00000009c000c8206ce502000008010008356f020000088000c8217ce020100088010c8216ce02000008800080217ca000000088000c861fce44200000c01000206c69) else (if block < 292 then 0x880008021dce40010008801080205ce4000000800008021fce400000018000c0217ce20000008800400624ce02000008800080615ce00004008000000a35ce00000008800048626ca0 else (if block < 293 then 0x2000880000023d8e00000008800000011ef00000008000000235ca00000008800000235ce0012000080000023d0e10000000802080239ce00000029800080204ce40200000800000215ee0 else 0x8800000235ce000020088000013354600000008800000235ce00000008000000237ca00010008801000224ce0000000980000033c8e00000008800000235ce00000008000000237ca0))) else (if block < 296 then (if block < 295 then 0x8800000235ce00000008800800235ce00000008000000624ce00000008000400224ce0000000880000023cce00000008000000635ce000000008000802316f00000009800000224ce4 else 0x8800000235ce00000008000000237ca0000000880008021dce40000008800448226ca020000088000c8217ce0000000800008061dce42000008800080615ca00000008800048637ca0) else (if block < 297 then 0x4000000c00000a06c604004000800400a04ce800000008000008066f80000000800000234ce24000000800000204de80000008800000235ce00000008800000235ce00000008000400224ce0 else (if block < 298 then 0x4000226ca040000008000000048f84000000800000a04ce84000000800000a04ce84000000c00000a04ce04000000800c00204ce84000000800000a04ce80000000004000a26ca0 else 0x4000000808200204ce8000000080000823cce04000000800000204ce84000000800000204ce8)))))))))
private def f5Cuts (i : Nat) : Nat := readPacked f5CutsBlocks 19 i
private def f5MovesBlocks (block : Nat) : Nat × Nat :=
  (if block < 149 then (if block < 74 then (if block < 37 then (if block < 18 then (if block < 9 then (if block < 4 then (if block < 2 then (if block < 1 then (0xe20d20c20b2092072072060000, 0x257403290341056c287c0321056c03b9257401f9032104fc256b02aa02ec0523256c02a902eb0524231101b1027305190271051b028104f4dc00db00b200b10001232919d92ee918112a2908292ae108211b2908311d3108192a5107c92a7107c11b3107d11bb107b9083907d9084107b1) else (0xbb04f04f03f02f01f01f007000, 0x2a390754075c1d292a3a0753075b1d2a07640763077c077b00192a3d075107591d2d07640761077e0779001b07630761077d077a001c2584065106592184257c05c105c92074224104e903bd0345291900490312003203e1047956c0341)) else (if block < 3 then (0xa7097073043043038038038000, 0x29290a7a0a911e0128e108c108c91e990a2908b900190a390a1928d908912b1108791b0908a11e9108690a3108b917e50a11814080c001c292207f12ad907e91b1207f91cd107e1077408010861077b09750809) else (0x11f1070f70cb09c08c060010000, 0x22e902612a090d2a1e311de122d901090259007928f10d590ce91d6915fa08890c29088100090abd0d89101007128f101d90cd91d6116390c2102412a690d510d61296202090d291d5229120c310c511d4115d908590c710861001909fd0ca125890af12bd90a691a910b1122090a412a310c210c411d3915d90bd10c0907d9169907b10c690c7929390b2a0b321e09))) else (if block < 6 then (if block < 5 then (0xe70d40a807c07c050020010000, 0x973097108160814001c29490d010e511e191609096907ae074c001410b1142929410cf90e491e111601096107960744000c10a91411290a0ce10f011ea915f208b10c4908a900110b7d0f1122f102692a010cd91ea91e8916310c4107011b990ef90f092a120ea11e421cb9297202110ea11d5a) else (0x7307306b06b05b043023013000, 0x2311028929610d320e711e312301027929590d1a0e691e2925910d150e63221125930d120e61221329510d090e591e2197b09790a4e0a4c0024)) else (if block < 7 then (0x63063063053053043033013000, 0x29790f920f9a1e4929710eaa0ec21e4129690e8a0e921e3925990e7d0e852219259b0e7a0e82221b98309810afe0afc002c) else (if block < 8 then (0x50030030030028028018010000, 0x28f90d510ef91e8115e10c6917ed15112321029929891072107a1e59231902912981102a10321e51) else (0x6e06e06e06e06e05f05002c000, 0x8ed142c08ee142b8dd141408de14132729158115c920910c710bd10019084d15e928f10d590f011ea915d90a310c710a29001917ed14a9))))) else (if block < 13 then (if block < 11 then (if block < 10 then (0x4504504502601f018018008000, 0x5792ee10545055b05420559055105493bd05693b50561151414ac0a3c17e114ab17ea) else (0x80080048038020020020010000, 0x22a901991839019100011e890f011eb115c91ea115510021223d1e7922c118311cba0ec222b90189182901811de10e711d051d0e1d061d0d1ce51cee1ce61ced)) else (if block < 12 then (0x3602601f017010010000000000, 0x224104e921d105816752181215921515e52071299120d220da2049) else (0x36027027017017017010010000, 0x32d01fd224128a92999238a2499241928901b1224906111dec06a4))) else (if block < 15 then (if block < 14 then (0x30020020010010010000000000, 0x28c928a128c128a929a9267a277927f929a226392641276a) else (0x6104904904904904903a02b000, 0x2c512c052c532c022c542c01eaa021222c12ec1d32020a22b92eb9d5901d922a92eb128e9159900292bb11581255d2901)) else (if block < 16 then (0x3202c026020020020020018000, 0x8900c1d100d2c100712d312c912c592c2d2c5b2c2a2c5c2c29) else (if block < 17 then (0x3902e02302002001d01a000000, 0x16300ba0179131014d014113913910169006100a900e500db00dc00c9) else (0x3003003003002c02801a000000, 0x2c611409c1017101550199690139016900ed016301640191)))))) else (if block < 27 then (if block < 22 then (if block < 20 then (if block < 19 then (0x1c01c018018014010008004000, 0x14092c191979140901b914091341) else (0x2f02b02302301f01700c004000, 0x2b01140901d914091409023d21d01ec01eb2bf901c51409)) else (if block < 21 then (0x18014010010010010008008000, 0x2ab114091409022c140901e1) else (0x1f01b01b01700f008008000000, 0x1409140914090219213021114090201))) else (if block < 24 then (if block < 23 then (0x1e01b01b01300f00b00b008000, 0x2392a9902311409140922b2aa10223) else (0x1001000c00c008004000000000, 0x140914092a791409)) else (if block < 25 then (0x2401801501200b008004000000, 0x2a81032902893b142a3b903a13792a611409) else (if block < 26 then (0x2501e01b01401100e00b003000, 0x2d9029d2c93b903a93593593992a8903412e1) else (0x18018018018015006006003000, 0x3b9389029602940289379379))))) else (if block < 32 then (if block < 29 then (if block < 28 then (0x1d01a01701401100e00e003000, 0x1f93413513812d147104720269459) else (0x4904103e027018006006003000, 0x2ad103b920142d0529042a052b0359056c49c050b034b0504410039030903ed03813b9329)) else (if block < 30 then (0x3c03503202301801500e003000, 0x36c04b33b93b3054103b10543539053b056c3793a103b9531053303a93b9) else (if block < 31 then (0x2402401201201200b00b00b000, 0x590051044904cd046136404c3459036c04bb) else (0x5604b04002901e01e01e00b000, 0x55105410531549053905291c505690434051504330516481031d04a146b04c1043c044303fb4a1037504a9)))) else (if block < 34 then (if block < 33 then (0x5304f04b03f03302f02b013000, 0x1409140919790579057a140903510594140913411409042505890422058b059435d0562055b0561055c) else (0x4403803402802402101e013000, 0x1db11d991db2140914090633063414095e15d95d90603061c5d904941fa3034b1fac)) else (if block < 35 then (0x2b02802502201b00f008004000, 0x69167166969120ce140921f120be66920c61db21409) else (if block < 36 then (0x3302f01401000c00c00c004000, 0x14091c11409041d20b1041a20b321cc1c7914091cb91d8a12da) else (0x3002001c018018014008008000, 0x1c3105b605b406b9140914091c71140906b106ab140906b3))))))) else (if block < 55 then (if block < 46 then (if block < 41 then (if block < 39 then (if block < 38 then (0x2f02b02701b01b01b007000000, 0x1c091409140906e106e31c4106d905f406d306c35d406db) else (0x18010008004004004004000000, 0x1b8107191b71064514091409)) else (if block < 40 then (0x4a03b03402901a01700b00b000, 0x972085911550cb39720cab80a08090a29764081108130c747291b51068d073171106650719) else (0x4404103e03b03802901600b000, 0x942922c74be4769085a15db09717611be30be315db097199a113508b198a111d0889))) else (if block < 43 then (if block < 42 then (0x1601601200f00f00f00f00c000, 0x1cb1a319d115dc09d10971) else (0x1b018018018008008000000000, 0x8c1162c0a01162b0a0215dc09a9)) else (if block < 44 then (0x2002002002001d01a017017000, 0x9028c96096211d7116240a0916230a0a) else (if block < 45 then (0x3102e02b02001901100a003000, 0xa81a71d4b10760ead6550d4311550a318110a2180a17b5851) else (0x3d02e02301c011011006003000, 0x5ce0ef310360e73eeb107e0ec565d0ed3ad9063d1d1d96212050da3d9bd5b))))) else (if block < 50 then (if block < 48 then (if block < 47 then (0x1a01a01701700c009006003000, 0xbb996a12dd0f2bf23f03b41b19) else (0x1b017017008008004004000000, 0x16f15d61731103e10cb17591779)) else (if block < 49 then (0x3102601b01301300c00c000000, 0x68d1cf51659c1106451d251d251679665169116d1108610f3) else (0x3c039036033028021016003000, 0x209e72e6ad590d310d327540c8a8110859090bbda08011789077b0cb1c19))) else (if block < 52 then (if block < 51 then (0x2101601601601601600e007000, 0x75c1d120c9a106415647410d911e20da1) else (0x2602201f01c01901601600b000, 0x1cb9ea9211ec1e89f010ec10ec2d820ea90e71)) else (if block < 53 then (0x3b02b02b02302301b00f008000, 0x109c17920ff10fe1102415b4106c156c156c0f610b637490f191cc10f29) else (if block < 54 then (0xd00a007000000000000000000, 0xf22d9a7640caa) else (0x4904202e02e026013010004000, 0x5b41f241f24105c1594171b10d9103e15bc5f41f1c15bc17430bf3f2a15dc177310b914a9)))))) else (if block < 64 then (if block < 59 then (if block < 57 then (if block < 56 then (0x2702702701701700f003000000, 0x10a4154c16b310f910861574157416e30c03da2) else (0x4e03f030021016007007007000, 0x77206f31b7910b97690cb20cb511517611d0d0cb511517590c5d11337511ced0c3d111b7640cb2)) else (if block < 58 then (0x5c05504a03f02c02900e007000, 0xcf211a18720cca1181a441c01118183410c3167110c1167382c82406f91bc910e3165110e1165381c1bf977a0cb2) else (0x3903501e01701300f00b004000, 0x1249a6c10e316f910e116fb1221da21201120111e111d9da212011249))) else (if block < 61 then (if block < 60 then (0x2702702701b01301000c004000, 0x10e91461126110e91459da210c9147112611249) else (0x3a03a03702801d01a00b000000, 0x6b9e2206eb1ba11261e1a06eb1b49223dda110314431221dd21103141b)) else (if block < 62 then (0x4103d03903201b003003003000, 0x14091341af412916c11c510bf11739148914091c6910db171110d917131409231) else (if block < 63 then (0x4103a03603202a01f01700c000, 0xf2a12d914091409147b140989a0e421291147914096b91c69140910c914891409) else (0x3a03603201b01401000c008000, 0x14091341b1410c3176110c1176312f9f2a12d912c112d912b114991409))))) else (if block < 69 then (if block < 66 then (if block < 65 then (0x2a02702301f01701300c008000, 0xf2a10f1140914a1135913412311409131914991409) else (0x4103603602f02301b01300c000, 0xf72110b14337091c8110d11491135910d114811c1113197211c1110f114691409)) else (if block < 67 then (0x3a03603202e02a02301f00f000, 0x1002140914091409fb213191c9b146b0c0316db1409f7a110b144b12f9) else (if block < 68 then (0x3403403402c02802001c008000, 0x1c1914091c192a9114092a9110fb16a910f916ab1409100a1359) else (0x4103d03502d029025016007000, 0x13791c8913c91c8113a913911379bdc10b917831409bd41781178314096cb1c89)))) else (if block < 71 then (if block < 70 then (0x2402001c01801400c008004000, 0x13c9140914091391104a13791409139113a9) else (0x2f02702301c01801000c008000, 0x1c9914091409221140914091511140913c91409109213a9)) else (if block < 72 then (0x4a04203e03702b01f01800c000, 0x151114091409bec13e115111bf314091bf3143b1409be414091511145314091bdb14531409) else (if block < 73 then (0x3703302b02701f01b01400c000, 0x13e1151114091409151114091409bfc13f1151114091bbb14231409) else (0x3d03d02a02a01e01e00b004000, 0x6951405164113cc13cb13e513e213e17391b3913f513f213f12492a5913f1)))))))) else (if block < 111 then (if block < 92 then (if block < 83 then (if block < 78 then (if block < 76 then (if block < 75 then (0x4103903102201700b00b00b000, 0x14e91b5114e116596951b5113f5165969d1b4116591b5113fd164966d13ac13ab) else (0x3702f02701f01f01f01f010000, 0x14f1167913e516791b81167967d1b69137c137b13ed166913941393)) else (if block < 77 then (0x3803402d02901e01600f00b000, 0x151166d13e5150964d1b9113f515011b8166d1b8114f969513dd1689) else (0x3c02d022022022013000000000, 0xc4c10b11521167bc441679167bc2c10a91519165bc2406841bd11659165b))) else (if block < 80 then (if block < 79 then (0x5205204303b02b027013003000, 0x5de13b416cb131b152916b31b5113c616c116b316b313ce16b113cc16b3134116b113d416a3135bc74) else (0x2c02401c01800c000000000000, 0x153116e31b8116e316e313ac16e312db16e116e312f9)) else (if block < 81 then (0x2402002001c01c01c010010000, 0x1b811b5113ae13ac12b113ce13a416eb12c3) else (if block < 82 then (0xf007007007004004004000000, 0x158412916951554) else (0x8008008008004004004000000, 0x13ce13f5))))) else (if block < 87 then (if block < 85 then (if block < 84 then (0x0, 0x0) else (0x4003802c028014000000000000, 0x1539171b138e1729171b171b139617191394171b12491c411719139c170b1263)) else (if block < 86 then (0x6705404103d03502a026013000, 0x5bc1c61137e137c11d95de13961374174b11e31c41154117435a61c49174317435de1c41137c174312035fc1c39174117431221) else (0x14004000000000000000000000, 0x1c41136c175311a3159c))) else (if block < 89 then (if block < 88 then (0x1b018014014004004004004000, 0x66d13e515cc01d42ac911811c41) else (0x7007004004004004000000000, 0x6951396)) else (if block < 90 then (0x3003003003003003003003000, 0x66d) else (if block < 91 then (0x1a01a00e006006006003003000, 0x15f413ac113315dc11515de5de) else (0x1401401001000c00c00c00c000, 0x13e513f515fc137c111b)))))) else (if block < 101 then (if block < 96 then (if block < 94 then (if block < 93 then (0xc00c00c00c00c008004004000, 0x13ae163413ce) else (0xc00c008004000000000000000, 0x137e163c1396)) else (if block < 95 then (0x0, 0x0) else (0xb000000000000000000000000, 0xc330c31165c))) else (if block < 98 then (if block < 97 then (0x5305303b03b023018018018000, 0x17c1111e111c0c8b0c8911d91135113208e90c5b08eb0c59c530c51167c111d111a08d90c3b08db0c39) else (0x5605204e036026023020018000, 0x16b416b413bd1799134216b3134116b4115511520cb30cb1d42ed211520cab17c9113611340c9b0c9912b1)) else (if block < 99 then (0x18014010000000000000000000, 0x16e416e412dc16e312db16e4) else (if block < 100 then (0xb00b00b007007003003000000, 0x12d911e17e4) else (0x2702402101e00e006006003000, 0xce9ce1cd911551182155b0cc911550cc1d4aeea))))) else (if block < 106 then (if block < 103 then (if block < 102 then (0x1801501501200f00f00f00f000, 0xd597ec921919111511a20cf1) else (0x3202301b01400d00a007004000, 0x921111d12020da110ad08f4e4d0e72cfd0d31d99921d811202)) else (if block < 104 then (0x7507106d05504103201f010000, 0x171c171c138517a9124a171b1249171c1d81105317a10df90e12931112d12620e219291125124a0e091249921115512220dd9115512040dc11203) else (if block < 105 then (0x3403102e01f01f01b017000000, 0xd327f45c3102b0d310d7a1744174459d1d791204174312031744) else (0x1101100e00b00b00b007007000, 0xd7aef212c15ab1d81)))) else (if block < 108 then (if block < 107 then (0x1b018018018018018018008000, 0x9411155129215a30e4111550e39) else (0x1500d00a007007007007003000, 0x1df10f21941f011de17fc)) else (if block < 109 then (0x5604704403502501600e007000, 0x949113d131a0fb1fa9941115512fa0f79115512dc0f6912db941113512da0f2910b508fce550ec1d050ea9) else (if block < 110 then (0x29029029029029029022013000, 0x80c0816959114d135a1009951114513420ff91341) else (0xc009006003003003000000000, 0x9d19d19049d1))))))) else (if block < 130 then (if block < 120 then (if block < 115 then (if block < 113 then (if block < 112 then (0x3803502601f01c01900a003000, 0x8049d1113513aa10919d110899d19d19d1111d137a10499d110419d1) else (0x0, 0x0)) else (if block < 114 then (0x0, 0x0) else (0x3303003002c028021016007000, 0x781151116d36ab1ca36ab13ac16db9710c6308640cb28111511))) else (if block < 117 then (if block < 116 then (0x4303f03b03b02c02101600f000, 0x151117336d31c5b137c173b9910ace0e1a9890a9e0da279115117891bc3170316f3) else (0x3b03702f024019012007004000, 0x15111beb17739a10ba610029990b560f2a7a915117a1176b175b7991df2)) else (if block < 118 then (0x5e04f04003902201700c004000, 0x7d907111b8914b17d10c11168114b97c914c17c107291b590c19166114c97b91ba914d17b117dd14d917ed14a91511) else (if block < 119 then (0x3002501e01b01401100a007000, 0xbd108b917f9811177b8098010caa7f97f10d9a7e97e10f22) else (0x5104603b02c025019012007000, 0x9b10dad1511cbd0f1a15119a90c63178c15118b90c711e8908c908a18910d591d908c108798690f01))))) else (if block < 125 then (if block < 122 then (if block < 121 then (0x5b05004403802c02101600b000, 0x9d11155151110e508d4150910c508e4150110bd090c15119c90fbd14f99c10f351511e350d9215119b90de514e9) else (0x2b02001c01c01c019012007000, 0x9d111851579157986c8731559a4110891579a190a11)) else (if block < 123 then (0x5a04b038029029026013008000, 0x9d11225092309249610a9908841589092492112050923120287ca6915810c21150917c57861589078e158108f5) else (if block < 124 then (0x3403003003002d02601b013000, 0x15c189489b15a1af1104115c1101915a95e91f110aa115a90dcd) else (0x4303403403101e01e01300b000, 0x94112dd094312da8a4b1115c90c41150117cd79e15d107a615c908fd9d1129515c1)))) else (if block < 127 then (if block < 126 then (0x5504904203b034029022013000, 0x1ce508dd08d5be115d9be915f1bf915f9a290bd117d581109059d112fd094309449690b5108ac15d10944) else (0x1a01301301301301300f007000, 0xbd915d915d91d05090d8ed08e5)) else (if block < 128 then (0x2c02501e01601601200e007000, 0xbfa15fabea15f215d909d315d915d9be215d9bd90855) else (if block < 129 then (0xa00a006006003003003000000, 0x15d9f1dd95) else (0x4203a03602a02201e00b000000, 0x143c176b168113e5143c143b1424170316617311b6113f514241423c0915d90c69)))))) else (if block < 139 then (if block < 134 then (if block < 132 then (if block < 131 then (0x5304c04c03902901a00b003000, 0x6e11c216e113ce154c16b916a915d90c79169917dd972140914540cb571914091454145317dd1691779) else (0x4a04a03a02e02201600f000000, 0x139615941721171116110d220dd5160414090da5158c1409147b6b114096b114091574146b)) else (if block < 133 then (0x3b03702b01f01300f000000000, 0x14ab16190e9a0f75160c14090f2d15d41409149b14096d9140915bc148b) else (0x3c03802d022017014010004000, 0x17ea97209d30a339aa1409151397214091513779140915dc1409178117ea))) else (if block < 136 then (if block < 135 then (0x3a03a03703302f02401800c000, 0x8bc174216e2a2317b2151315d90cb1178916290e9a14f316210d2214e3) else (0x2e01b00c004004000000000000, 0x979097b0a5c09d4115197109730a2c09d411510a2c17bc)) else (if block < 137 then (0x6105504a03f03402101600b000, 0x1659151c16f9bbc09ec1141b7409d41151b4409de113198109830b0c09d41151adc09f41121ab409d41151a8409e61119) else (if block < 138 then (0x6505504503602b01c01800c000, 0x1961101118f318dc19011903136118e4a3115d917f917f59d109d309d49a909ab17fc17bc1409140915141781167915241761) else (0x5005004c04804403c02c014000, 0x19041904190421c419041334191312db190413ce19791354190b134119041979135c1903135b1904))))) else (if block < 144 then (if block < 141 then (if block < 140 then (0xa508a06f06004903601e00f000, 0xba9194902610fc11859119918acfbb19390fb9193b181411411824b991931196319649ca18510951184909c91852feb19190fe9191b18d4135e1979135c197b1349192cbc918f918711906bc118e9186118c6) else (0xc80b008d07505d04503201b000, 0x134519791792198316a91994bb91989007102690ff91889181114f9181d134519791342197b1341197c10fd1971109a18791341197c101519690fea18711341197cfe319610fe11963197cbb119590fd9186112c118cc1b10fcb19510fc91953122918bc)) else (if block < 142 then (0x7c07406906105604202b017000, 0x1345197c34121cc197c21cc197c3211ef418bc1345132c19cb12c3197c2c902e2197b02e1197c181d1b51133d19c1197b197c2ba21bb197b02b921bc197c) else (if block < 143 then (0x3e03e02a02201e01300f00b000, 0x18d419761994197419961345197c197c3790399197c197c197c1b92b1c18bc) else (0x2302301400d00d006003003000, 0x3e11df90e71185937903b935903b9341329)))) else (if block < 146 then (if block < 145 then (0x3d03603202e01801400a007000, 0x6051cab18911889c103791801115d12021841183989184118ab45937a1201) else (0x5f05b04804402c01c019007000, 0x1cc963218da187c19811961198913451979191a199b18f119a4135e199b18f91922612c1045918091165188942903b2)) else (if block < 147 then (0x3a02401900e00e007007007000, 0xd3047316b11853193a152b9510911198961a1c91190262a1c916321c29) else (if block < 148 then (0x6e06b064051046032023014000, 0x4e934521c95791965196219a919b9529054105391345196219b1196119b2fe3193119a919b2ff419b1196919a21409187419991873199a) else (0x7006c05c05804002d01a000000, 0x1a5c130c1a6b12db1a5c1a5c2e190569186c1a63186b1a6437d131c1a5b131b1a5c45c1a591a5b13211a3cd300f904730571188319421893))))))))) else (if block < 224 then (if block < 186 then (if block < 167 then (if block < 158 then (if block < 153 then (if block < 151 then (if block < 150 then (0x6b05804503201f01f01b017000, 0x2cc131e131c13111a844210b911a5119f11a5e4190b891a4919e91a363f90b811a4119e11a161a5c1a5c37d1c4113041a7312031a5c) else (0x4203b03803102d02d01e00f000, 0xf8919e9289f8119e119dc3510fa30fa11a243410f9b0f991a1c3290f930f911a04)) else (if block < 152 then (0x16016016016016007007007000, 0x1010fa919f919d9fa219f1) else (0x1000c00c008008004000000000, 0x1a2413411c411249))) else (if block < 155 then (if block < 154 then (0xb008008008008008008004000, 0x1391a041a1c) else (0x51041035026022022013004000, 0x1fc11fc31b0c1b1c1f811f831f84591140919f419f31a5a58a131e1a511a7a13919d1116d19f919f9)) else (if block < 156 then (0x5005004c04003802801800c000, 0x1f841f5411511f8421ec1f8413ac201312db1f842011201312f91f841fe91feb1f841fe11ae11f64) else (if block < 157 then (0x8c07d06e05f04c038024014000, 0xf591ae112b11f6cf491fdb11931edcf411ad111a91ed4f311fc31b1411331b24162c1ac91ab9162b1aca219912fa201312f92014131c201312e31f9c2081135c201312f31f94) else (0x7506505904d04102e01e00f000, 0x2e111ec118341833171915b414931409156c146b1679144c144bf691af91a9114f11cfd12dc201312db2014bb41ffb12c31f74b6c1feb12db2014))))) else (if block < 162 then (if block < 160 then (if block < 159 then (0x7806806004c040034024018000, 0x13ae12dc12b1201421e4201413ce12d4205312c32014201320141cfd1b812013201421db201321dc2014140919ec19eb2e1914091864202318632024) else (0x3c03802402001c018010008000, 0x20141c4112a4205b11a3201420142014201421f4201421f420141f041edc)) else (if block < 161 then (0x3803803802c024020014010000, 0x1f2c200c211612dc2014201414091aaa1513201412dc1f5c11332014) else (0x4000000000000000000000000, 0x1ab9))) else (if block < 164 then (if block < 163 then (0x3802c02402001401000c00c000, 0x1ab911551af920bd203b1b0120bd1f651fe31af91ab9115509d11ac1) else (0x6605605604f04b04002c018000, 0x131e12dc12bb208c5d905e120845c921fc2084134512c4208312c32084135e12dc208312cb206c134520811342208312e92064)) else (if block < 165 then (0x3d02e01b00c000000000000000, 0x9421da909c11dbab711f891ea91b091a8db691f791dc91f2e1db91da11dba) else (if block < 166 then (0x8607606305004102e01f00c000, 0x12de201116d92114b4220190f2a1ea91b11c0620091e5912d92016bc6200112d92016b8e1ff11e4912d92016b611fe11e412016b591fd11e3111a11ee61fe11e091fe6) else (0x5904503202f02f02f01f010000, 0x12fd12dc219b12db219cb4920790fd11e39208660912de20111a49212cedc20811959212412de201118e9211c)))))) else (if block < 176 then (if block < 171 then (if block < 169 then (if block < 168 then (0x5404904903903202e023013000, 0xb2920d11d4a12c612c412a921ac6690671219c6592204219c12de12dc12b1219cf5322190f51221b219c) else (0x6c05d05204303402901e00b000, 0xf5d20f90ec91dc9ec30ec11f34ebb20f10eb920f3b3920e90eb11dc1eab0ea91ec4ea30ea11ebce9b20e10e9920e31a94b3120d91d92)) else (if block < 170 then (0x6705804d03e03202601a00b000, 0xfd521690fd2216be930e911f4ce8b0e891efc1ec4110d110a21b410f5106a20ac10d5102220a4fdd21010fda2103f8d0f8a1f4c) else (0x6e06e06204b03c03102200f000, 0x12b512b212b1b1921a107010f091ea91b31f5521910ec91e41ec30e8120aceab0e791f0c1eece9b21890e99218b1b2cb2121790eb11dd9))) else (if block < 173 then (if block < 172 then (0x3e02e02a01f01f01f017013000, 0x1be41bdc1beb1d0d1b8966d1bdc1bdb1bbc1bc31b596951cf51b611bbc1bbb) else (0x23023020018018008000000000, 0x2d914091bf414091d251bf41bf31ba91b71)) else (if block < 174 then (0x2702702702702702701b013000, 0x1d3c11811c011d341bf9ef91ea91b991bb11ba9) else (if block < 175 then (0x34034030028018014010010000, 0x1ebc202b1c131c291c2b02891c19140914091c091c211c231c19) else (0x1f01f01f01001000c00c008000, 0x5de1f1c1c5b1c53126112491ec41efc))))) else (if block < 181 then (if block < 178 then (if block < 177 then (0x1b01b018014004004000000000, 0x389140914091f261f241c691c31) else (0x8004000000000000000000000, 0x209412dd)) else (if block < 179 then (0x2802802802001401000c00c000, 0x203b1c9b1c911cab1c89140914091c711ca31c9b) else (if block < 180 then (0x1001001001001000c004004000, 0x13e120331c831391) else (0x2801c014010008008004000000, 0x1cc91ccb21cc1cb11df21df214091cc114091c79)))) else (if block < 183 then (if block < 182 then (0x1f01b01300b00b00b003000000, 0x1cb11cbb1cb92149214b204321f43a1) else (0x1001000c00c00c00c008004000, 0x1ec41f341f4c220c)) else (if block < 184 then (0x10004004004004004004004000, 0x1ea91cc11cd11ebc) else (if block < 185 then (0x2401801800c00c00c00c008000, 0x1d411d111d291d131d111b841cc915c92099) else (0x5505204f04b04b039023017000, 0x1391391c44c11aa1117d12621d69c11a991175124a12491d611d691e621f0d1110081118511821d431d41))))))) else (if block < 205 then (if block < 195 then (if block < 190 then (if block < 188 then (if block < 187 then (0x14010010010008004000000000, 0x1ea91ea920151ab91ab9) else (0x2e02601a00c00c00c004000000, 0x1ea91e411ea91e691e41891d6a1e611e311ea91e6a1ea9)) else (if block < 189 then (0x18018018018014010008008000, 0x1ea920a51e7120ad1ea91e69) else (0x4103503503102a02301800c000, 0x12d91e0920491cba12900a1121009911900911de11ab10a561cdc1aa90cbb1cd4))) else (if block < 192 then (if block < 191 then (0x4503b02c02201c014010008000, 0xb10a49222313100a91b191e996914091e89611d991ea91e711e711b81209c1b511e61) else (0x8207606e05e04f04002100e000, 0x124d1d5c1d5b1eda1f021d4c1ec91d4b1eca1791cc11cd92235171016911851eb114100c91ac10a591e891e991e91222d13900c11ab911851ea9b90a511f441ea9)) else (if block < 193 then (0x5304f04b03b02f024020010000, 0x2041201912de20111f79213412fd213321349d111551f891f511d941f391d931f3a1d8c21451d8b2146) else (if block < 194 then (0x2702701c010010010008008000, 0x9420c8320191f8120c220311fb9203120ca2029) else (0x54048048048038038020010000, 0x14091fe9213218c120b21ff1212a1a292081210220211ff921221a3120212001211a16e11acb20e21533))))) else (if block < 200 then (if block < 197 then (if block < 196 then (0x3a03a03603203202601b010000, 0x204121f112de1fe12162b6120492162f63213b216214091dcc1ae3213a) else (0x4403c03002c02802401c00c000, 0x2159214121512149201222261f4622211f5a209912c6216a207921721af320e21b03)) else (if block < 198 then (0x3302401001001001001000c000, 0xee4219920f9213c14091db31dbb1fc2151321491aec21091dcb) else (if block < 199 then (0x2a02602602602601a01600b000, 0x21a11fe51fe221512149ec320d91f3ceab20d11ecc) else (0x4703f02f01f01701300c00c000, 0x201221f2208221fa1e541e33201221f21e5c1e432199220121b18711d4512b521922191)))) else (if block < 202 then (if block < 201 then (0x3002001401401400c008004000, 0x16b11e1414731e331f510cc122091f8121e921da21f221e2) else (0x5204203e03202201b014010000, 0x2013214d1e44204b140914091e441e43197921c91e4c1e4b3bd21c93451a1916e114091e1c149b1e43)) else (if block < 203 then (0x2f02b02b02b02301b00f00c000, 0x21f114091e6b21f21e6b12de1e442219eec13451e3c1e3b) else (if block < 204 then (0x7d06a05303c025016008004000, 0x15900f11ab91abb1abc1aa01a21db41eac1dd41fc915100e91ab11ab31ea41abc14900e11aa91aab1e941da416114091ab21eabd9097a20121eab22341e44) else (0x2a02a02a02a01e01601600e000, 0x2cf122c422c32df922412269224ac422ac12992544)))))) else (if block < 214 then (if block < 209 then (if block < 207 then (if block < 206 then (0xc008008004004000000000000, 0x229c22a92269) else (0x1f01f01b01401000c008004000, 0x2311239231124d424cc22a42bf423b9)) else (if block < 208 then (0x1701701701300b007007003000, 0x237123512325234123f1239) else (0x1c01c014014014014014010000, 0x24b122f123b923b9231e231c2311))) else (if block < 211 then (if block < 210 then (0x2001401001001000c00c008000, 0x22b10cd222e1232c224c2c4122440321) else (0x2f02702701701701700f00c000, 0x1409231122a90cd922f1232922c10ea21b122b90d2a22e9)) else (if block < 212 then (0x1501501100e007007007004000, 0x23596951b923341b91c41) else (if block < 213 then (0x3702b017017017017014014000, 0x22fd22fa231122591195225b1192124921923512251118d11a211a1) else (0x18018018018004004004000000, 0x24fe23c924fc23cb23a123c1))))) else (if block < 219 then (if block < 216 then (if block < 215 then (0x4704704004003003002400c000, 0x1c9140924f423db23ab251422440341250c246523d1246223d323b1250c2381242523c1) else (0x4903e03302802402001c000000, 0xe5d0e5a22a4d0d0d0a24cccd30cd124d4229c23b9226923b92261119d2263119a134123f1)) else (if block < 217 then (0x5f04b04b04b040030024014000, 0x23b9227111ad120212d91e922c10eaa23e1242d23e3242a22e522e2233411a523e122c9228a23b9226911a5226b11a2) else (if block < 218 then (0x18018014014014014014014000, 0x24b123b9227911b5226b1202) else (0x6c058048034020020014010000, 0x24b1229111c5226b226c249224e6251c23a9242922890a6122b1226c24b1228111bd226b12da24a1252524b91c4322b90e7124192481)))) else (if block < 221 then (if block < 220 then (0x47044034020014014014004000, 0x1cd2454248b2453248c2c6d245c247b245b247c24d92395250124c3246c247324332501) else (0x5805405004403402401800c000, 0x2ba42ba428f412912ba42bc92bcb28ec2ba42bc12bc328dc29fc2ba12ba32ba4140922b422b314091e241e23)) else (if block < 222 then (0x3b03b02b02002001001000c000, 0x129229141291291398226a928f3135c290c128b2bbc2ba42b5c11512ba4) else (if block < 223 then (0x3303302f01f01300b007000000, 0x26a926a9257a298429632611298c297325d9258125b18992913) else (0x1a01a00f00f00f004000000000, 0xb042bcb2934e312bc329242831)))))))) else (if block < 261 then (if block < 242 then (if block < 233 then (if block < 228 then (if block < 226 then (if block < 225 then (0x4703b02f02b01b00b000000000, 0x2df91409257122412df128b117411719294c14a3297314092944147b2963e3928692589) else (0x5405004403c02c02001c010000, 0x1a592de92974259922492de12e012dc1296c296b2d21297429932d712cf1297429732cf12571297c297b)) else (if block < 227 then (0x1c01c01801401401000c000000, 0x13ce25d925e113f5140929542953) else (0xc008008008004000000000000, 0x261129631203))) else (if block < 230 then (if block < 229 then (0x18004004004000000000000000, 0x277226e92b8c26b129cb26b9) else (0x4602e01e00b00b000000000000, 0x2261289127c226d126a127da2b8426c929d327d21f3140929c327821513c94092126b9)) else (if block < 231 then (0x3003003002c02c01c00c00c000, 0x1a5a22712dd9269927ea2d712b7c26e129d3264127f227da) else (if block < 232 then (0x1801401001000c00c000000000, 0x2b2c254a26a92b6426812862) else (0x1401000c00c008004000000000, 0x2729273125aa26a9254c))))) else (if block < 237 then (if block < 235 then (if block < 234 then (0x18018018018018018018008000, 0x26a9111d1202273126a91202) else (0x43034034024024014004004000, 0x1f428f427a9285a226a2e0a27b126f22dd2264a27b926da17412b6b268215432831)) else (if block < 236 then (0x3803402001401401000c00c000, 0x135e134513422a0412812bd428311155286928692831115509d12839) else (0x3502d02601f018018008004000, 0x257128c137d28b937926a937926a92e212dc12a142a1313452891))) else (if block < 239 then (if block < 238 then (0x2b02401c008000000000000000, 0xaf9254d2b0928e123b926a911a5256311ca23b926a9) else (0x4404403d03502d02202200b000, 0x22928f12909297128f1296122928f12961b092ba901d928e128d92555b012b2e28f1)) else (if block < 240 then (0x1200f00c00c00c00c008004000, 0x21220a28f125fb25f3) else (if block < 241 then (0x2202202201e00b00b00b000000, 0x22a91e922c12e59293929911e128f12921) else (0x2202201a01a01a01601200b000, 0x28f126ab28f128f122a28f11e1293125ad)))))) else (if block < 251 then (if block < 246 then (if block < 244 then (if block < 243 then (0x2001401401400c00c004000000, 0x26a926ab2a4929122a3912952a31290a) else (0x2902502201f017010010010000, 0x258c2191f928a42574219257422d1025126a926ab)) else (if block < 245 then (0x1000c00c008008008008004000, 0x2b542b3c28b4289c) else (0xb00b004000000000000000000, 0x20128bc1581))) else (if block < 248 then (if block < 247 then (0x2201e01301300f00f00f00b000, 0x2b542392b2428b428f128cc20128c425a4) else (0x4102e01a01a00b007000000000, 0x2c925b911d511e211e1233902a111dd11da11d924128f10d512a512a2c34128bc)) else (if block < 249 then (0x3001401001000c008008004000, 0x235125c103c5256b02b2256c02b1140914092a6125d92351) else (if block < 250 then (0xa509508106e04e03602700f000, 0x18a921b922121e3311dd25e925c125d225d12c925e923fd234a2349235902d125e10a7128f10d612a692a71235102c925d911dd120212012b90e650e722884234902b125d10db529610d392a90d130d3125fc) else (0x5c05805005004c04802c010000, 0x14092a792a912a892611236902f925d9120525db12021221236102f125c90d2325cb0d212ae41205256925922963))))) else (if block < 256 then (if block < 253 then (if block < 252 then (0x6704f03c02401000c004000000, 0x2311033926090ded260b0dea3292a810d1b0d19289c260103f5260303f2257403392371027d027a02892a8114092a892a911409) else (0x6d06d06d06d05103d02e017000, 0x23510379261911ed26131202126111e5260129b1273a2609379230523022311379261111e5261311e212493412a890e6d0e6a28b42b24)) else (if block < 254 then (0xc008008004004004000000000, 0x14092a9923b9) else (if block < 255 then (0x2700f00f00c008004004004000, 0x23a902c126210f3d29b90eb238923b923b91409) else (0x2802802402002001c01c018000, 0x140914092aa126a923b902c9262911f512021319)))) else (if block < 258 then (if block < 257 then (0x4203a02300b00b008004000000, 0x23b926a937926a911e5263311fa13912379030126a911dd12021379d7b18b126a9) else (0x3202e02a02a02a020016008000, 0x14092ab13102092aea4d004a037933003101f92aa926a926ab)) else (if block < 259 then (0x3202e02a02702701b00c006000, 0x23b92ab91c11409011d011a1c9009500922ad14114093901f1) else (if block < 260 then (0x4e03a02601601600b007003000, 0x264103e5264303e228ac26390313263b03112b3423f10265026228a41f9020b020926a92ac1225) else (0xb20a309407806404c030018000, 0x3290d330d312b3c3210d2b0d292b542391031926810d2326830d212bdc2389031126790a792af22381030929c109b229f1092123b90379266906c5267305ea257c23b90379265104d52663045223b9264903fd264b03fa2574))))))) else (if block < 280 then (if block < 270 then (if block < 265 then (if block < 263 then (if block < 262 then (0x9c08d07e06605703f030018000, 0x36910ed106225f636110cd101a25fe23b1035926a10fc526a30fc23510f850f82289c23a9034926990f4529d10eb23410e750e7228b423a1033926910df526930df22399033126890dbd29c90d39) else (0xa409508606e05b04302700f000, 0x329238b23892b4439922ed22ea28cc2271189923d91fa126e320ea3b92ad11de51de228bc23d10529226118a926d3194a23c1038126b90a8128f10da12ad923b9037926a9120526ab12023711105110225b4)) else (if block < 264 then (0x8e07e06a05b04c03902200f000, 0x2435264929e92812120526f9264929e1278ae752641277a2a22d33263926792afa3fd26f929d9276229a237923b92701252d271324aa37926f9243526fb2432341241d241a28d4) else (0xcb0af09407805c040028018000, 0x23b904592749121526ab126226144592741120d2613124a26141249230103f127390a8929590de92614240103c926a9122526ab122225dc23f903c125910db325930db125dc2ab92aa92ac12aed2ac32aea278a278d29e929d9120526a9284128192b9b282a))) else (if block < 267 then (if block < 266 then (0x3803803803802001c01c004000, 0x240903d12831120526ab137a283124b103792751121d26ab131a24b1) else (0x3c02600e008004000000000000, 0x492431276103d92919264c23ec02c92759048e265c0331491201289426ac)) else (if block < 268 then (0xc00a408c07405c044028014000, 0x2451041927b10b5e2971288c11a12449041127a10ae626ac12012441040927990ad6271c11e12439040127910aae26ac1201243103f927890aa1296126ac242103e927810dab2adc2a441119241903e127790a912a19241103d927892929278e) else (if block < 269 then (0xc70b009808006805003401c000, 0x3942351280924ee270c2399226a18a1248920b226f41fd122b9185924811df927f91e012479058a26aa120626dc1a412471044126aa120626c417392469043927c90bf6298126ac12012461042927c10bae289411992459042127b90b86297926ac1201) else (0x8b07506f06104d03d02a013000, 0x4124c228190405264b265c5914095101f12b0101f212012999291929a929291e3627d927f127f9aa12811276129a929e2d7425d9280a275a2b9426893f928112411299926fc))))) else (if block < 275 then (if block < 272 then (if block < 271 then (0xaf09c08907605a04202a016000, 0xdcc2701265129e12b94459284925352713271446a2841243d26fb270c24b9046128390ab128f12b112be524b104592831122526ab26ac24a9045128290aa929c92b4c24a1044929c129f929c25924b1282104dd26632664) else (0x5004c03c038038038028014000, 0x2b612853267527e3278b2b59124d2571295c295b18b92b1921c91e2c1e2b1225284928212b9b2b9c)) else (if block < 273 then (0x2f02b01f01701301300b000000, 0x1409140928f42bc9190121c12ba112952bb19d111552ba9) else (if block < 274 then (0x7f06704b03302c020014014000, 0x24e904892b710db9272611d924d904812b6916242ba12b6a162322412509276b047c276c047b18c018b2ad50184018314092bc215132b4e266e280427cc26c6) else (0x97088070061052043034018000, 0x591140919e419e32509056927db185c27dc185b4e924c9182c182b4c1140915ac148b4b916b1156414634a9165914441443250104a12b590dc12bd92a4d14e124f104912b790b3c287611ab)))) else (if block < 277 then (if block < 276 then (0x98088078068058040028018000, 0x22412509249c249b21c92509248424831979224122bc22bb197921c91e341e332241056927f31dfc27f41dfb190125111fa91dc427ec1ad318b91ef11d541d5323bd037d27e31f1428041c53) else (0x8f07707305b04b033023013000, 0x2b412b312afb2af42afc2af3140928d128a92a232a1c2a242a1b134528792a0c2a0b1409270926592b912b7429cb23bd2571299c299b140925712964296337d29a3291c29a4291b)) else (if block < 278 then (0x9009007806405003c024010000, 0x2c152c212c122c232c112c24253904e1283128332834253104d9279127932834252904d127892b712856252104c9278127832b142b0c1409271126612b992792296426ad29a329ab) else (if block < 279 then (0x6306305304703b023023000000, 0x12dc2e3c12732f0c2e2c12792f04230d230a23092be9122d2beb122a2bec12292852c3d2c4902822c3a2c4b02812c392c4c) else (0x14014014004004004004004000, 0x2d812e6c2cf92cc12d01)))))) else (if block < 289 then (if block < 284 then (if block < 282 then (if block < 281 then (0x4b04b03701f00f00f00f004000, 0x2ca12e642d192e632d1a2be92dc12ce22d112ce12d1217192e432cb2153b93909292d012d71) else (0x2c02c02c02c028020020010000, 0x2c8914092c89225a2de92cd92d2a2e5c2d212e5b2d22)) else (if block < 283 then (0x5f05b04304304303b02f017000, 0x2d71120526a92d792d612e932d922cf112492e342cd12dba14092ca12e7b2e4c2e7c2e4bd6b26112d392c992e732cba) else (0x1c01c01801400c008004000000, 0x22992df92bf12df912de2eb42cf1))) else (if block < 286 then (if block < 285 then (0x3402c02c01c018014010004000, 0x2cf1124928b12df12ebc2ebb25a11409140922a12ec42ec32cf1) else (0x1c01801400c00c008004004000, 0x14092e192bf92e192cf12d712d71)) else (if block < 287 then (0x2b014014010008004004004000, 0x5d92cf111e52c73123212491a011ec12e112cf11409) else (if block < 288 then (0x3402c02402402402001c004000, 0x2e590eaa2e3a2ded2e312e2923b905d92d7112052c7b123a2d71) else (0x3c028028028028020010004000, 0x2ef42cee2d0c2cec2d0e2cf12cf32cf12cf32c8412412cf12cf32ed12d23))))) else (if block < 294 then (if block < 291 then (if block < 290 then (0x1c01401000c004000000000000, 0x2dc42e242cf414092dc42e042cf4) else (0x3502902501b017013004004000, 0x1249010b01092c219d009a2c8c2c192c111b12c09007b00791409)) else (if block < 292 then (0x5204203201e01b01b010004000, 0x2c41028d028a02892c390275027202812c312c91025b2c9302592351b501b201b11409012501221409) else (if block < 293 then (0xb209a07e06704f03f02f018000, 0x2cb90ad12e490df12dce11e12cb10de32cb30de12eec2ecc112110922d92ca90ac12cc32cc42e4109ba2ea909292e4209b9234406ed06ea0639237506bd05aa05a94f12c49051a2ee105192ee22c99040d2c9b040a2ca40339) else (0xc80b009407c060048030018000, 0x2cf1124d2cfb17a22d0c17112d010ad92e290e092ee92ed514e92cf1124d2cf3124a2cf4124923192ce910dd2e6910522cf412492ce10fcd2ce30fca2dc412292cd90f4d2e590eba2dee11912cc90e2d2e510e022cf4124923112cc10dfb2cc30df92cf4)))) else (if block < 296 then (if block < 295 then (0xa408c074064050038028018000, 0x1a0a26112e71279a2e7a269114092d3924452d3b244223a1140923152312231112492d3122db2d3322d9225a1ed92d2320f22d2c1fd914091d851d821c691b511d1d1ba21ba12be918b92d1319522d141951) else (0x7205e04b03c03803401c004000, 0x124d2e892cc22e8a2cc1dfb2d312e812ca92e8a28d2d492c922c912cf12d412d492c352d4b2c322d4c2c312d412c0d2d432c0a2d442c091409)) else (if block < 297 then (0xa308b07f06c054038028010000, 0x2c692d6104152d6304122ca41409012d012a1c92c6100a500a22c8c2d71124d2d5b125a2cf4139123512d5112552cf312622cf412612cc22cc52ed92e81124d2cf12e9b2d9a2efc2d6923152cf12d322d31) else (if block < 298 then (0xad09607f06b058044030018000, 0x12124412d990e2b2cc32d8411924312d910ae12e492dd412652d792ea12da22efce132d392e992cca2e8a1a1226f92e9127a22e7a14092d79244d2d7b244a23b92d7112652d7312622cf423a12d690e032d6b0e012ef4) else (0x5a04602e017000, 0x14092ef92e542efa2e5325111fb12dab1dc42d8c1adb13924b12db1126d2d732d7412924492da10ae92e512d74))))))))))
private def f5Moves (i : Nat) : Nat := readVariable f5MovesBlocks 3 i
def level5 : IndexedLayer := ⟨2388, fun i => unpackKey wordDictionary 8 (f5Key i), fun i => readCuts cutDictionary (f5Cuts i), f5Moves⟩

private def f6KeyBlocks (block : Nat) : Nat :=
  (if block < 30 then (if block < 15 then (if block < 7 then (if block < 3 then (if block < 1 then 0x4cc39727120501f0000004cc3972711ed0c80000004cc3972711ed0b30000004cc3972711ed07b0000004cc3972711ed06e0000004cc3972711ed02f0000004cc3971ed1c71090000004cc2bb2711ed109 else (if block < 2 then 0x4c03972711ed10906500042e3973062711ed10900042e3972b12711ed10900000051a4cc3971ed1090000004cc47a3971ed1090000004cc43b2711ed1090000004cc3fa3971ed1090000004cc3972f41ed109 else 0x4cc3972051ed1c71090004cc3971ed1c01090d20004cc3852711ed1090aa0004cc3852711ed1090450004cc3062b12711ed1090004cc2b12711ed1090aa0004cc2b12711ed1090450004c03972711ed109090)) else (if block < 5 then (if block < 4 then 0x4cc3972711ed0aa0900004cc3972711ed0aa0450004cc3972711ed0aa01f0004cc3972711ed0900650004cc3972711ed0650450004cc3972711ed06501f0004cc3972711ed02e01f0004cc3972641ed1090d2 else 0x4cc3972711ed10901f0004cc3972711ed10901a0004cc3972711ed1090160004cc3972711ed1090120004cc3972711ed10900d0004cc3972711ed1090090004cc3972711ed1090050004cc3972711ed0fa01f) else (if block < 6 then 0x4cc3972711ed10905c0004cc3972711ed1090500004cc3972711ed10904a0004cc3972711ed1090450004cc3972711ed10903e0004cc3972711ed1090380004cc3972711ed1090310004cc3972711ed10902f else 0x4cc3972711ed10909d0004cc3972711ed1090950004cc3972711ed1090900004cc3972711ed1090880004cc3972711ed1090810004cc3972711ed10907b0004cc3972711ed10906e0004cc3972711ed109065))) else (if block < 11 then (if block < 9 then (if block < 8 then 0x4cc3972711ed1090d70004cc3972711ed1090d20004cc3972711ed1090cd0004cc3972711ed1090c80004cc3972711ed1090be0004cc3972711ed1090b30004cc3972711ed1090aa0004cc3972711ed1090a1 else 0x4cc3972711ed1541090004cc3972711ed14e1090004cc3972711ed13e1090004cc3972711ed1091000004cc3972711ed1090f10004cc3972711ed1090ec0004cc3972711ed1090e20004cc3972711ed1090dc) else (if block < 10 then 0x4cc3972711ed1cb1090004cc3972711ed1c71090004cc3972711ed1ae1090004cc3972711ed1a91090004cc3972711ed1931090004cc3972711ed18f1090004cc3972711ed1751090004cc3972711ed16b109 else 0x4cc39729f2711ed1090004cc39729e2711ed02f0004cc3972931ed1090d20004cc39727125710901f0004cc3972712051ed1090004cc39727120510901f0004cc3972711ed1de0aa0004cc3972711ed1de065)) else (if block < 13 then (if block < 12 then 0x4cc3972f92711ed1090004cc3972f42b11ed1090004cc3972c42711ed1090004cc3972bd2711ed1090004cc3972bb2711ed1090004cc3972b12711ed1090004cc3972b12711ed0c80004cc3972a12711ed109 else 0x4cc39734a2711ed1090004cc3973432711ed1090004cc39733c2711ed1090004cc3973322711ed1090004cc3973112711ed1090004cc39730e2711ed1090004cc39730b2711ed1090004cc3973062711ed109) else (if block < 14 then 0x4cc3a13972711ed1090004cc3973852711ed0aa0004cc3973852711ed0650004cc39737b2711ed1090004cc39736b2711ed0b30004cc3973662711ed1090004cc39735d2711ed1090004cc39734d2711ed109 else 0x4cc3bf3972711ed1090004cc3bf3972711ed0900004cc3bf3972711ed0450004cc3bf2711ed1090aa0004cc3bf2711ed1090450004cc3b93972711ed1090004cc3b33972711ed1090004cc3aa3972711ed109)))) else (if block < 22 then (if block < 18 then (if block < 16 then 0x4cc42e2711ed1090aa0004cc42e2711ed1090450004cc4163972711ed1090004cc40f39733c1ed1090004cc40f3971ed1090d20004cc3fa39736b1ed1090004cc3e23972711ed1090004cc3df39727110901f else (if block < 17 then 0x4cc4653972711ed1090004cc4653971ed1090d20004cc4593972711ed1090004cc43f3972711ed1090004cc43b3972711ed1090004cc4363972711ed1090004cc42e3972711ed1090004cc42e3062711ed109 else 0x4cc4b83972711ed1090004cc4a839727110901f0004cc49f3972711ed1090004cc4933972711ed1090004cc47f3972711ed1090004cc47a3972711ed1090004cc46f3972711ed1090004cc46539733c1ed109)) else (if block < 20 then (if block < 19 then 0x4e93972711ed1090900004e93972711ed1090650004e44cc3972711ed1090004e04cc3972711ed1090004d84cc3972711ed1090004d34cc3972711ed1090004cc4c03972711ed0900004cc4c03972711ed045 else 0x4fa4cc3972711ed1090004f94cc3972711ed06e0004e94cc47a3971ed1090004e94cc43b2711ed1090004e94cc3972711ed1090004e94cc3972711ed0aa0004e94cc3972711ed0650004e94cc2bb2711ed109) else (if block < 21 then 0x5484cc2b12711ed1090005483973062711ed1090005483972b12711ed1090005354cc3972711ed10900052e4cc3972711ed10900051a4cc3972711ed1090005094cc4653971ed1090005094cc40f3971ed109 else 0x4cc3972711ed10901f00d4cc3972711ed10901f0094cc3972711ed10901f00500054b4cc3972711ed10900054851a4cc3971ed1090005484cc42e2711ed1090005484cc3972711ed1090005484cc3972711ed07b))) else (if block < 26 then (if block < 24 then (if block < 23 then 0x4cc3972711ed1090450384cc3972711ed1090450314cc3972711ed10904501f4cc3972711ed1090450094cc3972711ed10902e01f4cc3972711ed10901f01a4cc3972711ed10901f0164cc3972711ed10901f012 else 0x4cc3972711ed1090900124cc3972711ed10906505c4cc3972711ed1090650504cc3972711ed1090650454cc3972711ed1090650314cc3972711ed10906501f4cc3972711ed10906500d4cc3972711ed10904503e) else (if block < 25 then 0x4cc3972711ed1090aa01f4cc3972711ed1090aa0164cc3972711ed1090900884cc3972711ed1090900814cc3972711ed1090900654cc3972711ed1090900454cc3972711ed1090900384cc3972711ed10909001f else 0x4cc3972711ed1090d201f4cc3972711ed1090d201a4cc3972711ed1090aa0a14cc3972711ed1090aa0904cc3972711ed1090aa0814cc3972711ed1090aa0654cc3972711ed1090aa0504cc3972711ed1090aa045)) else (if block < 28 then (if block < 27 then 0x4cc3972711ed1090d20aa4cc3972711ed1090d20a14cc3972711ed1090d20904cc3972711ed1090d20884cc3972711ed1090d20654cc3972711ed1090d205c4cc3972711ed1090d20454cc3972711ed1090d203e else 0x4cc3972711ed18e1090654cc3972711ed18e1090454cc3972711ed1641090654cc3972711ed1641090454cc3972711ed14d1090454cc3972711ed1090fa0d24cc3972711ed1090fa01f4cc3972711ed1090d20cd) else (if block < 29 then 0x4cc3972711ed1c01090904cc3972711ed1c01090654cc3972711ed1c01090454cc3972711ed19f1090aa4cc3972711ed19f1090904cc3972711ed19f1090654cc3972711ed19f1090454cc3972711ed18e109090 else 0x4cc3972711ed1df1090d24cc3972711ed1de1090d24cc3972711ed1de1090aa4cc3972711ed1de1090904cc3972711ed1de1090654cc3972711ed1de1090454cc3972711ed1c01090d24cc3972711ed1c01090aa))))) else (if block < 45 then (if block < 37 then (if block < 33 then (if block < 31 then 0x4cc3972711fb1ed1090aa4cc3972711f91ed1090904cc3972711f51ed1090654cc3972711f31ed1090454cc3972711ed1e71090454cc3972711ed1e61090654cc3972711ed1e21090904cc3972711ed1e11090aa else (if block < 32 then 0x4cc3972712051ed14e1094cc3972712051ed1090d24cc3972712051ed1090aa4cc3972712051ed1090904cc3972712051ed1090654cc3972712051ed1090454cc3972712051ed10901f4cc3972711fd1ed1090d2 else 0x4cc39727123f1ed10901f4cc39727122f1ed10901f4cc39727121a1ed10901f4cc39727120a1ed10901f4cc3972712051ed1c71094cc3972712051ed1a91094cc3972712051ed18f1094cc3972712051ed16b109)) else (if block < 35 then (if block < 34 then 0x4cc39729e2711ed10902f4cc3972932712051ed1094cc3972932711ed1090d24cc3972932711ed10901f4cc3972792711ed10901f4cc39727126e1ed10901f4cc3972712641ed1090d24cc3972712571ed10901f else 0x4cc3972b12711ed10901f4cc39729f2712051ed1094cc39729e2711ed1090d24cc39729e2711ed1090cd4cc39729e2711ed1090aa4cc39729e2711ed1090904cc39729e2711ed1090654cc39729e2711ed109045) else (if block < 36 then 0x4cc3972b12712051ed1094cc3972b12711ed1090d24cc3972b12711ed1090c84cc3972b12711ed1090aa4cc3972b12711ed1090904cc3972b12711ed1090654cc3972b12711ed1090454cc3972b12711ed109031 else 0x4cc3973062711ed1090aa4cc3973062711ed1090904cc3973062711ed1090654cc3973062711ed1090454cc3973062711ed1090384cc3973062711ed10901f4cc3972c42b12711ed1094cc3972b12a12711ed109))) else (if block < 41 then (if block < 39 then (if block < 38 then 0x4cc39733c2711ed10903e4cc39733c2711ed10901f4cc3973113062711ed1094cc3973062f92711ed1094cc3973062b12711ed1094cc3973062712051ed1094cc3973062711ed1090d24cc3973062711ed1090be else 0x4cc39733c2b12711ed1094cc39733c2a12711ed1094cc39733c2712051ed1094cc39733c2711ed1090d24cc39733c2711ed1090aa4cc39733c2711ed1090904cc39733c2711ed1090654cc39733c2711ed109045) else (if block < 40 then 0x4cc39736b2711ed1090d24cc39736b2711ed1090b34cc39736b2711ed10901f4cc39736a2712051ed1094cc39734d33c2711ed1094cc39733c3322711ed1094cc39733c3062711ed1094cc39733c2f92711ed109 else 0x4cc3973872711ed1090d24cc3973852711ed1090d24cc3973852711ed1090aa4cc3973852711ed1090904cc3973852711ed1090654cc3973852711ed1090454cc39736b33c2711ed1094cc39736b2712051ed109)) else (if block < 43 then (if block < 42 then 0x4cc3bf3972711ed10901f4cc3b93972711ed1090d24cc3b33972711ed1090904cc3aa3972711ed1090654cc3a13972711ed10901f4cc3973922711ed10901f4cc39738c2711ed1090654cc3973882711ed109090 else 0x4cc3bf3972bd2711ed1094cc3bf3972b12711ed1094cc3bf3972712051ed1094cc3bf3972711ed1090d24cc3bf3972711ed1090aa4cc3bf3972711ed1090904cc3bf3972711ed1090654cc3bf3972711ed109045) else (if block < 44 then 0x4cc3df3972711ed1090904cc3df3972711ed1090654cc3df3972711ed10904a4cc3df3972711ed1090454cc3bf39734a2711ed1094cc3bf39733c2711ed1094cc3bf39730e2711ed1094cc3bf3973062711ed109 else 0x4cc40f3972711ed1090d24cc40f3972711ed1090a14cc40f3972711ed10901f4cc3e23bf3972711ed1094cc3e23972712051ed1094cc3df3bf3972711ed1094cc3df3972711ed1090d24cc3df3972711ed1090aa)))) else (if block < 52 then (if block < 48 then (if block < 46 then 0x4cc42e3972711ed1090904cc42e3972711ed1090654cc42e3972711ed1090504cc42e3972711ed1090454cc42e3972711ed10901f4cc42d3bf3972711ed1094cc40f39733c2711ed1094cc40f3972712051ed109 else (if block < 47 then 0x4cc42e3bf3972711ed1094cc42e39733c2711ed1094cc42e3973062711ed1094cc42e3972b12711ed1094cc42e3972712051ed1094cc42e3972711ed1090d24cc42e3972711ed1090aa4cc42e3972711ed10909d else 0x4cc4653972711ed1090904cc4653972711ed1090654cc4653972711ed10905c4cc4653972711ed1090454cc4653972711ed10901f4cc44f39733c2711ed1094cc43f42e3972711ed1094cc42e4163972711ed109)) else (if block < 50 then (if block < 49 then 0x4cc4653bf3972711ed1094cc46539733c2711ed1094cc4653973062711ed1094cc4653972b12711ed1094cc4653972a12711ed1094cc4653972712051ed1094cc4653972711ed1090d24cc4653972711ed1090aa else 0x4cc4a83972711ed1090d24cc4a83972711ed1090954cc4a83972711ed10901f4cc4a33972712051ed1094cc47f4653972711ed1094cc4654593972711ed1094cc46542e3972711ed1094cc4654163972711ed109) else (if block < 51 then 0x4cc4c03972711ed1090d24cc4c03972711ed1090aa4cc4c03972711ed1090904cc4c03972711ed1090654cc4c03972711ed1090454cc4a84653972711ed1094cc4a839733c2711ed1094cc4a83972712051ed109 else 0x4d84cc3972711ed1090454d34cc3972711ed10901f4cc4c93972711ed10901f4cc4c63972711ed1090454cc4c43972711ed1090aa4cc4c23972711ed1090d24cc4c03bf3972711ed1094cc4c039730b2711ed109))) else (if block < 56 then (if block < 54 then (if block < 53 then 0x4e94cc3972711ed1090d24e94cc3972711ed1090aa4e94cc3972711ed1090904e94cc3972711ed1090654e94cc3972711ed1090454e94cc3972711ed10901f4e44cc3972711ed1090d24e04cc3972711ed1090aa else 0x4e94cc43b3972711ed1094e94cc42e3972711ed1094e94cc3bf3972711ed1094e94cc39733c2711ed1094e94cc3973062711ed1094e94cc3972bb2711ed1094e94cc3972b12711ed1094e94cc3972712051ed109) else (if block < 55 then 0x4f94cc3972711ed1090d24f94cc3972711ed1090aa4f94cc3972711ed1090904f94cc3972711ed10906e4f94cc3972711ed1090654f94cc3972711ed1090454e94cc47a3972711ed1094e94cc4653972711ed109 else 0x5094cc3972712051ed1095094cc3972711ed1090d25094cc3972711ed1090885094cc3972711ed10901f4fa4e94cc3972711ed1094fa4cc3972712051ed1094f94e94cc3972711ed1094f94cc3bf3972711ed109)) else (if block < 58 then (if block < 57 then 0x5484cc3972711ed1090655484cc3972711ed1090455484cc3972711ed10901f5354cc39733c2711ed10952e4cc4653972711ed1095094cc4653972711ed1095094cc39733c2711ed1095094cc3972f92711ed109 else 0x5484cc3973062711ed1095484cc3972b12711ed1095484cc3972712051ed1095484cc3972711ed1090d25484cc3972711ed1090aa5484cc3972711ed1090905484cc3972711ed1090815484cc3972711ed10907b) else (if block < 59 then 0x54b4e94cc3972711ed10954b4cc3bf3972711ed10954851a4cc3972711ed1095484e94cc3972711ed1095484cc4653972711ed1095484cc42e3972711ed1095484cc3bf3972711ed1095484cc39733c2711ed109 else 0x54b5484cc3972711ed109))))))
private def f6Key (i : Nat) : Nat := readPacked f6KeyBlocks 21 i
private def f6CutsBlocks (block : Nat) : Nat :=
  (if block < 30 then (if block < 15 then (if block < 7 then (if block < 3 then (if block < 1 then 0x40020008000002244680000000800000324ef80000000804000324af0000000000400022feb44000000800000224af80000000804000201ef0000000080400022def14200000804000224e70 else (if block < 2 then 0x40040008040008276f92000000800400e35ff22000008800000e34ff24000000800000224ef84000000804000224ef14000000800000224ef8100000180000022cef42000000800000224ef6 else 0x2000000800000235ef4200180080000023ded0000000080080012defc000000081080023de7c0000008800000e2dff6020000000000003dff6020000881000023cff64004000805000864ef9)) else (if block < 5 then (if block < 4 then 0x2014000801800a24ce4000000081480022cca400000008048003284f40004000000000a27ce9000001081000022ecec1000000800001a234f00000000804000201e702001000900000035ef4 else 0x40000008000002206f84000000800000234ef8000000080000022defc5000001800000224ff05000001800000224ff0000000080000023defc4000000800000224ef800020008040002218f0) else (if block < 6 then 0x4000000800000235ef84000001800000835ef040000008000002206f8000000081000023cefc4000000800000235ef8000000080000023defc4000000800000235ef840000008000000006f8 else 0x6000000000000a34ef040000008000002206f84004000800000a24ef94000000800000234ef80000001800000a3def4200000000000083d6b440000008000000242f84000000800000827ef9))) else (if block < 11 then (if block < 9 then (if block < 8 then 0x40000008000002042f84001000800000215ef84000000804000225ef840000008000000246f8000000080000002debc40000008000000242f8000000080080002cefc4000000800000225efa else 0x4000000800000024ef84000000000000234ff54000000800000024ef84000000800000035ad8000000080000002de9c60000000000002146f26000000000000035ed2000000080000021d6bc) else (if block < 10 then 0x100080000002cefc4000000800000215cf80000000800000025efc4000000000000034fe56000000000000024ef2200000080000022def8200000000000002cef6200000080000002dee8 else 0x4000000800000224ef80000000804000201ef040010008000002356f800000010000002256f74000000800000224ef840000008000002046f8000000080400032cef51000000800001a2def0)) else (if block < 13 then (if block < 12 then 0x6000000800000234ef20000009800000a24ff6000000081400082d6f00000000810000827ef00000000804000a24ef00000008800000a35ff20010008801000a24ff22000000800000235ef6 else 0x800020205efc0000000800000224efc0000000808000225efc000000080000022defc4000000004000824ef04000000800000a24ef00000000000000a3cff40000000800000e3dff6) else (if block < 14 then 0x8000002217f8000000080080032cce8000000080000022fce80000000008100235ff1000000100010032caf20000000000000a34ff40000000008000a35ff000000008000000256fd else 0x81000082def82010000801000a25ef00000000814000a2cef0000000081080082d6fc000000081400082def400000008000002056f80000000004000a25ef00000000014000825ef0)))) else (if block < 22 then (if block < 18 then (if block < 16 then 0x201000080000043cef4000000081400022def50000004800000225cfe0000004808000224efe0000001000020a15ef6000000100010022cef7000000080000022defc100000080000022d7f0 else (if block < 17 then 0x6000000c00000234cf06000000c00020215ef06000000804000234ef0001000100000022def30000000800000224ef80000000800000225ef92000000800000635ef0000000080040063def4 else 0x4000000800000234ce140000010000002246f3000000180000022def14000000800200a34df04000000804020024ef54000000804000204cf16000000800000824cf12000020c00008225ef4)) else (if block < 20 then (if block < 19 then 0x4004000804000a26e79000001080400182fef94000000c04000234ef2000000080000063dff6000001980000023def44000001800040236ef04004000801000264ef1000000081400022eef4 else 0x6000000804000224ef15000000800041224af04000000804000226ef14000000804000226ef14000000804000226ef10010000001000234de40000010800001227ce14200000804000226e70) else (if block < 21 then 0x20000880008023def42000008000000e3dfb62200008000080a35ff24000000c00000234ef8000002080000022dcf84000000800000204cf86000000c00008224ef02000020c00008224ef4 else 0x50000018000002206f0000000080000023da784000000800000224a784000000800000a24ef8200000880000023def4200000800000063def4200000880000023def4200000800000023feb4))) else (if block < 26 then (if block < 24 then (if block < 23 then 0x81000001de31000000081000001cef10000000a10000238e782000000a1000001de304000000800000200e7840000008000002306f800000008000002296f85000001800000224a70 else 0x4004003000000004e7140000008000002276f140000000000000376f1000000080000082eef14000000800000027ef100000028000012296f140000010000002276f1000000081400002aef4) else (if block < 25 then 0xa000003286f8000000080080022d6b85004000800000020ef10214000000000015ef1000000000000002d670000400081000080ce710214000800000005e714000002800000260e71 else 0x40000009000002116f840010008000002356c8000000080080022c6fa001000080100082cef1000000080080083deb0000001080080082c6f1000000080080083c6f00000000800000034631)) else (if block < 28 then (if block < 27 then 0x100080080021c6fc40010008000002056ea5004000800024205ee14001000800000235ec850010008000002076f140010008000002156e8000000080402420eee44001000804000225ec0 else 0x200000108000102def12000001a1001000cff0600000300000102dee1200000181004022cfe4000008081000023dcac4007000804000201ef000000008040000292614001000804000205ee0) else (if block < 29 then 0x500480080000022ccf1500080080000002fcf1000080081000023ccfc0000000a0000012deac0004000880100b25ee10000000880100827ee50000000a1000023deac2010001080000265ce1 else 0x10008000002356c8400200090000021d6f9000200080000032c6fd600000080000424ce71200200080000122d6f1000000081000421ce7d480000090000023dec8000080080080003ccfc))))) else (if block < 45 then (if block < 37 then (if block < 33 then (if block < 31 then 0x80080002ceec6004000800000224ee16000000800000027ee1000000081000023ceec000000081000023de2c200000100000022f6e1600400100000022ce61000000080080023d6ac else (if block < 32 then 0x800000234cfc4001000800000215ef8000000080080002cefc6004000800000204ef16000000800000027ef1000000080000021cefc40000008000002206f84001000800000215ee8 else 0x8080002294f84000000c000002306f840000008000082304fc00000058000002296f84000000800000215cf82000000800000034ce42000000800000225cf46000000800000025ce0)) else (if block < 35 then (if block < 34 then 0x40000008000000006f84000000800000204ef8400000080000001545840000008000002206f840000008000002204f8400000180000022487c0000000804000005ef548000018000002242fc else 0x8800000a317f04000000800000204cf84001000800000215ee84000000804000201ce8400000080080002cefc4004000800000024ef94000000800000027ef9400000081000003cef8) else (if block < 36 then 0x8800000235cf00001008800000215ee2000000880000080c6f1020000080080083cef00204000800000805ef10200000800000827ef1020000080000021eee0000000880000022cce1 else 0x1000080040083deb00014000800400805ef1000000080040082fef1000000081040001feb00010000800000607ea10000000800000e397f000000088000008156f00000009800000224ce4))) else (if block < 41 then (if block < 39 then (if block < 38 then 0x80800023ccc800000008080002216fc0000000800000c1def00000001800008625ce40000000000000224ca00000000800000635cf40001000800000615ee60000000800000c2deb1 else 0x808080234ce60000001808000234ce200000008080002216fc0100000800020235ec8010000080080002cefc1004000808000225ce51000000808000027ef5010000080000023ccec) else (if block < 40 then 0x100080010001def8000000080010002c2fc0000000a0000022d2f80000000800000224cfc00000008080000256fd000000080800022cce80000020800400235ce60000001808000235cc2 else 0x1000800000235ed8000000080082421dee8000000080000002cef8001400080000080de71000000080080082fef10000000800000014638000000080810002ccfc0000000800100225cf8)) else (if block < 43 then (if block < 42 then 0x810000a296f800010008000002156f80004000000000815ef100000000000008376f100000008000002217f80000000800000225a780000000800000827ef10004000800000805e71 else 0x8100008256f00000008800000815ef0000000080000080cef80001000800000a1d6f80000000800000824638000000081100080def1000001080000082d6f1000000080400080cef0) else (if block < 44 then 0x408088000022dce1000008088000002fee100000808000002287fc000008080000023cfec0000000810000a056fc0000000808000825efc000000081000080def00000000810000c3def0 else 0x1004800000205eea000000480000020ceea00000048000002214fe000000081000080cef80000000800000024cec000000080000082dfe8000108080000021dfe8000008080080002cfec)))) else (if block < 52 then (if block < 48 then (if block < 46 then 0x1400815ef10000010000400835ef10000000001000c3cef0000000080040021cee120000008000006316f000000008100008046f80000000800000204c8a0000004800000225cfe else (if block < 47 then 0x801000415ef00000001808400234ce40000000800000235ce00000000000000224ce02000000800000635cf00001001800000615ee00000000801c0003cef00000000000000e1cee1 else 0x50040008000002a4ce150000008000000a7cf11000000c00000205ee00000001c1000023ccf56000000c000002304f00000000808000234ce40000000800000615ee10000001800000634ce4)) else (if block < 50 then (if block < 49 then 0xc1000083dcf00000001808200235ce00000001800600225ce60000001800280225ce20000001c00000225ce26000000c00000234cf04001000800000295ee02000000c0080003ccf4 else 0x4001001800010215ee060000008000102206f140000018800002206f16000000c00000004ce04000000c00000034cf54000000c00000014ef00000001c00400235ce00000001c00000215ce0) else (if block < 51 then 0x40050008000002156f1000000080180003c6f14000000800000004ef14000000000000025670000400080000001cef14000001c00010234ce01000001808010225ee44000001800010224ce0 else 0x81000001de304000001800000224a7040000018000002206f0000000081000001cef0000000080080003c6f040010008000002156f0000000080100001c6f1000400080000081cef0))) else (if block < 56 then (if block < 54 then (if block < 53 then 0x4000000800024217ee1001001080000003cef14000000000000004670000000080000002def1000000081000001ee714000001800001220e714001000800000235ec0000000080080003deb0 else 0x800000016ef10000010800000415ef1000001081000001cef1000000080c000227ce50010000800000c17ef00000000800000816e700000008800000817ef04000000800000206ef1) else (if block < 55 then 0x5001001800040015ef01000001a0084002cef06004002800000224ce160000008000400242f16000002800000027ef10000001a1004001cef14000000800000216cf14000000c00000236cf1 else 0x60000008000082306f04000000820020235ec05000000800008224cc060000008000082306f04000000800000006ef16000000c00000204cf04000001800040006ef1000800181004080cef1)) else (if block < 58 then (if block < 57 then 0x20001000000083def1020000081000001deb120000088000002396f00000000808000235cc40000001c00000215cf04000000000000204cc00000021800008235cc04000000800008224cc2 else 0x224ca00000000800000235ce02000008800000239cf42001008800000215ee4021000080100003deb00210000001000815ef10000008000000a35ca0000000800000081d6b1) else (if block < 59 then 0x4000000800000006ef1000000081000080cef80000009800000215ce40010018800000015ef10000001c00080235ce40000000000000224ca0000000881100001def00000021800080235ce4 else 0x8800000235ce0))))))
private def f6Cuts (i : Nat) : Nat := readPacked f6CutsBlocks 19 i
private def f6MovesBlocks (block : Nat) : Nat × Nat :=
  (if block < 30 then (if block < 15 then (if block < 7 then (if block < 3 then (if block < 1 then (0x56c4ac40c35c2b42041500b0000, 0x34a925d94971233138111ed144891e9127591f2132311e493b8903811dd143a11dc900e129311dd901112fd102b11dc11f5902091de100b122691db900c900a900013de11d693e611d612aa91d712b411d5920491d7920a11d511e41024d01f9349925c94959231138010d55430b0d4d27490d5d2f730d4538030d5243090d4a274b0d5a2f710d421b731b7122310bb43dc110f1416910e12a7910f92dd110d11c4311011d2b10bb1c4111031d2910b9349125b94951230937f90d2d44810d2527390d3532290d1d3bf903910cf242f90cea010229510cfa010a2f6902a90ce21fb11b6922210b8c3da910593fb910492aa110712dc91031203910692131107b1c2910931d2110393489031125b149412301001937e91a4342eb0cad27311ad32f5b0ca537eb1a4142e90caa27331ad12f590ca21b631b6122110b643d210f313ef90f492a290f412bb90f391c5b0f511cdb0f231c590f531cd90f21348125a9493922f937e11ec944790c9d27291f1932210c953bf103891a3942d90c7a00da29491ac900f92f5102a10c721fa91b5922010b3c3d190ed13e490f012a810ef12bd10ee120410ef920e90f0b1c110f1b1cd10ed9347125a1493122f137d91a3342d3196b27211ac32f4318cb37db1a3142d1196927231ac12f4118c91b53009b1b51009921f109ec0086008400043dd90e593e890e512a890e612b490e491bfb0e391c8b0e431bf90e3b1c890e4134692599492122e13b910a82411a0a7a29390a8a2d7a0a723c790ac142510ab129a90ad12e890aa11fdc0a910aea0a9a3b920a8141190a79293a0a892d790a711fe41fe30b190a690a921fdb0ae90a99344106e93ee907293779079d42b3078d072107d607bb077d377b079a42b1078a072307d407b9077a07ad07aa07e407c43ce9033c0701410106f9002907ec070900310771005c06f107de0711071b06e307dc0713071906e1) else (if block < 2 then (0x3c43903743282881e81480a8000, 0x40d94071055905210543051b05410519380c14b901f10539052948d948c14581457903b90489047948d148a134a1232901f104a104790475046d048504990472046a0482049b047104690481049c4631482d47b1467146614825473146414669463949f94629469147dc46c245da467945f2468245d2464945fa465245ca469247db46c145d9467a45f1468145d1464a45f9465145c947e447e3460945c142753939402139d939b9398949b9397939b13aa2474939713c393a7243493a6239d143fc3ae13a5a39993a7a3ab23a523d99394141f139313aba3c5b3a2939513aaa394939a1392944043c6339593921358935613fb135c13881366d433b365d35b936d636b336553883366a4339365a35bb36d436b13652367d367a36e436c43d91356941c9355936fc35513619357136de35793583354b36dc357b35813549336130b14a91309934d130a949993091284d314232b930e93c31315a4331315230f9316a32f12ebc30d931623192314a3d79304941a9304131a23051310128ab317a305930f130392ec428b33071303134b125e1498124d9331923cd44b124f9252123d50045325924f100593c19248a419a2482298924922e0a247a2501249a250a24343c1a248941992481298a24912e0924792502249925092433243c243b24b12469) else (0x2642141b017c1400f408801c000, 0x3b710ac943890ab929210ad92fb10aa921731fe321f521b5013d21741fe4217421730b120b1100b13c810a320a3a2e811f941f740a420a210b020ae13c820a310a392e820a220a410ae20b010a420a410a9a0a9900a11f931f733519062108cb313908c9313b2d712d1130042c51029908e108d93511061908c3313108c131333cf108d12d692d092754141901f108e908d948f948893449047925d1232901f106ad06850815082906aa06820812082b06a906810811082c34090471063307f9063107fb065140e90621066907690759004106d3064306d1064106993f990749074106b6067b06b406790689064933f10469062b07f1062907f33ce10639061906610761075105c106813ee13ea106190681072906f1003906be067306bc067106a1064940e1407943dc3f3103a105310529))) else (if block < 5 then (if block < 4 then (0x3142b82741ec1b01540d4034000, 0x33c906513db905913f610f712db12cf9415140692a7109212c090ff11c530fdb1c510fd90f710ff110f910f101b133c106493db10e812d912cf10ff13f012a3108d91c6b0fd31c690fd11621141901f133b906413ba90cc20cc92ef91f690cba3c8a0e792f222ce91ff20e230d910fb90d0a1d09011a0fd93e512a9b09a12b090fd11c7b0fc91c210d790fb90fd1107110390199413940612a690eb91c4b0ea31c490ea13d2905290f712bc1158114b901f133b106393d09052109610e812bb12b7905c90eb93ef13ea92a1908d11c630e9b1c610e990e810eb90f490f3901713ba10c610cc12ee91f610c5a3bd205190e792e4a1ffa0e1b0dc90e890c8a1cb900ea06010ea13e413e112a930e991c730e911c090d710e890ea10f010ed9016137890c5b0cbb31d1378b0c590cb931d30a1b0a1909e509e200793ca20e1b0e232e3a1f920d6b0e010e2b0c52208300d23ca50e190e212e3d0e030e290c55208100d51f950d690e2b0e290e430e41013938c9200e202631b10a511f8c21792161214621390241119d0d83) else (0x3242a02381d81801180b8050000, 0x3bd10eaa0fe22f211f910e323bd20ea90fe12f221f920e31119a11991db21db102013cad12d13e5912a929cd12f12b39128917c513111865126916d4119a16d3119937990b210b6931e11f890e2a1f8a0e293cb512c93e0912a129d509b9006d12e92b012ae9028912811865209116fc11c216fb11c133e106791f810e221f820e213ccd12c13e0112992b392b1917cd0c2901e512e91825206902191261172411da172311d93bc90ea20fda2f193bca0ea10fd92f1a3e593e2129ed12c12ae1127917d512c918151259174c11f2174b11f11f790e1a1f7a0e193cad060929f509d1007512992ad92ac10281127117dd0c3901ed12a11805205102111251177c1202177b120133d906713bc10e9a0fd22f113bc20e990fd12f123cd512793df9127129cd09a917e5128117f5124917a4121a17a3121937910e950fcd31d937930e920fca31db37940e910fc931dc3de912593df112512ab112612ab9124917c5122d17c2122a17c112293bb10d720d7a2f011f710d6a3c4a0e890fb92ed21fca0e2b1db21da902010bcc0d8116d3133901f1)) else (if block < 6 then (0x3112ca2732031a31470f709b000, 0xa311e8420090e8b38d60579290e14512b71138919bd20d917841479196212a115ab0fa1f7141312a110e811c030e7b1c010e793b0c05992bc92b91178e14511945129b178c14531942129915d10fa91f991e563d110ec910012d9920010e7311a11df13b4e13c93f2113a1275412f12b391419179e13f11925129316d413e31912133915eb0fc133f106893d090ec108e10ff92d912d093b5413b93f091391275408e117a613e11915128b17a413e31912128916210ff937a10b290b7131e93b5e13b13e99138927d60911191520c917ac0dd101d413d918c21c91022b1281164b1089019b33e906813d010eb90ff12d893f093eb928d4092917b613b118a5127b17b413b318a21279167110a13b5405d12904096917be0deb01de1389188520a90221127317bc0de901dc138b188220ab02231271169910c901b1a2b0a290c4e0c4c00cc3cf90f6941290eb12a090fe92d810e691bfb11111deb0e431bf911131de90e413c9413613e91135129bc13712b51134116d613111865133b16d413131862133916a91109) else (0x37f3272b725f1f318f0ff067000, 0x3d390fb110292dc13b54158141891391275415212c391419173615b91a9d12e3173415bb1a9a12e114590fa91fa11ede3d310f9110212db920190f9b11b11e093cad1581418912a928ce15312c4113c1174615591a8d12db16d4154b1a7a133914830fa33d29053940790f7910192db14189407928d415212c3913b9174e15491a7d12d3174c154b1a7a12d114b90f7937a91a2d0b7931f140093fe928de0951006615192c012be9029113b11a7d211117540d9901c415411a221ce1023b12c914e30f630163340106993fa13f792c392c21175e0db301ce15191a0520f1023112c3175c0db101cc151b1a0220f3023312c115090f59017133f906913d210f8941490f492a2910112da90f391c1b11211e030f2b1c1911231e010f29380c13b93f0914b9275414592bc91419176614f119dd12bb176414f319da12b915210f593bd919720cd12f293d190f8141410f012a2110092da10ee92011111921810f131c1111a91df90ed9380c12d13e5914b928fe14692bd913991776149119cd12b316d4148319ba1339154b0f615310f79413940712a190ec11c0b0eab1c090ea9380c0531290414592bc91391177e148119bd12ab177c148319ba12a915810f79)))) else (if block < 11 then (if block < 9 then (if block < 8 then (0x37e2fe2962471bf14f0b7047000, 0x3be91b7a1b822f390a521fcc3d51113911412dd90bd611cb11d31e2138c615514029148927be15f12cb913e917c516d11e3b126916d416a91bb21339131311c337b11c0d1c2531f90a491f940bce0bc92161119b38d615494009148127d615e92cb113e11e3b216116fc16a91bb21311133b119ba430a411f561f54020c3a3c15413fd11479286415e12c7913d91bb521491bb2214b1381110901393d4910f1416910e92a4910f92dd110d91c3b11311e1b10c31c3911331e1910c13b0c15814189145928d416212df113b9170616811b4d130b170416831b4a1309139110c9341106a910b141612a4110a91c33109b1c311099380c15213fa114b9290416212df11391170e16591b3d1303170c165b1b3a130113b910a13be11ada1ae22f313d411061415910512a3910712dc9104120291129218910831c2911b91e1110393afe15293fc1146129cd16212df11289171e15f91b2d12fb16d415eb1b1a133913e3108b340906a1101941512a3108e92d110ff91c230fe31c210fe13b0c15213fa114592df12d11172615e91b1d12f3172415eb1b1a12f114190ff9a391f0c20210fbb3b1e15193f5914512cb12c911b1d2121172c15e11aba12e914430fc3) else (0x3c735f2ff2671df15f0f0078000, 0x376618994239187926d516212df118d116ce18b91e7b134d15ec16d31e3914421909449c276c190121a61e7520d41caa20cc13e4342906c108812d1a3b4518894231186926d50871179518a91e6d1345162213e31912141a08822d1913e416211911141937741809422117f9271418192e4117e916ad16d109f91e3b13851c8d013d16aa16d309fb1e3913821c8a013a1859449427641851209e09f91c850c5300d3209c09fb1c820c5100d12094131437c91c751c7d321137cb1c721c7a3213124141812a6112390c2612330c24123138941579404114b1279416192cd9141116fe16d11e3b131316fc16d31e39131112691229342106b937c11c651c6d3209119141792a5911890c1612230bc4118138b61571403914a927d616212df113e1172616d11e3b12f316dc16cb1bf21331128b121bafa1ffc3d61117111792de90c06120b12131e3138d615814189148127ae16112cc91409174e16d11e3b12d316e416c31be2132912ab120337b91c4d1c553201116941712a5111610bf611fb0bbc1159380c1549400914b927b616092cc11401177e16d11e3b12ab16ec16bb1bd2132112d311f3341906b10af21ff43d59114911512de10be611e311eb1e2938be1569403114a1275415e92cb1141917a616d11e3b128b16f416b31bc2131912f311db)) else (if block < 10 then (0x3d23562ce23e1ca162103073000, 0x37361a114261195126de1aa92e9918b116d61b890ae900a12261133b1feb131416d31e3916fa382c1b991ba1324c1ba90ae1224c1feb21541d3a214c16aa37d121cd447121c5271921d5321921bd21e50a9a216a1fdc373d1a094259194926e51aa12e9118a922612251133c16a91bb216d221e60a9921691fdb16aa133b1bb116d1375e19f14249193127541ae92fc9141916b61ab10a0900911f4b137d1f45013513e416d30ba31e39164a1d22019a38241b011b0932441b112244212c0ba31d1a0d090119212415ec343106c908892d223af519e9424119292fc92fa917151aa11f3d1375141a15eb1b1a1622088a2d210b940b930d020d01011115ec14191b191621380c1a49439914b9270619f92e79189116be1a191f03136d148416d31e3915aa1a7144a427741a6921ae1efd211c1cfa2114154c41903f10509408a4399437128c519e92e711889173d1a091ef5136514ba154b1a7a1582050a4089154c14b91a791581372d158141891979270e19392e59187116c619590a0100891ebb135d1eb5012d154c16d30b531e3914e21cd20162381c19a119a9323c19b1223c20e40b531cca0c8900e920dc148441103e905014082372d04f128f519292e511869176d19491ead13551582148319ba14ba050240810b440b430c820c8100e11484158119b914b9) else (0x2b827421c1d816c108098048000, 0x37111ee945691ea126b11f3132f91e6122511b8900a122531b8b00a322541b8c00a437191ee145511e9926b91f2932e11e5921e91b51009921eb1b53009b21eb21e90b0e0b0c00ac0b1c21b100a437690b410b9132d121710a4221ea0a2a009a21790bc91e3b16d101f11db31dab02033a311e811f0931110e320d6c3d691f611f692e0120310a1b1fc11f5102091fe90a133c9d1f791f812e351f8909fd09f51fd10a4b1f71372d1a494399197926d51ae92fc918d116ad1b890b1900a12261138521f5013d216316d3216416d4216421631db21db102013b790c810d012fb91f510b110c490b0900813c0a1d9141911d8929721d992df91d811fba1da12191215b1daa119a219b1d41024321631da9343906d10b7c42a127cb0b741b830b6c0fe10d793b041c0131fc2d290af41f8520230ba40b9c1d011a29429927c30b2c1b7b0b240ea90d7137b405411c012ff40afc1f7d200b0b540b4c1cb1))) else (if block < 13 then (if block < 12 then (0x4543e83652c522a17e0e7064000, 0x479947792375080d003d38412585258d326126a9265525112574167c01ac2693255a027313b225122573167b01ab26942559027413b14990829490948b1076d080134b1049925e1082923dd231501b507fa07f224c924d224a2025a24e924e20269247207f907f124ca24d124a1025924ea24e1026a24713314158141892391251c162107592df123710771003922b11686244b13ad22b31684244913aa383c23c944b423c1278423d107590041325c23b9075124c4228424ae23e124be242d24ac23e324bc242a49148a93314045925d114592bc92329040503fd22a1168e242513a5040203fa22a3168c242213a20549238944ac4091277c07392381073122842389158124fc23e9026414b92456241524542412344108214901072934a113b93f092329251c0809084107a52edb078522911696240d139d084307a22ed9078222931694240a139a3834236108f123690709003132542d4102fc06f122842369162124f423e902641419489081948f948a134a1048925d1081906a5068d22812315169d01b524d923ed0261139506a2068a22832312169a01b224db23ea0263139206a1068922842311169901b124dc23e902641391481081148f148993499048125c908110635062d227922eb0d65012324d1244302590d3d0632062a227b22e90d62012124d32441025b0d3a0669065924dc23d90264352504c1260d08390625061d24c123ed0261227122cc16a401bc245b22ba0253138a227222cb16a301bb245c22b902541389) else (0x3432c723f1c717710f0a8050000, 0x333e254147c122a1141d15e92cb1275138512ead2eb5327132d92fcb26e91604289213f2287a301426d22ea5133b30fc285902dc16d1311e312e28112ea534590849350e252947b9228913e60916090d0905275117a62df5128b08932ee126db1644287213ea386c27c1089c27c9328c2d59030426d227c9162130ec285902dc14193525251947992281141d08e538492a1d2a3508ed326908e532692df526d12954164c019c30db285a02db13e226d22953164b019b30dc285902dc13e1363425114761227118d4087430b9285d02d930bb285a02db26b126c9165101a1302426f902cc13d9380c26214a4914b9228416212df126092551165e268b13d52553165c268913d2264944bc278c264126ac251c26a6268526a426824a948c94a494a31232915212c3925d1042d042525411666267d13cd042a042225431664267a13ca05514099251c14b926511581345108313b5425d1496913912284083c2531166e266d13c52533166c266a13c208f92d49251c162126511419344904a148c10819496948c12329081925191675265513bd251b1672265213ba251c1671265113b9)) else (if block < 14 then (0x3ca3522fe2aa1fb19312b088000, 0x337525f14a1923492b3149892b1912f12799161d2e4514252e2d2e25275315ec2df214422b2a2b222e352e3e275415eb2df114412b292b212e362e3d258948790ff908d92a031ae3010b31890b762a011ae10109318b0b743b142a11326c2d71300c2c6102c4258148710ec108d129fb1adb010331810b2e29f91ad9010131830b2c384c05592a112ffc2fec2b5902bc8b9491934ec2579481922d1128c09ac38712a952a9d09953291098d27512aa6164e019e32912df513e538732a922a9a09923293098a27532aa4164c019c32932df213e208b108a9271429c11629018931c429e102f414113621256947f922c10ce208c226c129410bae00c130d1307902d10d153c2129fa2a0208ca2f7908c22f792f6902a930de299902de34610869352525d1496922811395096d09850975275116752df513bd08a32d62270b1634291a140a08a42d61270c163329191409861491134a125194799232913bd092d38612a6d2a7509453281093527512a7d169d01b532812df51395085a0852270329b4163c0194310b28ea02e3140208590851270429b3163b0193310c28e902e414013336254947c922a913e616212df127d1280916d62fcb133b26f315fc28b913fa387c284144d4283930c4284932bc283130bc26d2316e285131762ebd306c29a33084289a) else (0x2e427c2401ec1b01740fc094000, 0x331426214a4923912d111621280915ee2fcb1445280b15ec2fc914422db144e4326c2754326c2d112d912d0931fe2f2531fc2f22339923892cf9101944e440a132ac2b6102bc32842d8932062f1d32042f1a3391238134c92d392cf10ff92d512f932d532f912d8943cc32b42c5902c4326c2d69320e2f15320c2f12338107392cf941a12d7108e92d2b2ceb2d292ce92df1162101f12d092cf1337907313d712ce12d6908e12d012d332d032d312e192c4902992d112cf1332e26194a21237934c12ca12c9115e9280916252fcb141d2ca932a1280315f42e9a143a2cd32f892e823114275412f32df117212c992c8931b62ed534a126214a4923292c3149912c21152127f1160e2e7d14352e6d2e6527f3160c2e7a14322e6a2e62275414592df115d12c292c19331425d14969239134b92ba12b91145927e116162e5d142d2ba92f8327e316142e5a142a2bab2f812bc144cc2ffc275415212df12bb9150901712ffc2b992bb12b892ff62e4d2ff42e4a))))) else (if block < 22 then (if block < 18 then (if block < 16 then (0x30a29f2581f81a413c0d806c000, 0x6a1047133c941b1338133d1361135e1343b33bb343933b905b934013fa93f893381340135c135710321341e33e3341c33e133f133c168904693d8933b134e1337935d933a933e93f1135393529342633db342433d9340933c12395045d47114701339d44e937093605332133853395337d330115dc335a1452330a336c330215db335914513309336b332127792d752a35326147a12df5275101f12d952d6d2f7c2f3402ac327931ea2f7b2f3302ab327a31e9330924512d2d1c250a3a1f9c32c9311932d12f0b31f1401132ba316902da32d131e9328a31c90302329931e92f3c31e12f232f03362930a148013089299e2956019e314a3132385b3182318a313a327b3132327b319230c930d1306102d1319a30e102ea28a333052671045100114a892419044900092fa91ae92fd92889027915e532f932ed144d014532db280b32dc280c32d432d32fba2fb902b1336924112cea0fe21f091e513c2a2ee92ea12ef12fe22fb902b12ef92f992e0231d32f193e7b32c52ec932952f11321531db31fb2f01) else (if block < 17 then (0x3372cf26b20f1830fb09b033000, 0x14bd05353311260d470122813d2d053d450905354509418d38493d0d372915ac3a1a148237b23bd4372a15ab3a19148137b13bd31c0d0545330946f91fa40a3237693bbb3a2139f1058937a940193ff9376937a939d939510359386a37a13bec37993bd33bb3197c04f43301265c46d1227144313a1d44333a1a376d376a3b7e3b7c03843711372115b101814414375103b414792284158141893521361935a9032127544a4935d9141936093351030915be36bb36ad1475014d360b3353030b15bc36b936aa1472014a388c35f1370c331435f935e1370435d9232915213fa134a135c1359949b135894a514a49334115c636a5146d35a13675368d364d334315c436a2146a35a33672368a364a331414193601162136f4357135b13551228404c404b904b134a1290449691391333115ce36451465333315cc36421462056140a933141581360114b93519351123290489344904a149a9048949a94969331115d53605145d340d33f5331315d23602145a340a33f2331415d136011459340933f1819047949a948d945a1459103c1341533ed341233ea341133e9) else (0x38731f2b425c1d815c0d406c000, 0x12ac060c337125ec481122d105fd05f5380915ae418d148505fa05f2380b15ac418a1482377415893cc114b13c993ca33c9b3ca1eaa051a336947f11ed91e813da13ba13c413b7903813c713b993ba93c293d6a378b3bc93e8338e33c5138753bc137cd379337b33bb1139505d504e904e134a1260d4969228105ed05e5380915d5418d145d376315943b6a14aa376415933b6914a9145d059d04d948e1331125d1470123293dbd05b5452105a538093dc5169d01b54521418d13953b113db5375b159c3b2a14a23b023c8c375c159b3b2914a13b013c8b14861581418938d133492536475122993a293961035916d6439b3c73133b374b155c3ae9149a443c3a014434372a3a09442c3a1139f144563c7344243ada14bd1549400938093341253e4741229139d94285451942754549439b3991428d39a9426d374115643ad2149242953a823a9243ec372a133b3a1916d1444e395139693c5b1486057e33292606473922890575056d3809177e418d12ab373315a43a4a148a051440c1372a15813a1914b938c93c4b3c843a322a1d055d332137814721470904d1384147a94791332138414671464103d13d0d3cf53c243be40394385937a23c233be30393385a37a1))) else (if block < 20 then (if block < 19 then (0x32e2f22be24a1de13608604b000, 0x40b9405140d142ad40d342aa40e10539406940a14189158101f14071406140b1404940c9405b40cb405940d9053142113f2903a1407940613fe915493541252e4a2123594021396103591585439b429d14bd401940014531429d42a5401139131554426214da380c12d3418917493ff13fe13f7915213fb135a9032125d14a493f9923293fa93f9149c13f993901156e424d14d53903156c424a14d2380c13b9418916713f813f713eb913b93f1134a1251c49693ee9237100393f113ed93ee13ed13f1938f103491576423d422d14cd015d3f1b38f3034b1574423a422a14ca015a43d4380c152141893ef91509017143d43ec93ef13ec13f0143cc3e2112d13e6934f90319257d4a193e39234100213e7138a10341157d4225421d14c501553e83380b154c418a3e4a14e201623e833e323e423e2a3e523e7b3e84380c154b41893e4914e101613e843e313e413e293e513e7cf79052933994861450c40e143e43f4103ac38643d0137be3bcd37bc3bcaec105213d893ce13d81339148593cd93d0143d43b3c3dc9037c384c3cf137c63bc537c43bc2) else (0x3883282b023c1c81400d8078000, 0x43711a4943b13699033125154a89438123f9005143c13ac9037115454569456514ed016d454b3963035b454c3964035c42a91a3943413681032925614a7142b923f1004943513a8903691ec1455942c10b5e00b943613bf10389436142a94122405a42c9432941f44279035c40d1394142dd427d016541f939c903613a9a4a5941d93981035142093c69039943f443b943523a6a036a45443d99454440d141e140c941e9435a40b9356941013591003941f939c1036136ce43ab43453665032d41fb39c3036336cc43a943423662032a45143d91451440b941b940b144fc41c14079158141c935a90321251c4a4941012371003941f139610359154e439b42dd14e5016541f33963035b154c439942da14e20162450c380c450c407941394071415144e44069101941c1258940f92369003141b140e941e90b7e42cd0cd500fd41eb0b7c42ca0cd200fa452c3dd1037c4524413144e441a140610f7941b9258140f12361002941e11a2b4123197300db41e31a294121197100d9453c3f3903ac450c40d9413144cc4051070141c93591032141d93919035107ce437b42bd0795004d41db391b035307cc437942ba0792004a45043ce9033c4504405140f1404940f9446c)) else (if block < 21 then (0x3402d029c2501dc1580d0070000, 0x4889081949d1458903c149a948d149e9069d48ed0695001d48f5490949eb069a48ea0692001a48f2490b49ec069948e90691001948f1490c48d904a1496925d101f148a1488949e148bd49e348ba49e448b948d1048949c9457103b948c1488949d94895489d48b149db4892489a48b349dc4891489948b44779251934a113bd496928d14781477147b1461903d115854a4d487514bd47a9478948854875487d47a145bb152c47ca150245bc152b47c9150125d1145d49693b0947113311471946e94731461903d116254a4d485d141d48654729470946f1486d485d45b31534475214fa46fa47f445b41533475114f946f947f3251914bd479938093311141d470127514a994a4d467148454689482d4641484d4659482545a9153c46ba14f248554602462247d445aa153b46b914f148564601462147d340e53d2d418d380901f1413d40dd4511384145013831033944e94729454137aa43643bdc038c454237a943633bdb038b40a52db544e9326144b13259026144e9446144a9445944f1326144d9325102f941a54155435b31f2432c2f2c02a4435c31f1432b2f2b02a3) else (0x26c24422c2141b41480f0070000, 0x1d6106093e1909d92ac90c412059120a120912d11d5909a92b111222122112f11d51122d20891232123113114a3126214a5135a903214a6946a103d9151e4a8b4a851515017d4a6b46a303db151c4a894a821512017a4a9c461c03d449454835017549e146394a0146694a0149e149e949d94a1147e903e145ea4a6249f245e203ca4a1247ea03e245e94a6149f145e103c948d93449496934a101f148f948d14a01340549a533fd03154a03340249a233fa03124a04340149a133f9031148c125d149a934a149a948c148f948a149f9461903d115254a4d4945150d017549fb461b03d315224a4a4942150a017249fc461c03d415214a4949411509017148b925b149a13489031149a148b948e9489149f1461103c919e34a7b492b0cb500f349f3461303cb19e14a7949290cb200f149fc483103d4)))) else (if block < 26 then (if block < 24 then (if block < 23 then (0x1050ee0cb0a308b058038018000, 0x5d93eb90ff1093110a913915d13eb109710df320b10df120b310d913b91d8112221ca90fe1098b2b2113e312f114411289121a1ca10fd1098b118b13e39e10d6b21590d69215b12321c8112351c8313131311138112691d790c19209109c12af111ca11c912691d7109b12b190c31207111e211e112891d6906113e2111fa11f912a9) else (0xfa0e20cf0b808d06a03f01b000, 0x11f21cf10ea13e31116b154bbf920d9056b0f9312ab9792b910f7105a10fb1139152108d12ce109712b8905e13ec1145913b9150913919692b8105e10dfb20b90df920bb10e914595190d711d89120a1cc905f33e29148312d114e112a912021cc105f3099b2ad10e13206111731483c0920c909030dd920c31043128b)) else (if block < 25 then (0x1030d70bb09807506603f028000, 0x2ce90d791d9911e21d1909932b2915eb1289164912f111da1d112b290e0b2079115315ebbe921113ff1094b2bf10da1210b0f8312d39392c213f810dbb20f90db920fb0f8913b95294061407105399312c190ec105e93ec910191521139115d113b99292c110eb93ec910b115211d9111fa1cf90ea905fb3e31154b12a915a912d1) else (0xf90ce0ab09807004d02600f000, 0xa1a1da111ca1d390e310c21209916a9126916f91311a1211c21d310e2909c92af9209911d116a9bd921212c99100312f340692cf905b13f8109412c29145913b9169915215a93f792c290dc321010dc12103101114595a13f710ec109812b99101915211391167114595993f690e812b99102915218d92cf12d0908e9))) else (if block < 28 then (if block < 27 then (0xf50d20bb09c07905603f01b000, 0x90b2c990fe30be1212913e112f317a115e99192c910fbb212911a313e15733ff10bf12119148112d3177915495813fe909592bf921190da91ce911ab148156b3fe10eab0c0120e1154912ab174914815793fd90e8b20e111b315492d0109032c890c1120d115e9128b172113e19112c8120d10de11c9911bb15e9) else (0xd80cc0a508206b04b027018000, 0x1a290ea119828532e6111631a691194190a1574140318e21279c61117319a1117419a214841483197912a9b2b0e9a14ac140b18da1271118b1901118c190213e413e318d1128920340bd121510bd321531313131117c116a9d811da91db10bcb1fc40d89214b215111111311)) else (if block < 29 then (0xea0d30a709006d04e02b020000, 0xbba21aa16ba15531a5a12c91f63113b1b990a311f7b121219b216c2148b199212a1bc221a216ca13eb18f21281cc911531b0911541b0a15ec15eb1ae912f185c2e6a0b7b0fda160c156b1a5212c1cc1114b1b01117c19aa161414a3198a1299b730fd218ea116b1a71116c1a72154c154b1a4912d1) else (0xa508a07b06f06705c05402c000, 0xa220a421f940d8911c21bb21fcda421f8c1b921f952d290d791afa1a621c095410d71199a18fa1c211f741f7311d11ba911d21baa16aa16a91b8913111f6b11431ba10a391f8311ea1b1216b215f31af212e9)))))) else (if block < 45 then (if block < 37 then (if block < 33 then (if block < 31 then (0xa208307705804c03d026017000, 0xa611f161c2110711d09172421231d11174c21131cf1a591e8e1c090f011cb9177c20db1cc117a420cb1ca1c0b121a19121c69dc91c090ea10bfb120219babeb11f21a7a1c49d911c210fd10bdb11da1b1a) else (if block < 32 then (0x9808107205f05003d02a017000, 0x8712fa10aa91e5d1ae91dc1a991bfd1da1184ca891ac51c211d9918faa811a351d91199aa79196d1c091d891a62a7118cd2d311d811afaa6909e91daa1da91d49a991f940b0116fc214b1d31) else (0x1370fc0d009d06905503601f000, 0xcbc1f090e240cbb1f0a0e231f2108b52e2d0b690fcd161d131918451261115a1ef911591efa1ed11245185d157d1321183d1259c5c1e810e1c0c5b1e820e1b1e910b210e9514b513291835125111821e7111811e721e4908ad2e25123d185514151331182d124921dd225121b513851de18792fa90ad91f2d0b9318d10b941dd94f943710ac91ee519791dd14f143690ab91e9d0b431a490b441dc9))) else (if block < 35 then (if block < 34 then (0xe50ca0a208a07204a023017000, 0xa290a2b1dbc21b1110922591b8c16ad16aa2261186121691ded216b1dea219321911fe11b520bce21791dab1db51fd90e421f92215921911b951f910e4220821f920e41208120a117c520912089e041f910e2c0e031f920e2b20490c19122d186521790d831d4bd6c1f520e2b1f711fb9184d) else (0x1300f50da0b309006404801c000, 0xbb12469064210c22429064110c1242a23310679067122d5130923511271b1916ad2251225d216b216c2269a491fbc21e111111bb616a9226113111e24224ba410a431f5c21d9110922612249224b21f11f2421d10fe91bbc15e11f4c13711e2e22411e2c22431ed421c90f691bcc15411f0413611e9421c10eb11bdc14791ebc13511e3622391e34223b1e4c21b90e691bec13d91e7c1341)) else (if block < 36 then (0x19515111e0ef0cc0a5072037000, 0x223524b103f103e906c906c122751b412449186922e122f51e1a24bb1e1924bc23316d51c3d24a91b722439113123e1084e2ca1228e168123a91389d6324a10d6124a30669066122d923d910c906a1068123e94710d5b24910d592493064910f923d123a1d5324890d51248b065110f123c9069906812399d4b24810d492483063910e923c1086c2ba122841459239113914690d4324790d41247b06492d3910d923b904e43ed1228413b923711391d3b24710d39247310c923b104e4086c2284232623392324233b2311) else (0x1070f80d80cc0a9092066037000, 0x6a125890ff1262910b1264908642c31251c1521262113b925810eb9261168910a9264104ec3ed9251c1391260913b968110a126393ed90864251c109a26811099268225d908bd2b31257d130125f912796a107291699244524e1244224e30769076124c423d923b14b50835139522dd24c124d9227a24cb231c2463227924cc231b2464)))) else (if block < 41 then (if block < 39 then (if block < 38 then (0xf90cd0a109507104a02700f000, 0x31e90d1128a110892829089a26d22769296c297b2953108228991081289a2759271112f927a112812a652761167126ac26394781082513bd259526a925c4269b25c3269c479488948a104a125cd25e125ca25e325c925e4419041125151b3126891889259925a525d91c3526a1252e1659263113b16a9259110a12651) else (0x15e11b0e40b808c07905202b000, 0x4b54771068d2519139528d122812a4d2781230c3093274a298b230b30942749298c4c14769061d08fd2519278122c4308b2964298322c3308c2963298426b11b2128b918a927192a0d218c3083218b3084275931f91fb428b111bb2851089a2ca926d215e9280913e1d31305b107328492819d29304b106328412702152b27f913b12a562771d2130431053283908a22ba9270a146327e91389d19303b2d511043283126d2128b27d113e12a5e2769)) else (if block < 40 then (0x12b1030e80cd0a508d066037000, 0x202e3069112929a108952cd326dd15f9282313d9ba930612f3129292999108b285bb8a30312f2110392eba297127db222d3019087908712fc9292126bd317331742931164b307c30e330bc299b282988413e230c1292c30bb30db26c330cc2741302c4bd4781228113bd290125192a45278925bc30ab25bb30ac4c9477908f5228132612789256c30a3295c2993256b30a4295b2994) else (0x1000e80d40b909e083064034000, 0x31c91c253169091909112cb11c2d31691b6a2ec12c71cfb31610cf931632d7108d92c69cf331590cf1315b2db12be12a19ceb31510ce93153055908d12b69ce331490ce1314b08d92d692d912a3113e513e229c926d12a3e30c12a3c30c32739317c273b317e222630710889088126d51b1a2fc913e3293927251e1131742971))) else (if block < 43 then (if block < 42 then (0xfe0e70cb0b409807104202b000, 0xfba2fb92ce92f022df92c731c2532d1329927d62c912c812ed5f712db12c0928d42c212c112a190f492b7929042b912b812bc1fba2f212b0a0fb92f222b092b4129cd2b192b11b8131b909a2103a2f2109a110392f222aa909b109a92b399612a190eb9097909692bc9cdb31a90cd931ab092110f12db1093909292c392a69) else (0xc20a308004c03802801c00c000, 0x4594a2907392621445c277c2db1325c6a126292f752e092f722e0b2d392dd1325c26d515ec2fc919112d212d192d792f4528131df22d3131fc2df9202632d12d0127de2f252a312d712cf12d9140a12cf92b692a192ce12be12db12d692cf12c69)) else (if block < 44 then (0xcc0ad07a06305303b02300c000, 0x429040128e4151b2e7a13c931f32f1942103f92ea90ec92ee9291414532e5a13a12d642f812dec323bfc12fc12f09280c31eb2f212f91281c31eb2f111445312632d92f2532bc32ce18eb322c30f32d512dcb32bc4614a312391446432642db123a132642d89) else (0x14e12610e0da0b307c050024000, 0x2d2d312911a32f03285e15e92fcb13e12d5e32a131210fc32ef32fcb32a1324130110e7231d230120e7131d1323129dd12e92e45129131e131d9441043915ec2d212e112f4d32db2fc232742fe14310409288121fd26d52fa92fa12fb132e5281332d3281432d42fd115ec15eb2fc92b3932732d9a2f9232742d992f912f99287920062e04286c15e12e9a13f12ee62f892ddc324b2eb110012ef92cb415eb2fc912f12de43243))))) else (if block < 52 then (if block < 48 then (if block < 46 then (0xf30db0b80a108a05603b01c000, 0x33990f7133c935c9340133e9fb135f133b13314139135211459346434b9fa935e933a904dc331434b946933910e8133c134c9353133690e7a33ba336a0e7933b934a9337512e13501129933e133d946104594a4948693381370433248ed2d0d2d752d6d2f6c31952f6b319626ed1aa132f9191932192d853231) else (if block < 47 then (0x1010da0ba0ae08706303f018000, 0x4a9049133142c394a49145934092dc1370434c9475933f533212a15349434d3349334d448d90479459947948d148f93449349d34b1349a34b3349934b433051a9136b91929343134293469347534a933091c05343d332e15b935d11451345e34c1471102935f933c104dc3f913314152135a9145933a10fa933d13601340133f1) else (0xfb0ef0cc0b509d06a03f017000, 0x39e137a93bcbf933a013ba3372a12ab38d114813d663819fa139f93b9b0512372a3819376213c338f9138937a13bc3f9a3ad9378a0f993ada37893811377112d938a912a1379937914c904c14799351504d133212a1d3624362b3623362c15d135c133f134d9347d34db347a370c35e93611495145d471933a5370934e5))) else (if block < 50 then (if block < 49 then (0x1281040cd0c108e06704b024000, 0x33022663475122a138513d152dbb442c3c2b8fd46f1056547893311251946192281055d3cf53bfc3c333bfb3c3446c938413d0583546e9331113953b0922813ce53d4d383938023c1b38013c1c83946e1056533113cdd38393c043c133c033c1437111a813ae9194937d13cfd381154511b33a113bb305124001372a15493961148110233a093bab375a1533390914513d5e3821) else (0xf90d50bd0a607605e03f01b000, 0x201e44213d6c3735155939eb14793d54382b3b810fa33bb93a1b37ab3bd151a3b7a0e893bb13c0938db221d440904f904f143993b71371d4453376b4454376c3b8915ab39d93bd3443439f93a21504148244393b8444333c4437f1441c2281145d3b513311345547193d3d38893d8d54d2281338d471144e938893d85)) else (if block < 51 then (0xca0ba0a609a08b07304f02f000, 0x3769200e3fc93bd53381062141513f513d0940e105293f4952940d941393d293379061905213cf13d713b34148514823ca937293d3644393d34443b3da43335253246db22713d44387b37fb3d7c5090501372d1a7a439914833b9137dd37b31e0944543c09) else (0x13f1070cf0a808505e043018000, 0x33f106f13ea138e90c6b38eb0c693d090f393ea93b543eb93eb13f0134f106d938990b313bd10eda3e123bd20ed93e113e613cad3e213e196023bd10e8a06013bd20e893de1061106093e595c133f1061905c93d090e8105d905d13f095b9338106a1059110f9415105a905993fa13db158937691c0d0581057940093c4d5510549331426514a4922842d49486944e4384c3d713389083c4704378438443d09)))) else (if block < 56 then (if block < 54 then (if block < 53 then (0x1100f40d00a808406003c024000, 0x3579071139511c153c611b5a38de3571070939491acd394b1aca406941a13b343569070139411a3d39431a3a3d2940e140614139355906f939310c7b39330c7940d940613f49355106f139290c73392b0c713d093f514151354906e139210b393c590eda3bd241913fcb39511c0d3ff938d63fe93fd9357106a13f890ff141513f613b0c3f793f69) else (0x1a01701481100d80a807403c000, 0x237136ec4a51359139c9368539cb368244ec415141c144f4239935c1344139b9348539bb348244ec413141b13314251c4a4923e94099409135b12d4139a12f5539a32f5240a141a135a10841363b251247c9229139912a25399b272a448441ab415b44d4359908213fa1251c4a4913b9398925ad398b25aa416144bc359108094a3935a9398123f5398323f2383440f944dc415144b43589072935c9397922fd430d4199397b22fa430a419b40e9416944b43581071939592205372d154c439919b940894081411942d5396b1dfa4191)) else (if block < 55 then (0x12c1040dc0ac08806c03c01c000, 0x367907a93a812016429111193a44154142621491367107a13a791f1e428910093b24151b424a1469366907993a711ece42810f81400c154b439912d1417444a3366107913a690b593bd942790f6143913964365907893a610c9b42710f0139e4364907813a510c9342690ee93b6413b3423a1399417c449b14e539c1391944464549427d3c6b3a8a19833881377939d93d1d3c3b37e2) else (0x1a81741401040d0098068028000, 0x36e107e137451a09456919c14471412d3a9321843a942183448936d907d937b144011fac444911ab3a1e1549439b148140c6453136c907c937a943f11ec444410f63439b4531411644c144a14314431b42db36c107c143e90f1243ea0f1144893cbd12c9422512b141854491154c408941d1410943a94379420142e543b9455d41f3454b4392451c369107b13ac1220d372d4371436943894555396b396c43a1154c154b43993e59433a42b2433942b1434a447e4349447d451b4142451c4141334425434a89240136892eda3ab1322639ac2da1))) else (if block < 58 then (if block < 57 then (0x1631471270f30c70ab08403c000, 0x45d10cab45d30ca948290f4946cc33f145c90ca345cb0ca148210f39475c45c10b6147d10f2a47d20f294971480d12c14a1912b9491d498935254779476946412a1d479147a147fc480347fb4804260d471146e146713d0d4729472153d40753d953ced40e540dd3d9d3bf43d9e3bf336f108f5360525194a4d228140ad4885384944e13aab294c42fc43333aac294b42fb433436e9080d4a4d48854105384144b93a9b2564430443233a9c256343034324) else (0x18415c1200ec0c4090060024000, 0x344948d9488948f9463925b5463b25b2463c25b148d14889459946292305495d4981462b2302495a4983462c2301495949844609221545ad19e94a8919d14921493546231e0246241e01497146011c1d47e11b6248511121469e15194a2114f1340945f91ad545fb1ad248491011470415214a49145948e449c145f11a4545f31a4248410f89479c15214a4913b949144991340145e919e545eb19e248390f594a4949c14991496649794964497b494133f945e10cb345e30cb148310f594a41461c)) else (if block < 59 then (0x15b1230ff0df09f08305c02c000, 0x251c409941c94a514a3946b142f54a594a7546b342f24a5b4a72468c33144a314a2935b146a92f6546ab2f62465c150d483d4a99483547eb461247ec4611251c15214a493f0949b14901468142ed49b9493d468342ea49bb493a468c4149261546713d25467b37ea467c37e94a148a148d948d14669348d466b348a466c3489331415214a492bc948c948a946512f5d46532f5a465c2da9353546412a2d464b27324954499b464c27314953499c) else (0x38000, 0x152148c949b14a09494d4a614a7d4a0b494a4a634a7a49fc4a9c4a41)))))))
private def f6Moves (i : Nat) : Nat := readVariable f6MovesBlocks 3 i
def level6 : IndexedLayer := ⟨473, fun i => unpackKey wordDictionary 8 (f6Key i), fun i => readCuts cutDictionary (f6Cuts i), f6Moves⟩

private def f7KeyBlocks (block : Nat) : Nat :=
  (if block < 1 then 0x4cc3972b12711ed1094cc3972712051ed1094cc3972711ed1090d24cc3972711ed1090aa4cc3972711ed1090904cc3972711ed1090654cc3972711ed1090454cc3972711ed10901f else 0x5484cc3972711ed1094e94cc3972711ed1094cc4653972711ed1094cc42e3972711ed1094cc3bf3972711ed1094cc39733c2711ed1094cc3973062711ed109)
private def f7Key (i : Nat) : Nat := readPacked f7KeyBlocks 18 i
private def f7CutsBlocks (block : Nat) : Nat :=
  (if block < 1 then 0x8800000a35ff24000000800000224ef84001000800000215ef8000000080080002cefc4004000800000a24ef94000000800000827ef9000000081000023cefc40000008000002206f8 else 0x200000880000023def44000000804000226ef16000000c00000234cf02000000800000635ef0000000081000082def80000000808000225efc0000000800000e3dff6)
private def f7Cuts (i : Nat) : Nat := readPacked f7CutsBlocks 19 i
private def f7MovesBlocks (block : Nat) : Nat × Nat :=
  (if block < 1 then (0xa108a576e6334f03c528a157000, 0xba10069095900990e71053905290ba1040900690959030100990c2108dd0d4d08d509b908e500950ab508cd008d090102c108ed02cd01e50035090d02f102ed004108c5014d0c2308da0d4a08d209bb08e200920ab208ca008a090302c308ea02ca01e20032090a02f302ea004308c2014a08f508f208fc08bc0c2408d90d4908d109bc08e100910ab108c90089090402c408e902c901e10031090902f402e9004408c1014908f608f108fb08bb08f408f308f908b9b9909510e6908f90c1108950df9088d09a9089d0b4108850c61042d080902510dd104f90801024109e10325081102610b1903c907f9023108a501ed0819027100b9000908b102b9087d014502b500150c8107e20d4207da0a0107ea0aaa07d208ad07f208720864086b02ab01f30c8207e10d4107d90a0207e90aa907d108ae07f108710863086c02ac01f4086c02ac086b02ab07c9029202910039b9109490e6108f10c09043107650df1075d028509a1076d028d0b3903d907550c79073a0db9073209f907420b09072a0775074900b108a9084402a40cb906a90d3906990a3106b90aa10689084900c600c1086902a906cb0103077106d107f106790cd1044e06a101a10d0904a9069101790a39033606b101c10a710391068101590869029b02a9077901fc06c101e907c1027a0671013106cb013b0103b8903f909390e5908e100910c01071d0db30715099907230b03070d0c03071a0db10712099b07210b01070a074307410899083c0cb1066100f90d3104d106510a29037100a90a9903a1064100f1076b028b06b907eb063b00eb0769028906bb07e9063900e90cd90464065901990d0104a1064901710a9903b903a107830206066901c107bb026d0633012b07810204066b01c307b9026a063101290641016100f1b7909310e5108d90bf907030dab06fd0991071b0afb06f50bfb07010da906fa099307190af906f2073b0739089108340ca9048900810d2904b9061900e10a21066100f90a9103b10611076306a907e30603076106ab07e106010d2904d904b90a41034c062101990a69038906090151078b020e062901a107b3025d05fb01230789020c062b01a307b1025a05f901210619018100e1b7109290e3908d10bf106fb0d9b06eb098907130af306e50bf306f90d9906e9098b07110af106e2073307310889082c0ca10079061900e10d2104c904b10a19036906510a8905e100d9075b0283069907db05d300d307590281069b07d905d100d10ca1043c00790a49035405e901710a61038105d901490793021605f1017907ab024d05cb011b0791021405f3017b07a9024a05c90119061901a900e1b6103f109210e3108c900890be106f30d9306e30981070b0ae306db0be306f10d9106e1098307090ae106d9072b0729088108240c99048106110d1905e100d90a1100a1064100f10a8103a903990753068907d305ab0751068b07d105a90ce1046c05b901510cf9049905b101490a11032c00a1079b021e05c1015907a3023d05a301130799021c05c3015b07a1023a05a10111064101c900f1b5909110e2908b90bd908310de10829097108390b2908210c69047106020d1205d200d209e9063a00ea0a7a03c105aa084102a1067a0862059a00ca0c6a047206010d1105d100d109ea063900e90a7903c205a9084202a206790861059900c906ca010206c9010107c90292029100390ce9047d058101210cf10491057901190a510365058901290a5903790571011108510225059101310859022d0569010906ca01f4010206c901f30101) else (0x8cd77a61f4e43a926e123000, 0xe79053103010e91055104090e9105510e7905310e71053905290ea90559051100610e4d019d0ec505650e450545019500250e990e550ea50e3d0e810e5d0e8d0e350eab055b051300630e4a019a0ec205620e420542019200220e9b0e520ea20e3a0e830e5a0e8a0e320e650e620e6c0e2c0eac055c051400640e4901990ec105610e410541019100210e9c0e510ea10e390e840e590e890e310e660e610e6b0e2b0e640e630e690e29d2904b901a90d7904e1041900510e0402fc0eb905610d5104c102d900010d710d590ea10d490d8904e9045100590dee01a60ddb04fb0da504f5018d001d0d810dad0dcb0d9d0d610db50dc50d950d8b04eb0453005b0dec01a40dd904f90da204f2018a001a0d830daa0dc90d9a0d630db20dc20d920dbd0dba0dfc0de40e14050c043c0e14050c0d2904b90d2104c904b10e0c0d3104d10d6905040d190df60d390d430d130df40d3b0d410d11ca50185007d0c490c290e990c210c4103e90cc5030d0e1905190c1902c10cad048d00850e1105090ca5007d0e11050904dd0c3104410cb50ccd0c9d04850c910bfa0d820bf20c5104290c7401b40c5a045a0bea017a0c8b0c020c3a0be20cbd0c0a04320c840c6c04740c920bf90d810bf10c52042a0c7301b30c5904590be901790c8c0c010c390be10cbe0c0904310c830c6b04730c7c0c7b0c110bd9ba102d100690ba9040100710e9105510ba100690e91055105490c490b7d0d750b750bc103e90b8501bd0bcd04250b6d01750bb10b8d03fd0bbd0b6503f50c4b0b7a0d720b720bc303eb0b8201ba0bca04220b6a01720bb30b8a03fa0bba0b6203f20b950b920b9c0b5c0c4c0b790d710b710bc403ec0b8101b90bc904210b6901710bb40b8903f90bb90b6103f10b960b910b9b0b5b0b940b930b990b59b5103ec0ac903110eb105610ab902e10bb90ac10e890ab10a9903a101c90c390afd0dc30af50ad903390b3601c60b2303cb0aed016d0ad10b050b130ae50c3b0afa0dc10af20adb033b0b3401c40b2103c90aea016a0ad30b020b110ae20b0d0b0a0b440b2c0cc90a9103b10d6905040a890b4c03e4032c0b4c03e40a9903a10a8103a903990b3e03de0aa10aab0a7b03c50b3c03dc0aa30aa90a7903c2bb109c90e8109b90bd1041509c102f90e21052109b102c10a15016500a50c3104410a250e090a1d036d0a2d037500ad0b4903e10a1500a50b4903e103bd0c8909920d62098a0a09099a0ad2098209d1032109f4035c01d4002c09da03d30342004b097a015a0a3509a20a0409ec0c8a09910d6109890a0a09990ad1098109d2032209f3035b01d3002b09d903d40341004c097901590a3609a10a0309eb09fc09fb09a90971ba9040100710e790531095900990e7905490531095902d100990c2909350d5d092d09c9093d0ac50925096102f9094501dd096d031d091d01550c2b09320d5a092a09cb093a0ac20922096302fb094201da096a031a091a0152094d094a095409140c2c09310d59092909cc09390ac10921096402fc094101d90969031909190151094e094909530913094c094b09510911))
private def f7Moves (i : Nat) : Nat := readVariable f7MovesBlocks 3 i
def level7 : IndexedLayer := ⟨15, fun i => unpackKey wordDictionary 8 (f7Key i), fun i => readCuts cutDictionary (f7Cuts i), f7Moves⟩

private def f8KeyBlocks (_block : Nat) : Nat :=
  0x4cc3972711ed109
private def f8Key (i : Nat) : Nat := readPacked f8KeyBlocks 15 i
private def f8CutsBlocks (_block : Nat) : Nat :=
  0x4000000800000224ef8
private def f8Cuts (i : Nat) : Nat := readPacked f8CutsBlocks 19 i
private def f8MovesBlocks (_block : Nat) : Nat × Nat :=
  (0x9e000, 0x590041007100390061001d006d0015004900250055000d0063001a006a0012004b00220052000a002d002a003400040064001900690011004c002100510009002e002900330003002c002b00310001)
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

end Certificate46868.IndexedSearch.Pin2


namespace Certificate46868.IndexedSearch.Pin2

def checkActions : List SymAction := maskedActions MaskedPermutations.pin2 [0, 1, 2, 4, 3, 5]

def check3 : Nat → Bool := checkRow goal checkActions (fullLayers 2) (fullLayers 3) 3

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At0 : RowsChecked check3 0 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At8 : RowsChecked check3 8 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At16 : RowsChecked check3 16 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At24 : RowsChecked check3 24 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At32 : RowsChecked check3 32 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At40 : RowsChecked check3 40 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At48 : RowsChecked check3 48 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At56 : RowsChecked check3 56 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At64 : RowsChecked check3 64 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At72 : RowsChecked check3 72 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At80 : RowsChecked check3 80 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At88 : RowsChecked check3 88 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At96 : RowsChecked check3 96 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At104 : RowsChecked check3 104 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At112 : RowsChecked check3 112 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check3At120 : RowsChecked check3 120 6 := rowsChecked_of_block (by decide +kernel)

theorem check3Done : RowsChecked check3 0 126 :=
  (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check3At0 check3At8) (rowsChecked_merge check3At16 check3At24)) (rowsChecked_merge (rowsChecked_merge check3At32 check3At40) (rowsChecked_merge check3At48 check3At56))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check3At64 check3At72) (rowsChecked_merge check3At80 check3At88)) (rowsChecked_merge (rowsChecked_merge check3At96 check3At104) (rowsChecked_merge check3At112 check3At120))))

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
theorem check4At256 : RowsChecked check4 256 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At264 : RowsChecked check4 264 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At272 : RowsChecked check4 272 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At280 : RowsChecked check4 280 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At288 : RowsChecked check4 288 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At296 : RowsChecked check4 296 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At304 : RowsChecked check4 304 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At312 : RowsChecked check4 312 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At320 : RowsChecked check4 320 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At328 : RowsChecked check4 328 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At336 : RowsChecked check4 336 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At344 : RowsChecked check4 344 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At352 : RowsChecked check4 352 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At360 : RowsChecked check4 360 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At368 : RowsChecked check4 368 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At376 : RowsChecked check4 376 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At384 : RowsChecked check4 384 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At392 : RowsChecked check4 392 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At400 : RowsChecked check4 400 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At408 : RowsChecked check4 408 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At416 : RowsChecked check4 416 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At424 : RowsChecked check4 424 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At432 : RowsChecked check4 432 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At440 : RowsChecked check4 440 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At448 : RowsChecked check4 448 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At456 : RowsChecked check4 456 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At464 : RowsChecked check4 464 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At472 : RowsChecked check4 472 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At480 : RowsChecked check4 480 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At488 : RowsChecked check4 488 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At496 : RowsChecked check4 496 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At504 : RowsChecked check4 504 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At512 : RowsChecked check4 512 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At520 : RowsChecked check4 520 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At528 : RowsChecked check4 528 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At536 : RowsChecked check4 536 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At544 : RowsChecked check4 544 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At552 : RowsChecked check4 552 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At560 : RowsChecked check4 560 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At568 : RowsChecked check4 568 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At576 : RowsChecked check4 576 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At584 : RowsChecked check4 584 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At592 : RowsChecked check4 592 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At600 : RowsChecked check4 600 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At608 : RowsChecked check4 608 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At616 : RowsChecked check4 616 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At624 : RowsChecked check4 624 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At632 : RowsChecked check4 632 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At640 : RowsChecked check4 640 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At648 : RowsChecked check4 648 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At656 : RowsChecked check4 656 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At664 : RowsChecked check4 664 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At672 : RowsChecked check4 672 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At680 : RowsChecked check4 680 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At688 : RowsChecked check4 688 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At696 : RowsChecked check4 696 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At704 : RowsChecked check4 704 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At712 : RowsChecked check4 712 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At720 : RowsChecked check4 720 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At728 : RowsChecked check4 728 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At736 : RowsChecked check4 736 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At744 : RowsChecked check4 744 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At752 : RowsChecked check4 752 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At760 : RowsChecked check4 760 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At768 : RowsChecked check4 768 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At776 : RowsChecked check4 776 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At784 : RowsChecked check4 784 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At792 : RowsChecked check4 792 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At800 : RowsChecked check4 800 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At808 : RowsChecked check4 808 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At816 : RowsChecked check4 816 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At824 : RowsChecked check4 824 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At832 : RowsChecked check4 832 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At840 : RowsChecked check4 840 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At848 : RowsChecked check4 848 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At856 : RowsChecked check4 856 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At864 : RowsChecked check4 864 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At872 : RowsChecked check4 872 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At880 : RowsChecked check4 880 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At888 : RowsChecked check4 888 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At896 : RowsChecked check4 896 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At904 : RowsChecked check4 904 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At912 : RowsChecked check4 912 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At920 : RowsChecked check4 920 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At928 : RowsChecked check4 928 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At936 : RowsChecked check4 936 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At944 : RowsChecked check4 944 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At952 : RowsChecked check4 952 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At960 : RowsChecked check4 960 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At968 : RowsChecked check4 968 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At976 : RowsChecked check4 976 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At984 : RowsChecked check4 984 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At992 : RowsChecked check4 992 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1000 : RowsChecked check4 1000 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1008 : RowsChecked check4 1008 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1016 : RowsChecked check4 1016 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1024 : RowsChecked check4 1024 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1032 : RowsChecked check4 1032 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1040 : RowsChecked check4 1040 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1048 : RowsChecked check4 1048 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1056 : RowsChecked check4 1056 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1064 : RowsChecked check4 1064 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1072 : RowsChecked check4 1072 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1080 : RowsChecked check4 1080 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1088 : RowsChecked check4 1088 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1096 : RowsChecked check4 1096 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1104 : RowsChecked check4 1104 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1112 : RowsChecked check4 1112 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1120 : RowsChecked check4 1120 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1128 : RowsChecked check4 1128 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1136 : RowsChecked check4 1136 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1144 : RowsChecked check4 1144 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1152 : RowsChecked check4 1152 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1160 : RowsChecked check4 1160 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1168 : RowsChecked check4 1168 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1176 : RowsChecked check4 1176 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1184 : RowsChecked check4 1184 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1192 : RowsChecked check4 1192 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1200 : RowsChecked check4 1200 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1208 : RowsChecked check4 1208 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1216 : RowsChecked check4 1216 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1224 : RowsChecked check4 1224 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1232 : RowsChecked check4 1232 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1240 : RowsChecked check4 1240 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1248 : RowsChecked check4 1248 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1256 : RowsChecked check4 1256 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1264 : RowsChecked check4 1264 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1272 : RowsChecked check4 1272 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1280 : RowsChecked check4 1280 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1288 : RowsChecked check4 1288 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1296 : RowsChecked check4 1296 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1304 : RowsChecked check4 1304 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1312 : RowsChecked check4 1312 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1320 : RowsChecked check4 1320 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1328 : RowsChecked check4 1328 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1336 : RowsChecked check4 1336 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1344 : RowsChecked check4 1344 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1352 : RowsChecked check4 1352 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1360 : RowsChecked check4 1360 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1368 : RowsChecked check4 1368 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1376 : RowsChecked check4 1376 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1384 : RowsChecked check4 1384 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1392 : RowsChecked check4 1392 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1400 : RowsChecked check4 1400 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1408 : RowsChecked check4 1408 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1416 : RowsChecked check4 1416 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1424 : RowsChecked check4 1424 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1432 : RowsChecked check4 1432 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1440 : RowsChecked check4 1440 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1448 : RowsChecked check4 1448 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1456 : RowsChecked check4 1456 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1464 : RowsChecked check4 1464 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1472 : RowsChecked check4 1472 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1480 : RowsChecked check4 1480 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1488 : RowsChecked check4 1488 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1496 : RowsChecked check4 1496 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check4At1504 : RowsChecked check4 1504 2 := rowsChecked_of_block (by decide +kernel)

theorem check4Done : RowsChecked check4 0 1506 :=
  (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At0 check4At8) (rowsChecked_merge check4At16 (rowsChecked_merge check4At24 check4At32))) (rowsChecked_merge (rowsChecked_merge check4At40 (rowsChecked_merge check4At48 check4At56)) (rowsChecked_merge check4At64 (rowsChecked_merge check4At72 check4At80)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At88 (rowsChecked_merge check4At96 check4At104)) (rowsChecked_merge check4At112 (rowsChecked_merge check4At120 check4At128))) (rowsChecked_merge (rowsChecked_merge check4At136 (rowsChecked_merge check4At144 check4At152)) (rowsChecked_merge check4At160 (rowsChecked_merge check4At168 check4At176))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At184 (rowsChecked_merge check4At192 check4At200)) (rowsChecked_merge check4At208 (rowsChecked_merge check4At216 check4At224))) (rowsChecked_merge (rowsChecked_merge check4At232 (rowsChecked_merge check4At240 check4At248)) (rowsChecked_merge check4At256 (rowsChecked_merge check4At264 check4At272)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At280 (rowsChecked_merge check4At288 check4At296)) (rowsChecked_merge check4At304 (rowsChecked_merge check4At312 check4At320))) (rowsChecked_merge (rowsChecked_merge check4At328 (rowsChecked_merge check4At336 check4At344)) (rowsChecked_merge check4At352 (rowsChecked_merge check4At360 check4At368)))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At376 check4At384) (rowsChecked_merge check4At392 (rowsChecked_merge check4At400 check4At408))) (rowsChecked_merge (rowsChecked_merge check4At416 (rowsChecked_merge check4At424 check4At432)) (rowsChecked_merge check4At440 (rowsChecked_merge check4At448 check4At456)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At464 (rowsChecked_merge check4At472 check4At480)) (rowsChecked_merge check4At488 (rowsChecked_merge check4At496 check4At504))) (rowsChecked_merge (rowsChecked_merge check4At512 (rowsChecked_merge check4At520 check4At528)) (rowsChecked_merge check4At536 (rowsChecked_merge check4At544 check4At552))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At560 (rowsChecked_merge check4At568 check4At576)) (rowsChecked_merge check4At584 (rowsChecked_merge check4At592 check4At600))) (rowsChecked_merge (rowsChecked_merge check4At608 (rowsChecked_merge check4At616 check4At624)) (rowsChecked_merge check4At632 (rowsChecked_merge check4At640 check4At648)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At656 (rowsChecked_merge check4At664 check4At672)) (rowsChecked_merge check4At680 (rowsChecked_merge check4At688 check4At696))) (rowsChecked_merge (rowsChecked_merge check4At704 (rowsChecked_merge check4At712 check4At720)) (rowsChecked_merge check4At728 (rowsChecked_merge check4At736 check4At744))))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At752 check4At760) (rowsChecked_merge check4At768 (rowsChecked_merge check4At776 check4At784))) (rowsChecked_merge (rowsChecked_merge check4At792 (rowsChecked_merge check4At800 check4At808)) (rowsChecked_merge check4At816 (rowsChecked_merge check4At824 check4At832)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At840 (rowsChecked_merge check4At848 check4At856)) (rowsChecked_merge check4At864 (rowsChecked_merge check4At872 check4At880))) (rowsChecked_merge (rowsChecked_merge check4At888 (rowsChecked_merge check4At896 check4At904)) (rowsChecked_merge check4At912 (rowsChecked_merge check4At920 check4At928))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At936 (rowsChecked_merge check4At944 check4At952)) (rowsChecked_merge check4At960 (rowsChecked_merge check4At968 check4At976))) (rowsChecked_merge (rowsChecked_merge check4At984 (rowsChecked_merge check4At992 check4At1000)) (rowsChecked_merge check4At1008 (rowsChecked_merge check4At1016 check4At1024)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At1032 (rowsChecked_merge check4At1040 check4At1048)) (rowsChecked_merge check4At1056 (rowsChecked_merge check4At1064 check4At1072))) (rowsChecked_merge (rowsChecked_merge check4At1080 (rowsChecked_merge check4At1088 check4At1096)) (rowsChecked_merge check4At1104 (rowsChecked_merge check4At1112 check4At1120)))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At1128 (rowsChecked_merge check4At1136 check4At1144)) (rowsChecked_merge check4At1152 (rowsChecked_merge check4At1160 check4At1168))) (rowsChecked_merge (rowsChecked_merge check4At1176 (rowsChecked_merge check4At1184 check4At1192)) (rowsChecked_merge check4At1200 (rowsChecked_merge check4At1208 check4At1216)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At1224 (rowsChecked_merge check4At1232 check4At1240)) (rowsChecked_merge check4At1248 (rowsChecked_merge check4At1256 check4At1264))) (rowsChecked_merge (rowsChecked_merge check4At1272 (rowsChecked_merge check4At1280 check4At1288)) (rowsChecked_merge check4At1296 (rowsChecked_merge check4At1304 check4At1312))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At1320 (rowsChecked_merge check4At1328 check4At1336)) (rowsChecked_merge check4At1344 (rowsChecked_merge check4At1352 check4At1360))) (rowsChecked_merge (rowsChecked_merge check4At1368 (rowsChecked_merge check4At1376 check4At1384)) (rowsChecked_merge check4At1392 (rowsChecked_merge check4At1400 check4At1408)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check4At1416 (rowsChecked_merge check4At1424 check4At1432)) (rowsChecked_merge check4At1440 (rowsChecked_merge check4At1448 check4At1456))) (rowsChecked_merge (rowsChecked_merge check4At1464 (rowsChecked_merge check4At1472 check4At1480)) (rowsChecked_merge check4At1488 (rowsChecked_merge check4At1496 check4At1504))))))))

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
theorem check5At600 : RowsChecked check5 600 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At608 : RowsChecked check5 608 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At616 : RowsChecked check5 616 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At624 : RowsChecked check5 624 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At632 : RowsChecked check5 632 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At640 : RowsChecked check5 640 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At648 : RowsChecked check5 648 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At656 : RowsChecked check5 656 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At664 : RowsChecked check5 664 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At672 : RowsChecked check5 672 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At680 : RowsChecked check5 680 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At688 : RowsChecked check5 688 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At696 : RowsChecked check5 696 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At704 : RowsChecked check5 704 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At712 : RowsChecked check5 712 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At720 : RowsChecked check5 720 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At728 : RowsChecked check5 728 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At736 : RowsChecked check5 736 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At744 : RowsChecked check5 744 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At752 : RowsChecked check5 752 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At760 : RowsChecked check5 760 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At768 : RowsChecked check5 768 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At776 : RowsChecked check5 776 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At784 : RowsChecked check5 784 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At792 : RowsChecked check5 792 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At800 : RowsChecked check5 800 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At808 : RowsChecked check5 808 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At816 : RowsChecked check5 816 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At824 : RowsChecked check5 824 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At832 : RowsChecked check5 832 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At840 : RowsChecked check5 840 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At848 : RowsChecked check5 848 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At856 : RowsChecked check5 856 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At864 : RowsChecked check5 864 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At872 : RowsChecked check5 872 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At880 : RowsChecked check5 880 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At888 : RowsChecked check5 888 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At896 : RowsChecked check5 896 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At904 : RowsChecked check5 904 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At912 : RowsChecked check5 912 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At920 : RowsChecked check5 920 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At928 : RowsChecked check5 928 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At936 : RowsChecked check5 936 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At944 : RowsChecked check5 944 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At952 : RowsChecked check5 952 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At960 : RowsChecked check5 960 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At968 : RowsChecked check5 968 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At976 : RowsChecked check5 976 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At984 : RowsChecked check5 984 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At992 : RowsChecked check5 992 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1000 : RowsChecked check5 1000 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1008 : RowsChecked check5 1008 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1016 : RowsChecked check5 1016 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1024 : RowsChecked check5 1024 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1032 : RowsChecked check5 1032 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1040 : RowsChecked check5 1040 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1048 : RowsChecked check5 1048 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1056 : RowsChecked check5 1056 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1064 : RowsChecked check5 1064 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1072 : RowsChecked check5 1072 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1080 : RowsChecked check5 1080 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1088 : RowsChecked check5 1088 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1096 : RowsChecked check5 1096 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1104 : RowsChecked check5 1104 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1112 : RowsChecked check5 1112 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1120 : RowsChecked check5 1120 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1128 : RowsChecked check5 1128 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1136 : RowsChecked check5 1136 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1144 : RowsChecked check5 1144 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1152 : RowsChecked check5 1152 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1160 : RowsChecked check5 1160 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1168 : RowsChecked check5 1168 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1176 : RowsChecked check5 1176 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1184 : RowsChecked check5 1184 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1192 : RowsChecked check5 1192 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1200 : RowsChecked check5 1200 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1208 : RowsChecked check5 1208 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1216 : RowsChecked check5 1216 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1224 : RowsChecked check5 1224 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1232 : RowsChecked check5 1232 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1240 : RowsChecked check5 1240 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1248 : RowsChecked check5 1248 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1256 : RowsChecked check5 1256 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1264 : RowsChecked check5 1264 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1272 : RowsChecked check5 1272 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1280 : RowsChecked check5 1280 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1288 : RowsChecked check5 1288 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1296 : RowsChecked check5 1296 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1304 : RowsChecked check5 1304 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1312 : RowsChecked check5 1312 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1320 : RowsChecked check5 1320 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1328 : RowsChecked check5 1328 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1336 : RowsChecked check5 1336 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1344 : RowsChecked check5 1344 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1352 : RowsChecked check5 1352 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1360 : RowsChecked check5 1360 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1368 : RowsChecked check5 1368 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1376 : RowsChecked check5 1376 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1384 : RowsChecked check5 1384 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1392 : RowsChecked check5 1392 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1400 : RowsChecked check5 1400 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1408 : RowsChecked check5 1408 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1416 : RowsChecked check5 1416 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1424 : RowsChecked check5 1424 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1432 : RowsChecked check5 1432 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1440 : RowsChecked check5 1440 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1448 : RowsChecked check5 1448 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1456 : RowsChecked check5 1456 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1464 : RowsChecked check5 1464 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1472 : RowsChecked check5 1472 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1480 : RowsChecked check5 1480 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1488 : RowsChecked check5 1488 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1496 : RowsChecked check5 1496 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1504 : RowsChecked check5 1504 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1512 : RowsChecked check5 1512 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1520 : RowsChecked check5 1520 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1528 : RowsChecked check5 1528 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1536 : RowsChecked check5 1536 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1544 : RowsChecked check5 1544 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1552 : RowsChecked check5 1552 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1560 : RowsChecked check5 1560 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1568 : RowsChecked check5 1568 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1576 : RowsChecked check5 1576 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1584 : RowsChecked check5 1584 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1592 : RowsChecked check5 1592 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1600 : RowsChecked check5 1600 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1608 : RowsChecked check5 1608 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1616 : RowsChecked check5 1616 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1624 : RowsChecked check5 1624 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1632 : RowsChecked check5 1632 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1640 : RowsChecked check5 1640 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1648 : RowsChecked check5 1648 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1656 : RowsChecked check5 1656 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1664 : RowsChecked check5 1664 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1672 : RowsChecked check5 1672 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1680 : RowsChecked check5 1680 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1688 : RowsChecked check5 1688 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1696 : RowsChecked check5 1696 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1704 : RowsChecked check5 1704 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1712 : RowsChecked check5 1712 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1720 : RowsChecked check5 1720 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1728 : RowsChecked check5 1728 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1736 : RowsChecked check5 1736 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1744 : RowsChecked check5 1744 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1752 : RowsChecked check5 1752 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1760 : RowsChecked check5 1760 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1768 : RowsChecked check5 1768 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1776 : RowsChecked check5 1776 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1784 : RowsChecked check5 1784 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1792 : RowsChecked check5 1792 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1800 : RowsChecked check5 1800 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1808 : RowsChecked check5 1808 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1816 : RowsChecked check5 1816 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1824 : RowsChecked check5 1824 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1832 : RowsChecked check5 1832 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1840 : RowsChecked check5 1840 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1848 : RowsChecked check5 1848 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1856 : RowsChecked check5 1856 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1864 : RowsChecked check5 1864 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1872 : RowsChecked check5 1872 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1880 : RowsChecked check5 1880 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1888 : RowsChecked check5 1888 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1896 : RowsChecked check5 1896 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1904 : RowsChecked check5 1904 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1912 : RowsChecked check5 1912 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1920 : RowsChecked check5 1920 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1928 : RowsChecked check5 1928 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1936 : RowsChecked check5 1936 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1944 : RowsChecked check5 1944 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1952 : RowsChecked check5 1952 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1960 : RowsChecked check5 1960 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1968 : RowsChecked check5 1968 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1976 : RowsChecked check5 1976 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1984 : RowsChecked check5 1984 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At1992 : RowsChecked check5 1992 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2000 : RowsChecked check5 2000 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2008 : RowsChecked check5 2008 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2016 : RowsChecked check5 2016 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2024 : RowsChecked check5 2024 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2032 : RowsChecked check5 2032 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2040 : RowsChecked check5 2040 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2048 : RowsChecked check5 2048 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2056 : RowsChecked check5 2056 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2064 : RowsChecked check5 2064 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2072 : RowsChecked check5 2072 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2080 : RowsChecked check5 2080 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2088 : RowsChecked check5 2088 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2096 : RowsChecked check5 2096 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2104 : RowsChecked check5 2104 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2112 : RowsChecked check5 2112 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2120 : RowsChecked check5 2120 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2128 : RowsChecked check5 2128 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2136 : RowsChecked check5 2136 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2144 : RowsChecked check5 2144 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2152 : RowsChecked check5 2152 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2160 : RowsChecked check5 2160 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2168 : RowsChecked check5 2168 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2176 : RowsChecked check5 2176 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2184 : RowsChecked check5 2184 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2192 : RowsChecked check5 2192 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2200 : RowsChecked check5 2200 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2208 : RowsChecked check5 2208 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2216 : RowsChecked check5 2216 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2224 : RowsChecked check5 2224 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2232 : RowsChecked check5 2232 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2240 : RowsChecked check5 2240 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2248 : RowsChecked check5 2248 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2256 : RowsChecked check5 2256 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2264 : RowsChecked check5 2264 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2272 : RowsChecked check5 2272 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2280 : RowsChecked check5 2280 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2288 : RowsChecked check5 2288 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2296 : RowsChecked check5 2296 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2304 : RowsChecked check5 2304 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2312 : RowsChecked check5 2312 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2320 : RowsChecked check5 2320 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2328 : RowsChecked check5 2328 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2336 : RowsChecked check5 2336 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2344 : RowsChecked check5 2344 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2352 : RowsChecked check5 2352 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2360 : RowsChecked check5 2360 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2368 : RowsChecked check5 2368 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2376 : RowsChecked check5 2376 8 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check5At2384 : RowsChecked check5 2384 4 := rowsChecked_of_block (by decide +kernel)

theorem check5Done : RowsChecked check5 0 2388 :=
  (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At0 check5At8) (rowsChecked_merge check5At16 check5At24)) (rowsChecked_merge (rowsChecked_merge check5At32 check5At40) (rowsChecked_merge check5At48 (rowsChecked_merge check5At56 check5At64)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At72 check5At80) (rowsChecked_merge check5At88 check5At96)) (rowsChecked_merge (rowsChecked_merge check5At104 check5At112) (rowsChecked_merge check5At120 (rowsChecked_merge check5At128 check5At136))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At144 check5At152) (rowsChecked_merge check5At160 check5At168)) (rowsChecked_merge (rowsChecked_merge check5At176 check5At184) (rowsChecked_merge check5At192 (rowsChecked_merge check5At200 check5At208)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At216 check5At224) (rowsChecked_merge check5At232 (rowsChecked_merge check5At240 check5At248))) (rowsChecked_merge (rowsChecked_merge check5At256 check5At264) (rowsChecked_merge check5At272 (rowsChecked_merge check5At280 check5At288)))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At296 check5At304) (rowsChecked_merge check5At312 check5At320)) (rowsChecked_merge (rowsChecked_merge check5At328 check5At336) (rowsChecked_merge check5At344 (rowsChecked_merge check5At352 check5At360)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At368 check5At376) (rowsChecked_merge check5At384 check5At392)) (rowsChecked_merge (rowsChecked_merge check5At400 check5At408) (rowsChecked_merge check5At416 (rowsChecked_merge check5At424 check5At432))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At440 check5At448) (rowsChecked_merge check5At456 check5At464)) (rowsChecked_merge (rowsChecked_merge check5At472 check5At480) (rowsChecked_merge check5At488 (rowsChecked_merge check5At496 check5At504)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At512 check5At520) (rowsChecked_merge check5At528 (rowsChecked_merge check5At536 check5At544))) (rowsChecked_merge (rowsChecked_merge check5At552 check5At560) (rowsChecked_merge check5At568 (rowsChecked_merge check5At576 check5At584))))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At592 check5At600) (rowsChecked_merge check5At608 check5At616)) (rowsChecked_merge (rowsChecked_merge check5At624 check5At632) (rowsChecked_merge check5At640 (rowsChecked_merge check5At648 check5At656)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At664 check5At672) (rowsChecked_merge check5At680 check5At688)) (rowsChecked_merge (rowsChecked_merge check5At696 check5At704) (rowsChecked_merge check5At712 (rowsChecked_merge check5At720 check5At728))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At736 check5At744) (rowsChecked_merge check5At752 check5At760)) (rowsChecked_merge (rowsChecked_merge check5At768 check5At776) (rowsChecked_merge check5At784 (rowsChecked_merge check5At792 check5At800)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At808 check5At816) (rowsChecked_merge check5At824 (rowsChecked_merge check5At832 check5At840))) (rowsChecked_merge (rowsChecked_merge check5At848 check5At856) (rowsChecked_merge check5At864 (rowsChecked_merge check5At872 check5At880)))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At888 check5At896) (rowsChecked_merge check5At904 check5At912)) (rowsChecked_merge (rowsChecked_merge check5At920 check5At928) (rowsChecked_merge check5At936 (rowsChecked_merge check5At944 check5At952)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At960 check5At968) (rowsChecked_merge check5At976 (rowsChecked_merge check5At984 check5At992))) (rowsChecked_merge (rowsChecked_merge check5At1000 check5At1008) (rowsChecked_merge check5At1016 (rowsChecked_merge check5At1024 check5At1032))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1040 check5At1048) (rowsChecked_merge check5At1056 check5At1064)) (rowsChecked_merge (rowsChecked_merge check5At1072 check5At1080) (rowsChecked_merge check5At1088 (rowsChecked_merge check5At1096 check5At1104)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1112 check5At1120) (rowsChecked_merge check5At1128 (rowsChecked_merge check5At1136 check5At1144))) (rowsChecked_merge (rowsChecked_merge check5At1152 check5At1160) (rowsChecked_merge check5At1168 (rowsChecked_merge check5At1176 check5At1184)))))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1192 check5At1200) (rowsChecked_merge check5At1208 check5At1216)) (rowsChecked_merge (rowsChecked_merge check5At1224 check5At1232) (rowsChecked_merge check5At1240 (rowsChecked_merge check5At1248 check5At1256)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1264 check5At1272) (rowsChecked_merge check5At1280 check5At1288)) (rowsChecked_merge (rowsChecked_merge check5At1296 check5At1304) (rowsChecked_merge check5At1312 (rowsChecked_merge check5At1320 check5At1328))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1336 check5At1344) (rowsChecked_merge check5At1352 check5At1360)) (rowsChecked_merge (rowsChecked_merge check5At1368 check5At1376) (rowsChecked_merge check5At1384 (rowsChecked_merge check5At1392 check5At1400)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1408 check5At1416) (rowsChecked_merge check5At1424 (rowsChecked_merge check5At1432 check5At1440))) (rowsChecked_merge (rowsChecked_merge check5At1448 check5At1456) (rowsChecked_merge check5At1464 (rowsChecked_merge check5At1472 check5At1480)))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1488 check5At1496) (rowsChecked_merge check5At1504 check5At1512)) (rowsChecked_merge (rowsChecked_merge check5At1520 check5At1528) (rowsChecked_merge check5At1536 (rowsChecked_merge check5At1544 check5At1552)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1560 check5At1568) (rowsChecked_merge check5At1576 (rowsChecked_merge check5At1584 check5At1592))) (rowsChecked_merge (rowsChecked_merge check5At1600 check5At1608) (rowsChecked_merge check5At1616 (rowsChecked_merge check5At1624 check5At1632))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1640 check5At1648) (rowsChecked_merge check5At1656 check5At1664)) (rowsChecked_merge (rowsChecked_merge check5At1672 check5At1680) (rowsChecked_merge check5At1688 (rowsChecked_merge check5At1696 check5At1704)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1712 check5At1720) (rowsChecked_merge check5At1728 (rowsChecked_merge check5At1736 check5At1744))) (rowsChecked_merge (rowsChecked_merge check5At1752 check5At1760) (rowsChecked_merge check5At1768 (rowsChecked_merge check5At1776 check5At1784))))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1792 check5At1800) (rowsChecked_merge check5At1808 check5At1816)) (rowsChecked_merge (rowsChecked_merge check5At1824 check5At1832) (rowsChecked_merge check5At1840 (rowsChecked_merge check5At1848 check5At1856)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1864 check5At1872) (rowsChecked_merge check5At1880 check5At1888)) (rowsChecked_merge (rowsChecked_merge check5At1896 check5At1904) (rowsChecked_merge check5At1912 (rowsChecked_merge check5At1920 check5At1928))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At1936 check5At1944) (rowsChecked_merge check5At1952 check5At1960)) (rowsChecked_merge (rowsChecked_merge check5At1968 check5At1976) (rowsChecked_merge check5At1984 (rowsChecked_merge check5At1992 check5At2000)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At2008 check5At2016) (rowsChecked_merge check5At2024 (rowsChecked_merge check5At2032 check5At2040))) (rowsChecked_merge (rowsChecked_merge check5At2048 check5At2056) (rowsChecked_merge check5At2064 (rowsChecked_merge check5At2072 check5At2080)))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At2088 check5At2096) (rowsChecked_merge check5At2104 check5At2112)) (rowsChecked_merge (rowsChecked_merge check5At2120 check5At2128) (rowsChecked_merge check5At2136 (rowsChecked_merge check5At2144 check5At2152)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At2160 check5At2168) (rowsChecked_merge check5At2176 (rowsChecked_merge check5At2184 check5At2192))) (rowsChecked_merge (rowsChecked_merge check5At2200 check5At2208) (rowsChecked_merge check5At2216 (rowsChecked_merge check5At2224 check5At2232))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At2240 check5At2248) (rowsChecked_merge check5At2256 check5At2264)) (rowsChecked_merge (rowsChecked_merge check5At2272 check5At2280) (rowsChecked_merge check5At2288 (rowsChecked_merge check5At2296 check5At2304)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check5At2312 check5At2320) (rowsChecked_merge check5At2328 (rowsChecked_merge check5At2336 check5At2344))) (rowsChecked_merge (rowsChecked_merge check5At2352 check5At2360) (rowsChecked_merge check5At2368 (rowsChecked_merge check5At2376 check5At2384)))))))))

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
theorem check6At160 : RowsChecked check6 160 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At164 : RowsChecked check6 164 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At168 : RowsChecked check6 168 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At172 : RowsChecked check6 172 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At176 : RowsChecked check6 176 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At180 : RowsChecked check6 180 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At184 : RowsChecked check6 184 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At188 : RowsChecked check6 188 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At192 : RowsChecked check6 192 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At196 : RowsChecked check6 196 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At200 : RowsChecked check6 200 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At204 : RowsChecked check6 204 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At208 : RowsChecked check6 208 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At212 : RowsChecked check6 212 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At216 : RowsChecked check6 216 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At220 : RowsChecked check6 220 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At224 : RowsChecked check6 224 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At228 : RowsChecked check6 228 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At232 : RowsChecked check6 232 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At236 : RowsChecked check6 236 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At240 : RowsChecked check6 240 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At244 : RowsChecked check6 244 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At248 : RowsChecked check6 248 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At252 : RowsChecked check6 252 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At256 : RowsChecked check6 256 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At260 : RowsChecked check6 260 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At264 : RowsChecked check6 264 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At268 : RowsChecked check6 268 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At272 : RowsChecked check6 272 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At276 : RowsChecked check6 276 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At280 : RowsChecked check6 280 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At284 : RowsChecked check6 284 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At288 : RowsChecked check6 288 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At292 : RowsChecked check6 292 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At296 : RowsChecked check6 296 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At300 : RowsChecked check6 300 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At304 : RowsChecked check6 304 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At308 : RowsChecked check6 308 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At312 : RowsChecked check6 312 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At316 : RowsChecked check6 316 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At320 : RowsChecked check6 320 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At324 : RowsChecked check6 324 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At328 : RowsChecked check6 328 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At332 : RowsChecked check6 332 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At336 : RowsChecked check6 336 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At340 : RowsChecked check6 340 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At344 : RowsChecked check6 344 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At348 : RowsChecked check6 348 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At352 : RowsChecked check6 352 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At356 : RowsChecked check6 356 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At360 : RowsChecked check6 360 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At364 : RowsChecked check6 364 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At368 : RowsChecked check6 368 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At372 : RowsChecked check6 372 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At376 : RowsChecked check6 376 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At380 : RowsChecked check6 380 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At384 : RowsChecked check6 384 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At388 : RowsChecked check6 388 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At392 : RowsChecked check6 392 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At396 : RowsChecked check6 396 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At400 : RowsChecked check6 400 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At404 : RowsChecked check6 404 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At408 : RowsChecked check6 408 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At412 : RowsChecked check6 412 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At416 : RowsChecked check6 416 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At420 : RowsChecked check6 420 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At424 : RowsChecked check6 424 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At428 : RowsChecked check6 428 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At432 : RowsChecked check6 432 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At436 : RowsChecked check6 436 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At440 : RowsChecked check6 440 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At444 : RowsChecked check6 444 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At448 : RowsChecked check6 448 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At452 : RowsChecked check6 452 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At456 : RowsChecked check6 456 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At460 : RowsChecked check6 460 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At464 : RowsChecked check6 464 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At468 : RowsChecked check6 468 4 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check6At472 : RowsChecked check6 472 1 := rowsChecked_of_block (by decide +kernel)

theorem check6Done : RowsChecked check6 0 473 :=
  (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At0 (rowsChecked_merge check6At4 check6At8)) (rowsChecked_merge (rowsChecked_merge check6At12 check6At16) (rowsChecked_merge check6At20 check6At24))) (rowsChecked_merge (rowsChecked_merge check6At28 (rowsChecked_merge check6At32 check6At36)) (rowsChecked_merge (rowsChecked_merge check6At40 check6At44) (rowsChecked_merge check6At48 check6At52)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At56 (rowsChecked_merge check6At60 check6At64)) (rowsChecked_merge (rowsChecked_merge check6At68 check6At72) (rowsChecked_merge check6At76 check6At80))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At84 check6At88) (rowsChecked_merge check6At92 check6At96)) (rowsChecked_merge (rowsChecked_merge check6At100 check6At104) (rowsChecked_merge check6At108 check6At112))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At116 (rowsChecked_merge check6At120 check6At124)) (rowsChecked_merge (rowsChecked_merge check6At128 check6At132) (rowsChecked_merge check6At136 check6At140))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At144 check6At148) (rowsChecked_merge check6At152 check6At156)) (rowsChecked_merge (rowsChecked_merge check6At160 check6At164) (rowsChecked_merge check6At168 check6At172)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At176 (rowsChecked_merge check6At180 check6At184)) (rowsChecked_merge (rowsChecked_merge check6At188 check6At192) (rowsChecked_merge check6At196 check6At200))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At204 check6At208) (rowsChecked_merge check6At212 check6At216)) (rowsChecked_merge (rowsChecked_merge check6At220 check6At224) (rowsChecked_merge check6At228 check6At232)))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At236 (rowsChecked_merge check6At240 check6At244)) (rowsChecked_merge (rowsChecked_merge check6At248 check6At252) (rowsChecked_merge check6At256 check6At260))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At264 check6At268) (rowsChecked_merge check6At272 check6At276)) (rowsChecked_merge (rowsChecked_merge check6At280 check6At284) (rowsChecked_merge check6At288 check6At292)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At296 (rowsChecked_merge check6At300 check6At304)) (rowsChecked_merge (rowsChecked_merge check6At308 check6At312) (rowsChecked_merge check6At316 check6At320))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At324 check6At328) (rowsChecked_merge check6At332 check6At336)) (rowsChecked_merge (rowsChecked_merge check6At340 check6At344) (rowsChecked_merge check6At348 check6At352))))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At356 (rowsChecked_merge check6At360 check6At364)) (rowsChecked_merge (rowsChecked_merge check6At368 check6At372) (rowsChecked_merge check6At376 check6At380))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At384 check6At388) (rowsChecked_merge check6At392 check6At396)) (rowsChecked_merge (rowsChecked_merge check6At400 check6At404) (rowsChecked_merge check6At408 check6At412)))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At416 (rowsChecked_merge check6At420 check6At424)) (rowsChecked_merge (rowsChecked_merge check6At428 check6At432) (rowsChecked_merge check6At436 check6At440))) (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check6At444 check6At448) (rowsChecked_merge check6At452 check6At456)) (rowsChecked_merge (rowsChecked_merge check6At460 check6At464) (rowsChecked_merge check6At468 check6At472)))))))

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
theorem check7At6 : RowsChecked check7 6 2 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check7At8 : RowsChecked check7 8 2 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check7At10 : RowsChecked check7 10 2 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check7At12 : RowsChecked check7 12 2 := rowsChecked_of_block (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check7At14 : RowsChecked check7 14 1 := rowsChecked_of_block (by decide +kernel)

theorem check7Done : RowsChecked check7 0 15 :=
  (rowsChecked_merge (rowsChecked_merge (rowsChecked_merge check7At0 check7At2) (rowsChecked_merge check7At4 check7At6)) (rowsChecked_merge (rowsChecked_merge check7At8 check7At10) (rowsChecked_merge check7At12 check7At14)))

def check8 : Nat → Bool := checkRow goal checkActions (fullLayers 7) (fullLayers 8) 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem check8At0 : RowsChecked check8 0 1 := rowsChecked_of_block (by decide +kernel)

theorem check8Done : RowsChecked check8 0 1 :=
  check8At0

theorem allRows : ∀ k ≤ 8, ∀ i < (fullLayers k).count,
    checkRow goal checkActions (fullLayers (k-1)) (fullLayers k) k i = true := by
  intro k hk i hi
  have possible : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    (maskedActions_sound _ _ _ MaskedPermutations.pin2Valid)
    8 allRows roots (by decide) 0 (by decide) (by decide +kernel) essential

end Certificate46868.IndexedSearch.Pin2
