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


namespace Certificate46868.IndexedSearch.Pin2

def goal : W := 286594391

private def wordDictionaryBlocks (block : Nat) : Nat :=
  (if block < 85 then (if block < 42 then (if block < 21 then (if block < 10 then (if block < 5 then (if block < 2 then (if block < 1 then 0x22000000110000000f0000000c0000000a000000050000000300000000 else 0x770000005f0000005500000050000000440000003f0000003300000030) else (if block < 3 then 0xcf000000cc000000c0000000bb000000af000000aa000000a000000088 else (if block < 4 then 0xff000000fc000000fa000000f5000000f3000000f0000000ee000000dd else 0xaaa000007ff00000777000005ff00000555000004ff000003ff00000333))) else (if block < 7 then (if block < 6 then 0xfff00000f0f00000eff00000eee00000dff00000cff00000ccc00000aff else 0x202000001fff000015ff000011ff00001155000011330000111100001010) else (if block < 8 then 0x3033000030300000300000002fff000022ff000022aa0000223300002222 else (if block < 9 then 0x33770000333f00003333000033300000323200003131000030ff000030f0 else 0x404000003fff00003f3f000037ff00003777000033ff000033f3000033bb)))) else (if block < 15 then (if block < 12 then (if block < 11 then 0x45cf000044ff000044ee000044cc00004477000044550000444f00004444 else 0x50ff000050f000005055000050500000500000004fff00004cff000045ff) else (if block < 13 then 0x555f00005557000055550000555000005500000054ff0000545400005151 else (if block < 14 then 0x5777000055ff000055f7000055f5000055df000055dd0000557f00005577 else 0x757500007373000070700000666600005fff00005f5f00005dff000057ff))) else (if block < 18 then (if block < 16 then 0x7fff000077ff000077f70000777f0000777700007773000075ff00007577 else (if block < 17 then 0xa00000008fff00008cff000088ff000088cc000088aa0000888800008080 else 0xaaa00000aa000000a8a80000a2a20000a0ff0000a0f00000a0aa0000a0a0)) else (if block < 19 then 0xaeff0000aeee0000aaff0000aafa0000aaee0000aabb0000aaaf0000aaaa else (if block < 20 then 0xbfff0000bbff0000bbbb0000baba0000b3b30000b0b00000afff0000afaf else 0xc8c80000c4ff0000c4c40000c0ff0000c0f00000c0cc0000c0c00000c000))))) else (if block < 31 then (if block < 26 then (if block < 23 then (if block < 22 then 0xccee0000ccdf0000ccdd0000cccf0000ccce0000cccc0000ccc00000cc00 else 0xcfcf0000ceff0000ceee0000cdff0000ccff0000ccfe0000ccfc0000ccef) else (if block < 24 then 0xdddf0000dddd0000dcff0000dcdc0000d5ff0000d5d50000d0d00000cfff else (if block < 25 then 0xeeea0000ecff0000ecee0000ecec0000eaea0000e0e00000dfff0000ddff else 0xf0500000f0300000f0000000efff0000eeff0000eefe0000eeef0000eeee))) else (if block < 28 then (if block < 27 then 0xf0ff0000f0fc0000f0fa0000f0f50000f0f30000f0f00000f0c00000f0a0 else 0xf4ff0000f4f40000f3ff0000f3f30000f3f00000f3330000f2f20000f1f1) else (if block < 29 then 0xf7f70000f7f30000f7770000f5ff0000f5f70000f5f50000f5f00000f555 else (if block < 30 then 0xfccc0000fbfb0000faff0000fafa0000faf00000faaa0000f8f80000f7ff else 0xfefa0000feee0000fdff0000fdfd0000fcff0000fcfe0000fcfc0000fcf0)))) else (if block < 36 then (if block < 33 then (if block < 32 then 0xffcc0000ffaa0000ff550000ff330000ff0f0000ff000000feff0000fefe else 0xfffc0000fffb0000fffa0000fff70000fff50000fff30000fff20000fff0) else (if block < 34 then 0x5050f0005050500040f0f0003ffff00033333000303030000ffff0000fffe else (if block < 35 then 0xaaaaa000a0a0a00070f0f000707070005ffff0005f0f50005555500050f0f else 0xd0f0f000cffff000cf0fc000ccccc000c0f0f000c0c0f000c0c0c000affff))) else (if block < 39 then (if block < 37 then 0xf0ccf000f0c0f000f055f000f050f000f00ff000f000f000e0f0f000e0e0e else (if block < 38 then 0xf30ff000f0fff000f0fcf000f0f5f000f0f0f000f0f0a000f0f03000f0f00 else 0xfc0cf000faf0f000faaaf000fa0ff000f555f000f505f000f3f0f000f333f)) else (if block < 40 then 0x111111000fffff000fff0f000fff00000ff0ff000ff0f0000ff00f000fcccf else (if block < 41 then 0x22aaaa0022333300222222001f1f1f001f001f0011ffff0011555500113333 else 0x33557700333333003300330030ffff0030f0f000303333003030300022ffff)))))) else (if block < 63 then (if block < 52 then (if block < 47 then (if block < 44 then (if block < 43 then 0x3f3f0f003f003f003f000f0033ffff0033ff330033f0f30033ccff0033aabb else 0x44ffff0044cccc0044555500444444004400ff0040f0f0003fffff003f3f3f) else (if block < 45 then 0x5500ff005500770055005f005500550050ffff0050f0f00050555500505050 else (if block < 46 then 0x55aa550055a0ff005588ff005555ff00555555005555000055335500550f55 else 0x5f5f5f005f005f0055ffff0055ff550055ff000055f0f50055ccdd0055aaff))) else (if block < 49 then (if block < 48 then 0x7788ff00777777007700ff007700770070f0f000707070005fffff005fa0ff else 0x8f008f0088ffff0088cccc0088aaaa0088888800880088007f007f0077ffff) else (if block < 50 then 0xaaaaaa00aa00aa00aa000000a0ffff00a0f0f000a0aaaa00a0a0a0008f8f8f else (if block < 51 then 0xafafaf00afaf0f00af00af00af000f00aaffff00aaffaa00aaf0fa00aaccee else 0xcc00cc00c0ffff00c0f0f000c0cccc00c0c0c000bbffff00bbbbbb00afffff)))) else (if block < 57 then (if block < 54 then (if block < 53 then 0xccaacc00cc33cc00cc30ff00cc11ff00cc0fcc00cc00ff00cc00ee00cc00cf else 0xcf00cf00ccffff00ccffcc00ccff0000ccf0fc00ccccff00cccccc00cccc00) else (if block < 55 then 0xddffff00dddddd00dd00ff00dd00dd00d0f0f000cfffff00cfcfcf00cf30ff else (if block < 56 then 0xef00ef00eeffff00eeeeee00ee11ff00ee00ff00ee00ee00e0f0f000e0e0e0 else 0xf0f0f000f0e0f000f0c0f000f070f000f050f000f00ff000f000ff00f000f0))) else (if block < 60 then (if block < 58 then 0xf3ffff00f3f3f300f300f300f1f1f100f0ffff00f0fff000f0faf000f0f3f0 else (if block < 59 then 0xfafafa00fa00fa00f8f8f800f700f700f5ffff00f5f5f500f500ff00f500f5 else 0xff000f00ff000000fe00fe00fcffff00fcfcfc00fc00ff00fc00fc00faffff)) else (if block < 61 then 0xff00cc00ff00aa00ff008800ff007700ff005f00ff005500ff003300ff0011 else (if block < 62 then 0xff0cff00ff05ff00ff00ff00ff00fa00ff00f300ff00f000ff00ee00ff00cf else 0xff88ff00ff77ff00ff55ff00ff555500ff33ff00ff30ff00ff11ff00ff0fff))))) else (if block < 74 then (if block < 68 then (if block < 65 then (if block < 64 then 0xffff0f00ffff0000fff0ff00ffeeff00ffccff00ffcccc00ffaaff00ffa0ff else 0x10f0f0f01050f0f00ffffff00fffff000ffffcc00ffffaa00ffff5500ffff33) else (if block < 66 then 0x30f0f0f030f0f03030f030f03070f0f0307070703030303020f0f0f01ff01ff else (if block < 67 then 0x40f040f03ffffff03ff03ff03ff00ff0333ffff0333333303330333030fffff else 0x505ffff0505f5f50505555505050f0f0505050f050505050500050005000000))) else (if block < 71 then (if block < 69 then 0x5ff05ff05f005f00555ffff0555555505550555050f0f0f050f050f05070507 else (if block < 70 then 0xa0a0a0a0a000a0008ff08ff080f0f0f080c0f0f070f070f0707070705ffffff else 0xaaaaaaa0aaa0aaa0a0fffff0a0f0f0f0a0f0f0a0a0f0a0f0a0e0f0f0a0e0e0e)) else (if block < 72 then 0xc0c0c0c0c000c000c0000000b0f0f0f0affffff0aff0aff0aff00ff0aaaffff else (if block < 73 then 0xc0f0c0f0c0e0c0e0c0cffff0c0cfcfc0c0ccccc0c0c0f0f0c0c0d0f0c0c0c0f else 0xd0f0d0f0cffffff0cff0cff0cf00cf00cccffff0ccccccc0ccc0ccc0c0f0f0f)))) else (if block < 79 then (if block < 76 then (if block < 75 then 0xf000f000f000a000f0003000f0000ff0f00000f0f0000000e0f0e0f0e0e0e0e else 0xf030f030f0303030f00ffff0f00ff000f00cf000f005f000f000fff0f000f0f) else (if block < 77 then 0xf0f03030f0f03000f0f000f0f0f00000f0c0f0c0f0a0f0a0f0a0a0a0f050f05 else (if block < 78 then 0xf0f0f030f0f0f000f0f0c0f0f0f0c0c0f0f0a0a0f0f0a000f0f050f0f0f0505 else 0xf0f0fdf0f0f0fcf0f0f0f8f0f0f0f5f0f0f0f4f0f0f0f1f0f0f0f0f0f0f0f0a))) else (if block < 82 then (if block < 80 then 0xf0f3f0f0f0f3c3c0f0f2f0f0f0f1f5f0f0f1f1f0f0f1f0f0f0f0fff0f0f0ff0 else (if block < 81 then 0xf0f8fcf0f0f8f8f0f0f8f0f0f0f5fff0f0f5f5f0f0f5a5a0f0f3f3f0f0f3f1f else 0xf0fcfff0f0fcfcf0f0fc3c30f0fbf0f0f0fafaf0f0faf8f0f0faf0f0f0fa5a5)) else (if block < 83 then 0xf8f0f8f0f3f0f3f0f1f1f1f0f1f0f1f0f0fffff0f0fff0f0f0ff0f00f0ff00f else (if block < 84 then 0xfffffff0fff0fff0fff00000ff0fff00ff0f0f00ff00ff00faf0faf0f8f8f8f else 0x1010f0f010105555101050501010333310103030101011111010101010001000))))))) else (if block < 128 then (if block < 106 then (if block < 95 then (if block < 90 then (if block < 87 then (if block < 86 then 0x11103333111011101100110010ff30ff10ff10ff10f0f0f01050f0f01010ffff else 0x11111313111111ff111111dd1111115511111133111111131111111111110000) else (if block < 88 then 0x1111b3b311119999111155551111515111113333111131331111313111111333 else (if block < 89 then 0x1113333311131313111311131111ffff1111f1f11111dddd1111cccc1111bbbb else 0x1133bb33113355ff113333331133113311313333111f1f1f111f111f11155555))) else (if block < 92 then (if block < 91 then 0x11ff11ff11ff00ff11f1f1f1117711771155ffff11555555115511551133ffff else 0x15051505133333331333133313133333131313131303130311ffffff11ff33ff) else (if block < 93 then 0x1555555515551555151555551515353515151f1f15151515150f150f15053f0f else (if block < 94 then 0x1f0f1f0f1f0f0f0f1f0e1f0e1f001f001e1e1e1e1d1d1f1f1d0f1d0f17171717 else 0x1f1fffff1f1f3f1f1f1f1f5f1f1f1f1f1f1f1f0f1f1f0f0f1f0f3f0f1f0f1f1f)))) else (if block < 100 then (if block < 97 then (if block < 96 then 0x2020f0f02020aaaa2020a0a02020333320203030202022222020202020002000 else 0x222222332222222222220000222022202200220020ff20ff20f0f0f02020ffff) else (if block < 98 then 0x2222eeee2222aaaa2222a2a2222277772222333322223232222222ff222222aa else (if block < 99 then 0x22aaaaaa22aa22aa2233ffff2233aaff22333333222aaaaa2222ffff2222f2f2 else 0x2707270725252525232323232303230322ffffff22ff22ff22ff00ff22aaffff))) else (if block < 103 then (if block < 101 then 0x2d2d2d2d2c2c2c2c2aaaaaaa2aaa2aaa2a2aaaaa2a2a2a2a2a0a2a0a270f270f else (if block < 102 then 0x2f2f2f0f2f2f0f0f2f0faf0f2f0f3f0f2f0f2f0f2f0f0f0f2e0f2e0f2e0e2e0e else 0x3000ffff3000f0f03000f000300033333000303030003000300000002f2f2f2f)) else (if block < 104 then 0x303030ff303030f03030303330303030303030003020302030103010300f300f else (if block < 105 then 0x3030b0b0303075753030707030303f3f30303333303033303030323230303131 else 0x3033f0ff303333333030ffff3030ff303030fcfc3030f0f03030f0303030baba))))) else (if block < 117 then (if block < 111 then (if block < 108 then (if block < 107 then 0x30ff30ff30ff00ff30f0ffff30f0f0f030f030f03070f0f0307070703033ffff else 0x3131333331313133313131313130333331303130311133333111311130ffffff) else (if block < 109 then 0x3232333332323232323032303222322231333333313331333131ffff3131f5f5 else (if block < 110 then 0x330233023300ffff330033333300330333003300330000003232ffff3232fafa else 0x33133313331313133311333333113311330f3f0f330f0f0f3303330333030303))) else (if block < 114 then (if block < 112 then 0x3330ffff3330fff0333033333330333233303330333030333330303033223322 else (if block < 113 then 0x3333030333330033333300003332333333323332333232323331333333313331 else 0x3333303333333030333330003333222233332200333313133333113333331111)) else (if block < 115 then 0x3333333333333332333333303333332233333303333333003333323233333222 else (if block < 116 then 0x333333f3333333cc333333bb333333b333333377333333733333333f33333337 else 0x3333555533333fff33333f3f33333f333333377733333737333333ff333333f7)))) else (if block < 122 then (if block < 119 then (if block < 118 then 0x3333b3b33333b3333333aaaa33339999333377ff333377773333737333336666 else 0x3333f0f03333cccc3333c3c33333bbff3333bbbb3333bbb33333bb333333b3f3) else (if block < 120 then 0x3333ffff3333fff33333ff333333fbfb3333f7f73333f3ff3333f3f33333f333 else (if block < 121 then 0x333f3f33333f3f0f333f333f333f3333333f300f333f000f3337373733373337 else 0x33bb33bb33b3b3b33377ffff337777773377337733553355333fffff333f3f3f))) else (if block < 125 then (if block < 123 then 0x33f3f3f333f333f333f0f3f033f0f0f033cccccc33cc33cc33bbffff33bbbbbb else (if block < 124 then 0x33ff33ff33ff333333ff330033ff22ff33ff11ff33ff00ff33ff000033f3ffff else 0x370f370f3707370737053f0f353535353434343433ffffff33ffff3333ffff00)) else (if block < 126 then 0x3d3d3d3d3c3cf0f03c3c3c3c3c0f3c0f3b3b3b3b3b333b333737373737353735 else (if block < 127 then 0x3f0f0f0f3f0e3f0e3f0c3f0f3f0c0f0f3f003f003f0033003f000f003f000000 else 0x3f1f3f0f3f1f1f1f3f0fffff3f0fbf0f3f0f3f1f3f0f3f0f3f0f2f0f3f0f1f0f)))))) else (if block < 149 then (if block < 138 then (if block < 133 then (if block < 130 then (if block < 129 then 0x3f3f00003f3c3f3c3f353f353f333f333f3333333f303f303f2f3f0f3f1f3f1f else 0x3f3f3f3f3f3f3f303f3f3f1f3f3f3f0f3f3f33333f3f2f0f3f3f1f1f3f3f0f0f) else (if block < 131 then 0x404040f040404040400040003fffffff3fff3fff3ff03ff03f3fffff3f3ff0f0 else (if block < 132 then 0x4040f0f04040e0e04040cccc4040c0c040407070404055554040505040404444 else 0x4343434340f0f0f040f040f040c0f0f04050f0f04050c0f0405040504040ffff))) else (if block < 135 then (if block < 134 then 0x4444444c44444444444400004440cccc444044404400ff004400440044000000 else 0x44446666444455554444545444444ccc444444ff444444cc4444447744444455) else (if block < 136 then 0x4444ffff4444f4f44444eeee4444ecec4444cccc4444c4cc4444c4c444447777 else (if block < 137 then 0x44c4cccc4455ffff4455ccff4455555544554455444ccccc444c4c4c444c444c else 0x4545454544ffffff44ffccff44ff44ff44ccffff44cceecc44cccccc44cc44cc)))) else (if block < 143 then (if block < 140 then (if block < 139 then 0x4f4f4f4f4f0f0f0f4ccccccc4ccc4ccc4c4ccccc4c4c4c4c4b4b4b4b4a4a4a4a else 0x500f500f5000ffff5000f0f05000f00050005555500050505000500050000000) else (if block < 141 then 0x5050505f505050555050505050505000505000005040f0f05040504050105010 else (if block < 142 then 0x5050555550505550505054545050535350505151505050ff505050f050505070 else 0x5050dcdc5050d0f05050d0d050507373505070f05050707050505f5f50505a5a))) else (if block < 146 then (if block < 144 then 0x5050ffff5050ff505050fafa5050faf05050f8f85050f0f05050f0705050f050 else (if block < 145 then 0x50d0f0f05070f0f050707070507050705055ffff5055f0ff5055555550555055 else 0x50ffffff50fff0ff50ff50ff50ff00ff50f0ffff50f0faf050f0f0f050f050f0)) else (if block < 147 then 0x5151f1f15151f0f05151555551515353515151515150f3f05150515051115111 else (if block < 148 then 0x5454545454505450544454445353535352525252515555555151ffff5151f3f3 else 0x5500500055001100550000ff55000055550000005454ffff5454fcfc54545555))))) else (if block < 160 then (if block < 154 then (if block < 151 then (if block < 150 then 0x550505055500ffff5500ff005500dd0055007700550055ff5500555555005500 else 0x555050f055505050553355335511551155111111550f0f0f5505550555050f0f) else (if block < 152 then 0x55545554555155515550ffff5550fff05550f0f055505ff05550555555505550 else (if block < 153 then 0x5555500055554444555533335555111155551100555505055555005555550000 else 0x555555775555555f555555575555555555555554555555505555550055555050))) else (if block < 157 then (if block < 155 then 0x555575755555666655555fff55555f5f555555ff555555f5555555dd555555aa else (if block < 156 then 0x5555d5d55555d5555555cccc5555aaaa5555a5a555559999555577ff55557777 else 0x5555fdfd5555f7f75555f5ff5555f5f55555f5555555f0f05555ddff5555dddd)) else (if block < 158 then 0x5577ffff5577777755775577555fffff555f5f5f555f555f5555ffff5555fff5 else (if block < 159 then 0x55ff000055f5ffff55f5f5f555f0f0f055ddffff55dddddd55aaaaaa55aa55aa else 0x5b5b5b5b5a5af0f05a5a5a5a5a0f5a0f5757575755ffffff55ff55ff55ff5555)))) else (if block < 165 then (if block < 162 then (if block < 161 then 0x5f5f00005f1f1f1f5f0f5f0f5f0f1f0f5f0f0f0f5f00ff005f005f005f000000 else 0x63636363606060605fffffff5fff5fff5ff05ff05f5fffff5f5f5f5f5f5f0f0f) else (if block < 163 then 0x705070707050705070307030700070006666cccc6666aaaa6666666665656565 else (if block < 164 then 0x7070f8f87070f0f07070f07070707777707070f070707070707070307050f0f0 else 0x72727272727072707171717170ff00ff70f0f0f070f070f070f050f07070ffff))) else (if block < 168 then (if block < 166 then 0x737377777373737373707370735373537350f3f073507350733373337272f0f0 else (if block < 167 then 0x7575f5f5757577777575757575557555747474747373ffff7373f3f37373f0f0 else 0x7733773377333333770707077700ff007700770077003300770000007575ffff)) else (if block < 169 then 0x7777555577773333777700007775777577737773777077707770707077557755 else (if block < 170 then 0x7f007f007878787877ffffff77ff77ff7777ffff7777f7f7777777ff77777777 else 0x7f7f7f7f7f5f7f5f7f0f3f0f7f0f0f0f))))))))
private def wordDictionary (i : Nat) : Nat := readPacked wordDictionaryBlocks 8 i
private def cutDictionary : List Cut := [⟨16, 17⟩, ⟨6, 7⟩, ⟨24, 26⟩, ⟨28, 29⟩, ⟨18, 26⟩, ⟨1, 5⟩, ⟨1, 3⟩, ⟨1, 17⟩, ⟨10, 11⟩, ⟨18, 22⟩, ⟨1, 9⟩, ⟨6, 22⟩, ⟨12, 14⟩, ⟨3, 18⟩, ⟨6, 14⟩, ⟨20, 22⟩, ⟨4, 5⟩, ⟨10, 14⟩, ⟨10, 27⟩, ⟨24, 29⟩, ⟨12, 30⟩, ⟨10, 26⟩, ⟨4, 7⟩, ⟨18, 19⟩, ⟨9, 24⟩, ⟨24, 30⟩, ⟨2, 26⟩, ⟨3, 6⟩, ⟨0, 9⟩, ⟨2, 22⟩, ⟨3, 10⟩, ⟨9, 10⟩, ⟨1, 11⟩, ⟨2, 7⟩, ⟨24, 27⟩, ⟨1, 19⟩, ⟨4, 21⟩, ⟨2, 14⟩, ⟨12, 13⟩, ⟨1, 7⟩, ⟨14, 28⟩, ⟨25, 28⟩, ⟨6, 30⟩, ⟨20, 29⟩, ⟨10, 30⟩, ⟨20, 30⟩, ⟨0, 5⟩, ⟨2, 3⟩, ⟨8, 9⟩, ⟨17, 24⟩, ⟨26, 28⟩, ⟨5, 6⟩, ⟨5, 20⟩, ⟨8, 14⟩, ⟨14, 18⟩, ⟨22, 28⟩, ⟨0, 14⟩, ⟨0, 22⟩, ⟨0, 26⟩, ⟨1, 13⟩, ⟨1, 21⟩, ⟨1, 25⟩, ⟨2, 19⟩, ⟨4, 14⟩, ⟨4, 22⟩, ⟨5, 12⟩, ⟨5, 28⟩, ⟨6, 26⟩, ⟨16, 22⟩, ⟨17, 18⟩, ⟨17, 28⟩, ⟨18, 30⟩, ⟨20, 21⟩, ⟨24, 25⟩, ⟨28, 30⟩]
private def precedingKeyBlocks (block : Nat) : Nat × Nat :=
  (if block < 149 then (if block < 74 then (if block < 37 then (if block < 18 then (if block < 9 then (if block < 4 then (if block < 2 then (if block < 1 then (0x75665748392a1b0c00, 0x4cc2bb2711ed1094cc2bb2711ed0aa4cc2bb2711ed0654cc2b32711ed1094cc2b12711ed07b3973172711ed1093972d22711ed1094cc39712b01f) else (0x78695a4b3c2d1e0f00, 0x4cc39712202e01f4cc3832711ed1094cc37d2711ed1094cc35f2711ed1094cc2f42db1ed1094cc2cd2711ed1094cc2cc2711ed06e4cc2c42711ed0aa)) else (if block < 3 then (0x78695a4b3c2d1e0f00, 0x4cc3972211ed06e4cc3972051c701f4cc39720512b01f4cc3971ed1c71094cc3971ed1c002f4cc3971ed19d1094cc3971ed1621094cc39712b10901f) else (0x78695a4b3c2d1e0f00, 0x4cc39727119f06e4cc39727117c07b4cc39727117501f4cc39727116b01f4cc3972711670654cc39727113e01f4cc39727112b01f4cc3972471ed0b3))) else (if block < 6 then (if block < 5 then (0x78695a4b3c2d1e0f00, 0x4cc3972711ed02f4cc3972711ed02a4cc3972711ed0244cc3972711ba0c84cc3972711ae01f4cc3972711a901f4cc3972711a20aa4cc3972711a2065) else (0x78695a4b3c2d1e0f00, 0x4cc3972711ed07e4cc3972711ed07b4cc3972711ed0734cc3972711ed06e4cc3972711ed0684cc3972711ed0674cc3972711ed0564cc3972711ed04e)) else (if block < 7 then (0x78695a4b3c2d1e0f00, 0x4cc3972711ed0cb4cc3972711ed0c84cc3972711ed0c04cc3972711ed0b84cc3972711ed0b34cc3972711ed0af4cc3972711ed0ac4cc3972711ed099) else (if block < 8 then (0x78695a4b3c2d1e0f00, 0x4cc3972711fe01f4cc3972711ed1094cc3972711ed1054cc3972711ed1024cc3972711ed0f84cc3972711ed0f34cc3972711ed0e74cc3972711ed0e4) else (0x78695a4b3c2d1e0f00, 0x4cc3972891ed1094cc3972861ed1094cc39727f1ed1094cc39727b1ed1094cc3972761ed1094cc3972741ed1094cc39727125201f4cc39727120501f))))) else (if block < 13 then (if block < 11 then (if block < 10 then (0x78695a4b3c2d1e0f00, 0x4cc3973541ed1094cc39732b1ed1094cc3972f42d71094cc3972f41ed1094cc3972f41ed0c84cc3972ef1ed1094cc39729e29a1094cc3972911ed109) else (0x78695a4b3c2d1e0f00, 0x4cc3e43971ed1094cc3e239727101f4cc3df3972710b34cc3df39727106e4cc3b62711ed1094cc3af2711ed1094cc39f2711ed1094cc39b2711ed109)) else (if block < 12 then (0x78695a4b3c2d1e0f00, 0x4cc40f2db1ed1094cc40c3971ed1094cc4083da3971094cc4003971ed1094cc3fa3971ed1094cc3fa3971ed0b34cc3f73971ed1094cc3ed3971ed109) else (0x78695a4b3c2d1e0f00, 0x4cc4652db1ed1094cc4492711ed1094cc4482711ed06e4cc43b2711ed1094cc4322711ed1094cc42e2711ed07b4cc41f3971ed1094cc40f3711ed109))) else (if block < 15 then (if block < 14 then (0x78695a4b3c2d1e0f00, 0x4cc49c3971ed1094cc4893971ed1094cc4883971ed06e4cc47a43b1ed1094cc47a3971ed1094cc47a2bb1ed1094cc4723971ed1094cc4693971ed109) else (0x78695a4b3c2d1e0f00, 0x5113972711ed1095034cc3971ed1094fd4cc3971ed1094dc3972711ed1094cc4ad47a3971094cc4a83972710b34cc4a839727106e4cc4a339727101f)) else (if block < 16 then (0x816f5d4b3c2d1e0f00, 0x3972d12711ed1090653972b12711ed18f1093972b12711ed16b10953b51a4cc39710951e4cc3971ed10951a4cc3971ed10951a4cc3971ed07b5114cc2711ed109) else (if block < 17 then (0x907e6c5a4836241200, 0x3bf3972d22711ed1093973172712051ed1093973162711ed1090903973162711ed1090653973062711ed18f1093973062711ed16b1093972d22712051ed1093972d12711ed109090) else (0x907e6c5a4836241200, 0x42e3062b12711ed10942e2b12711ed1090aa42e2b12711ed10904542d39730e2711ed10942d3972bd2711ed1093e23973172711ed1093e23972d22711ed1093bf3973172711ed109)))))) else (if block < 27 then (if block < 22 then (if block < 20 then (if block < 19 then (0x907e6c5a4836241200, 0x4363973062711ed1094363972b12711ed10942e39730e2711ed10942e3973062711ed10942e3972f42b11ed10942e3972bd2711ed10942e3972b12711ed10942e3972b12711ed0c8) else (0x907e6c5a4836241200, 0x4a33972711ed18f1094a33972711ed16b10949f3973062711ed10949f3972b12711ed10949342e3972711ed10946544f39733c1ed10944f3972f92711ed10944f3972a12711ed109)) else (if block < 21 then (0x907e6c5a4836241200, 0x4c03972711ed1090904c03972711ed1090654c03972711ed0900654c03972711ed0650454c03972711ed06501f4b14653972711ed1094a83972711ed18f1094a83972711ed16b109) else (0x907e6c5a4836241200, 0x4c23972711ed10905c4c13972711ed1090904c13972711ed1090654c04363972711ed1094c03973852711ed0654c039730e2711ed1094c03972bd2711ed1094c03972711ed1de065))) else (if block < 24 then (if block < 23 then (0x907e6c5a4836241200, 0x4c442e2711ed1090aa4c43972711ed1090904c43972711ed1090814c43972711ed1090654c43972711ed1090504c43972711ed0aa0904c24653971ed1090d24c23972711ed109088) else (0x907e6c5a4836241200, 0x4c83972711ed1090904c83972711ed1090654c63972711ed1090904c63972711ed1090654c63972711ed1090384c63972711ed1090314c63972711ed0650454c62b12711ed109045)) else (if block < 25 then (0x907e6c5a4836241200, 0x4cc2b12711ed0650454cc2b12711ba1090aa4cc2b12711ba1090454cc2b02711ed1090aa4cc2b02711ed1090454c93972711ed1090124c93972711ed10900d4c93972711ed06501f) else (if block < 26 then (0x907e6c5a4836241200, 0x4cc2b12711ed1090164cc2b12711ed1090094cc2b12711ed0c80aa4cc2b12711ed0c80454cc2b12711ed0c80384cc2b12711ed0aa0904cc2b12711ed0aa0454cc2b12711ed0aa01f) else (0x907e6c5a4836241200, 0x4cc2b12711ed1090f14cc2b12711ed1090dc4cc2b12711ed1090be4cc2b12711ed1090aa4cc2b12711ed1090814cc2b12711ed10907b4cc2b12711ed1090454cc2b12711ed109038))))) else (if block < 32 then (if block < 29 then (if block < 28 then (0x907e6c5a4836241200, 0x4cc2bb2711ed1090654cc2bb2711ed1090454cc2bb2711ed1090384cc2bb2711ed10901f4cc2b32711ed10901f4cc2b12711ed1de0aa4cc2b12711ed1a91094cc2b12711ed14e109) else (0x907e6c5a4836241200, 0x4cc2bd2711ed1090aa4cc2bd2711ed1090454cc2bb2b12711ed1094cc2bb2a32711ed1094cc2bb2712051ed1094cc2bb2711ed1090d24cc2bb2711ed1090aa4cc2bb2711ed109090)) else (if block < 30 then (0x907e6c5a4836241200, 0x4cc2cc2711ed1090324cc2c42bb2711ed1094cc2c42b12711ed0aa4cc2c42b12711ed0454cc2c42711ed1090aa4cc2c42711ed1090454cc2c22b12711ed1094cc2c22711ed1090aa) else (if block < 31 then (0x907e6c5a4836241200, 0x4cc2d82bb2711ed1094cc2cd2712051ed1094cc2cc2711ed1090d24cc2cc2711ed1090aa4cc2cc2711ed1090904cc2cc2711ed10906e4cc2cc2711ed1090654cc2cc2711ed109045) else (0x907e6c5a4836241200, 0x4cc2f42b11ed1090aa4cc2f42b11ed1090454cc2db2a12711ed1094cc2db2712051ed1094cc2db2711ed1090d24cc2db2711ed1090c44cc2db2711ed1090884cc2db2711ed10901f)))) else (if block < 34 then (if block < 33 then (0x907e6c5a4836241200, 0x4cc31d2a12711ed1094cc30b2b12711ed1094cc3062f42b11ed1094cc3062bb2711ed1094cc3062b12711ed1094cc3062b12711ed0c84cc3052bb2711ed1094cc2f42db2b11ed109) else (0x907e6c5a4836241200, 0x4cc36a2711ed1a91094cc36a2711ed14e1094cc3662b12711ed1094cc35d3062711ed1094cc35d2711ed1090aa4cc35d2711ed1090454cc3432b12711ed1094cc33c2bb2711ed109)) else (if block < 35 then (0x907e6c5a4836241200, 0x4cc37b3062711ed1094cc37b2711ed1090aa4cc37b2711ed1090454cc37833c2711ed1094cc37133c2711ed1094cc36d33c2711ed1094cc36b2711ed1a91094cc36b2711ed14e109) else (if block < 36 then (0x907e6c5a4836241200, 0x4cc38530b2711ed1094cc3852bb2711ed1094cc3852711ed1090aa4cc3852711ed1090454cc3852711ed0aa0454cc3852711ed0650454cc3852711a21090aa4cc3852711a2109045) else (0x907e6c5a4836241200, 0x4cc3882711ed1090814cc3882711ed1090454cc3882711ed1090384cc3882711ed0aa0904cc3872711ed1090a14cc3872711ed10903e4cc3862711ed1090aa4cc3862711ed109045))))))) else (if block < 55 then (if block < 46 then (if block < 41 then (if block < 39 then (if block < 38 then (0x907e6c5a4836241200, 0x4cc38c2711ed1090504cc38c2711ed1090454cc38c2711ed1090314cc38c2711ed0650454cc38a2711ed1090d24cc38a2711ed1090884cc3892711ed1090904cc3882711ed1090aa) else (0x907e6c5a4836241200, 0x4cc3932711ed10901a4cc3922711ed1090164cc3922711ed1090094cc3922711ed0aa01f4cc3912711ed1090654cc38e2711ed1090aa4cc38e2711ed1090454cc38c2711ed1090aa)) else (if block < 40 then (0x907e6c5a4836241200, 0x4cc3971ed13e1090d24cc3971ed13b1090d24cc3971ed12b10901f4cc39712210902e01f4cc3942711ed10901f4cc3942711ed10900d4cc3932711ed1090d24cc3932711ed10901f) else (0x907e6c5a4836241200, 0x4cc3971ed1c01090a14cc3971ed1c010905c4cc3971ed1c010902f4cc3971ed1c00fb0d24cc3971ed1c002e01f4cc3971ed1c002e01a4cc3971ed1ae19d1094cc3971ed175162109))) else (if block < 43 then (if block < 42 then (0x907e6c5a4836241200, 0x4cc3971ed1c71090654cc3971ed1c71090454cc3971ed1c710901f4cc3971ed1c51090aa4cc3971ed1c31090654cc3971ed1c11090d24cc3971ed1c01090d24cc3971ed1c01090cd) else (0x907e6c5a4836241200, 0x4cc3971ed1c716b1094cc3971ed1c71601094cc3971ed1c714e1094cc3971ed1c71491094cc3971ed1c71090d24cc3971ed1c71090cd4cc3971ed1c71090aa4cc3971ed1c7109090)) else (if block < 44 then (0x907e6c5a4836241200, 0x4cc3971ed1d61090d24cc3971ed1cd1090d24cc3971ed1cb1c71094cc3971ed1cb1090d24cc3971ed1c71a91094cc3971ed1c719b1094cc3971ed1c718f1094cc3971ed1c7189109) else (if block < 45 then (0x907e6c5a4836241200, 0x4cc39721c1ed10901f4cc39721b1ed10901f4cc39721a1ed10903e4cc39721a1ed10901a4cc3972051ed1c71094cc3972051c710901f4cc39720512b10901f4cc3971fd1c01090d2) else (0x907e6c5a4836241200, 0x4cc39723f1ed1090884cc39723f1ed10903e4cc39723f1ed10901a4cc3972291ed10901f4cc3972211ed10906e4cc39721f1ed1090d24cc39721e1ed1090d24cc39721d1ed1090d2))))) else (if block < 50 then (if block < 48 then (if block < 47 then (0x907e6c5a4836241200, 0x4cc3972601ed1090d24cc3972501ed10901f4cc3972471ed1090b34cc3972451ed1090d24cc3972441ed1090d24cc3972431ed1090d24cc3972421ed10901f4cc3972401ed10901f) else (0x907e6c5a4836241200, 0x4cc39726b1ed10905c4cc3972681ed1090d24cc3972681ed1090884cc3972671ed1090d24cc3972671ed1090a14cc3972651ed1090d24cc3972641ed1090d24cc3972631ed1090d2)) else (if block < 49 then (0x907e6c5a4836241200, 0x4cc3972701ed10900d4cc39726f1ed10901f4cc39726f1ed1090164cc39726e1ed1090d24cc39726e1ed10901a4cc39726c1ed1090d24cc39726c1ed10903e4cc39726b1ed1090d2) else (0x907e6c5a4836241200, 0x4cc3972711671090654cc3972711671090454cc3972711661090454cc39727116406501f4cc39727116402e01f4cc39727113e10901f4cc39727112b10901f4cc3972701ed10901f))) else (if block < 52 then (if block < 51 then (0x907e6c5a4836241200, 0x4cc39727119f02e01f4cc39727117c10907b4cc39727117c1090654cc39727117c1090454cc3972711761090654cc3972711761090454cc39727117510901f4cc39727116b10901f) else (0x907e6c5a4836241200, 0x4cc3972711a21090aa4cc3972711a21090904cc3972711a21090654cc3972711a21090454cc3972711a11090904cc39727119f10906e4cc39727119f0aa01f4cc39727119f06501f)) else (if block < 53 then (0x907e6c5a4836241200, 0x4cc3972711ba1090314cc3972711af1090aa4cc3972711af1090904cc3972711af1090654cc3972711af1090454cc3972711af10903e4cc3972711ae10901f4cc3972711a910901f) else (if block < 54 then (0x907e6c5a4836241200, 0x4cc3972711de0aa01f4cc3972711de06501f4cc3972711de02e01f4cc3972711ba1090c84cc3972711ba1090aa4cc3972711ba1090904cc3972711ba1090654cc3972711ba109045) else (0x907e6c5a4836241200, 0x4cc3972711e41090904cc3972711e41090814cc3972711e31090d24cc3972711e31090904cc3972711e31090884cc3972711e10aa01f4cc3972711df1090cd4cc3972711de0fa01f)))))) else (if block < 64 then (if block < 59 then (if block < 57 then (if block < 56 then (0x907e6c5a4836241200, 0x4cc3972711e91090654cc3972711e91090454cc3972711e91090314cc3972711e81090d24cc3972711e81090454cc3972711e810903e4cc3972711e606501f4cc3972711e41090aa) else (0x907e6c5a4836241200, 0x4cc3972711ed02f01a4cc3972711ed02e01f4cc3972711ed02e01a4cc3972711ed02e0164cc3972711ed02e00d4cc3972711ec1090654cc3972711eb1090aa4cc3972711ea02e01f)) else (if block < 58 then (0x907e6c5a4836241200, 0x4cc3972711ed05001f4cc3972711ed04d01f4cc3972711ed04502f4cc3972711ed02f0294cc3972711ed02f0274cc3972711ed02f0234cc3972711ed02f0204cc3972711ed02f01f) else (0x907e6c5a4836241200, 0x4cc3972711ed0650384cc3972711ed06502f4cc3972711ed06501f4cc3972711ed0650124cc3972711ed0650094cc3972711ed0650054cc3972711ed06301f4cc3972711ed050045))) else (if block < 61 then (if block < 60 then (0x907e6c5a4836241200, 0x4cc3972711ed06e05e4cc3972711ed06e0544cc3972711ed06e0454cc3972711ed06e0324cc3972711ed06e01f4cc3972711ed06e0124cc3972711ed06504a4cc3972711ed065045) else (0x907e6c5a4836241200, 0x4cc3972711ed07b0454cc3972711ed07b0384cc3972711ed07b01f4cc3972711ed07b00f4cc3972711ed07205c4cc3972711ed07201f4cc3972711ed07200e4cc3972711ed06e065)) else (if block < 62 then (0x907e6c5a4836241200, 0x4cc3972711ed0900654cc3972711ed0900504cc3972711ed09002f4cc3972711ed08e06e4cc3972711ed08107b4cc3972711ed07b0754cc3972711ed07b0654cc3972711ed07b050) else (if block < 63 then (0x907e6c5a4836241200, 0x4cc3972711ed0a801f4cc3972711ed09d0654cc3972711ed09d0504cc3972711ed09805c4cc3972711ed09801f4cc3972711ed0950654cc3972711ed09007b4cc3972711ed09006e) else (0x907e6c5a4836241200, 0x4cc3972711ed0aa0454cc3972711ed0aa0384cc3972711ed0aa02f4cc3972711ed0aa01f4cc3972711ed0aa0124cc3972711ed0aa0094cc3972711ed0aa0054cc3972711ed0a804a))))) else (if block < 69 then (if block < 66 then (if block < 65 then (0x907e6c5a4836241200, 0x4cc3972711ed0b301f4cc3972711ed0b30094cc3972711ed0aa09d4cc3972711ed0aa0954cc3972711ed0aa0904cc3972711ed0aa07b4cc3972711ed0aa06e4cc3972711ed0aa04a) else (0x907e6c5a4836241200, 0x4cc3972711ed0b70174cc3972711ed0b30aa4cc3972711ed0b30a34cc3972711ed0b30904cc3972711ed0b30824cc3972711ed0b30654cc3972711ed0b30524cc3972711ed0b3045)) else (if block < 67 then (0x907e6c5a4836241200, 0x4cc3972711ed0c80194cc3972711ed0be0904cc3972711ed0be0454cc3972711ed0be0384cc3972711ed0be01f4cc3972711ed0b70a14cc3972711ed0b703e4cc3972711ed0b701f) else (if block < 68 then (0x907e6c5a4836241200, 0x4cc3972711ed0c80aa4cc3972711ed0c80904cc3972711ed0c80654cc3972711ed0c80504cc3972711ed0c80454cc3972711ed0c80384cc3972711ed0c80314cc3972711ed0c801f) else (0x907e6c5a4836241200, 0x4cc3972711ed0d70654cc3972711ed0d20c84cc3972711ed0d20b34cc3972711ed0d207b4cc3972711ed0d206e4cc3972711ed0d202f4cc3972711ed0cd02f4cc3972711ed0c80c2)))) else (if block < 71 then (if block < 70 then (0x907e6c5a4836241200, 0x4cc3972711ed0ec0aa4cc3972711ed0ec0654cc3972711ed0e20904cc3972711ed0e20454cc3972711ed0e201f4cc3972711ed0dc0aa4cc3972711ed0dc0654cc3972711ed0d70aa) else (0x907e6c5a4836241200, 0x4cc3972711ed0fa0b34cc3972711ed0fa0954cc3972711ed0fa06e4cc3972711ed0fa04a4cc3972711ed0fa01f4cc3972711ed0f10904cc3972711ed0f10454cc3972711ed0f101f)) else (if block < 72 then (0x907e6c5a4836241200, 0x4cc3972711ed0fd01f4cc3972711ed0fd0124cc3972711ed0fc0d24cc3972711ed0fc01f4cc3972711ed0fc0164cc3972711ed0fb0d24cc3972711ed0fb01f4cc3972711ed0fb01a) else (if block < 73 then (0x907e6c5a4836241200, 0x4cc3972711ed1000454cc3972711ed10001f4cc3972711ed1000054cc3972711ed0ff01f4cc3972711ed0ff0094cc3972711ed0fe0d24cc3972711ed0fe01f4cc3972711ed0fe00d) else (0x907e6c5a4836241200, 0x4cc3972711ed1090074cc3972711ed1090064cc3972711ed1090054cc3972711ed1090044cc3972711ed1090034cc3972711ed1090024cc3972711ed1090014cc3972711ed100090)))))))) else (if block < 111 then (if block < 92 then (if block < 83 then (if block < 78 then (if block < 76 then (if block < 75 then (0x907e6c5a4836241200, 0x4cc3972711ed10900f4cc3972711ed10900e4cc3972711ed10900d4cc3972711ed10900c4cc3972711ed10900b4cc3972711ed10900a4cc3972711ed1090094cc3972711ed109008) else (0x907e6c5a4836241200, 0x4cc3972711ed1090174cc3972711ed1090164cc3972711ed1090154cc3972711ed1090144cc3972711ed1090134cc3972711ed1090124cc3972711ed1090114cc3972711ed109010)) else (if block < 77 then (0x907e6c5a4836241200, 0x4cc3972711ed10901f4cc3972711ed10901e4cc3972711ed10901d4cc3972711ed10901c4cc3972711ed10901b4cc3972711ed10901a4cc3972711ed1090194cc3972711ed109018) else (0x907e6c5a4836241200, 0x4cc3972711ed10902a4cc3972711ed1090294cc3972711ed1090284cc3972711ed1090274cc3972711ed1090244cc3972711ed1090234cc3972711ed1090214cc3972711ed109020))) else (if block < 80 then (if block < 79 then (0x907e6c5a4836241200, 0x4cc3972711ed1090384cc3972711ed1090374cc3972711ed1090344cc3972711ed1090334cc3972711ed1090324cc3972711ed1090314cc3972711ed1090304cc3972711ed10902f) else (0x907e6c5a4836241200, 0x4cc3972711ed1090414cc3972711ed1090404cc3972711ed10903f4cc3972711ed10903e4cc3972711ed10903d4cc3972711ed10903b4cc3972711ed10903a4cc3972711ed109039)) else (if block < 81 then (0x907e6c5a4836241200, 0x4cc3972711ed1090494cc3972711ed1090484cc3972711ed1090474cc3972711ed1090464cc3972711ed1090454cc3972711ed1090444cc3972711ed1090434cc3972711ed109042) else (if block < 82 then (0x907e6c5a4836241200, 0x4cc3972711ed10905b4cc3972711ed1090564cc3972711ed1090544cc3972711ed1090524cc3972711ed1090504cc3972711ed10904f4cc3972711ed10904e4cc3972711ed10904a) else (0x907e6c5a4836241200, 0x4cc3972711ed1090654cc3972711ed1090644cc3972711ed1090614cc3972711ed1090604cc3972711ed10905f4cc3972711ed10905e4cc3972711ed10905d4cc3972711ed10905c))))) else (if block < 87 then (if block < 85 then (if block < 84 then (0x907e6c5a4836241200, 0x4cc3972711ed1090764cc3972711ed1090754cc3972711ed1090734cc3972711ed10906e4cc3972711ed10906c4cc3972711ed10906a4cc3972711ed1090684cc3972711ed109067) else (0x907e6c5a4836241200, 0x4cc3972711ed1090844cc3972711ed1090834cc3972711ed1090824cc3972711ed1090814cc3972711ed1090804cc3972711ed10907e4cc3972711ed10907b4cc3972711ed109077)) else (if block < 86 then (0x907e6c5a4836241200, 0x4cc3972711ed10908f4cc3972711ed10908d4cc3972711ed10908c4cc3972711ed10908b4cc3972711ed10908a4cc3972711ed1090894cc3972711ed1090884cc3972711ed109087) else (0x907e6c5a4836241200, 0x4cc3972711ed10909a4cc3972711ed1090994cc3972711ed1090954cc3972711ed1090944cc3972711ed1090934cc3972711ed1090924cc3972711ed1090914cc3972711ed109090))) else (if block < 89 then (if block < 88 then (0x907e6c5a4836241200, 0x4cc3972711ed1090a34cc3972711ed1090a24cc3972711ed1090a14cc3972711ed1090a04cc3972711ed10909e4cc3972711ed10909d4cc3972711ed10909c4cc3972711ed10909b) else (0x907e6c5a4836241200, 0x4cc3972711ed1090af4cc3972711ed1090ad4cc3972711ed1090ac4cc3972711ed1090aa4cc3972711ed1090a94cc3972711ed1090a74cc3972711ed1090a54cc3972711ed1090a4)) else (if block < 90 then (0x907e6c5a4836241200, 0x4cc3972711ed1090c04cc3972711ed1090be4cc3972711ed1090bc4cc3972711ed1090ba4cc3972711ed1090b94cc3972711ed1090b84cc3972711ed1090b34cc3972711ed1090b1) else (if block < 91 then (0x907e6c5a4836241200, 0x4cc3972711ed1090cf4cc3972711ed1090ce4cc3972711ed1090cd4cc3972711ed1090cb4cc3972711ed1090c84cc3972711ed1090c44cc3972711ed1090c34cc3972711ed1090c2) else (0x907e6c5a4836241200, 0x4cc3972711ed1090d74cc3972711ed1090d64cc3972711ed1090d54cc3972711ed1090d44cc3972711ed1090d34cc3972711ed1090d24cc3972711ed1090d14cc3972711ed1090d0)))))) else (if block < 101 then (if block < 96 then (if block < 94 then (if block < 93 then (0x907e6c5a4836241200, 0x4cc3972711ed1090e04cc3972711ed1090de4cc3972711ed1090dd4cc3972711ed1090dc4cc3972711ed1090db4cc3972711ed1090da4cc3972711ed1090d94cc3972711ed1090d8) else (0x907e6c5a4836241200, 0x4cc3972711ed1090ec4cc3972711ed1090eb4cc3972711ed1090ea4cc3972711ed1090e94cc3972711ed1090e74cc3972711ed1090e44cc3972711ed1090e24cc3972711ed1090e1)) else (if block < 95 then (0x907e6c5a4836241200, 0x4cc3972711ed1090f84cc3972711ed1090f44cc3972711ed1090f34cc3972711ed1090f14cc3972711ed1090f04cc3972711ed1090ef4cc3972711ed1090ee4cc3972711ed1090ed) else (0x907e6c5a4836241200, 0x4cc3972711ed1111094cc3972711ed10c1094cc3972711ed10b1094cc3972711ed1091074cc3972711ed1091054cc3972711ed1091034cc3972711ed1091024cc3972711ed109100))) else (if block < 98 then (if block < 97 then (0x907e6c5a4836241200, 0x4cc3972711ed1351094cc3972711ed1331094cc3972711ed1301094cc3972711ed11e1094cc3972711ed11c1094cc3972711ed1181094cc3972711ed1171094cc3972711ed113109) else (0x907e6c5a4836241200, 0x4cc3972711ed1411094cc3972711ed1401094cc3972711ed13f1094cc3972711ed13e1094cc3972711ed13e0904cc3972711ed13e0454cc3972711ed13b1094cc3972711ed138109)) else (if block < 99 then (0x907e6c5a4836241200, 0x4cc3972711ed14b1094cc3972711ed14a1094cc3972711ed1491094cc3972711ed1481094cc3972711ed1471094cc3972711ed1461094cc3972711ed1451094cc3972711ed142109) else (if block < 100 then (0x907e6c5a4836241200, 0x4cc3972711ed1531094cc3972711ed1521094cc3972711ed1511094cc3972711ed1501094cc3972711ed14f1094cc3972711ed14e1094cc3972711ed14d02f4cc3972711ed14c109) else (0x907e6c5a4836241200, 0x4cc3972711ed15e1094cc3972711ed15d1094cc3972711ed15c1094cc3972711ed1591094cc3972711ed1581094cc3972711ed1541094cc3972711ed1540904cc3972711ed154045))))) else (if block < 106 then (if block < 103 then (if block < 102 then (0x907e6c5a4836241200, 0x4cc3972711ed16b1094cc3972711ed1670654cc3972711ed16402f4cc3972711ed1631094cc3972711ed1621094cc3972711ed1611094cc3972711ed1601094cc3972711ed15f109) else (0x907e6c5a4836241200, 0x4cc3972711ed1751094cc3972711ed1750d24cc3972711ed1750aa4cc3972711ed1750654cc3972711ed1741094cc3972711ed1721094cc3972711ed1711094cc3972711ed170109)) else (if block < 104 then (0x907e6c5a4836241200, 0x4cc3972711ed1851094cc3972711ed1841094cc3972711ed1831094cc3972711ed18207b4cc3972711ed1801094cc3972711ed17e1094cc3972711ed1791094cc3972711ed177109) else (if block < 105 then (0x907e6c5a4836241200, 0x4cc3972711ed18e06e4cc3972711ed18e02f4cc3972711ed18d0654cc3972711ed18c1094cc3972711ed18b1094cc3972711ed18a1094cc3972711ed1891094cc3972711ed186109) else (0x907e6c5a4836241200, 0x4cc3972711ed1931094cc3972711ed1930904cc3972711ed1930454cc3972711ed1921094cc3972711ed1911094cc3972711ed1901094cc3972711ed18f1094cc3972711ed18e07b)))) else (if block < 108 then (if block < 107 then (0x907e6c5a4836241200, 0x4cc3972711ed19e1094cc3972711ed19d1094cc3972711ed19c1094cc3972711ed19b1094cc3972711ed19a1094cc3972711ed1991094cc3972711ed1981094cc3972711ed197109) else (0x907e6c5a4836241200, 0x4cc3972711ed1ad1094cc3972711ed1ab1094cc3972711ed1a91094cc3972711ed1a20aa4cc3972711ed1a20654cc3972711ed19f07b4cc3972711ed19f06e4cc3972711ed19f02f)) else (if block < 109 then (0x907e6c5a4836241200, 0x4cc3972711ed1b71094cc3972711ed1b61094cc3972711ed1b21094cc3972711ed1b11094cc3972711ed1ae1094cc3972711ed1ae0d24cc3972711ed1ae0aa4cc3972711ed1ae065) else (if block < 110 then (0x907e6c5a4836241200, 0x4cc3972711ed1c10654cc3972711ed1c00c84cc3972711ed1c00b34cc3972711ed1c007b4cc3972711ed1c006e4cc3972711ed1c002f4cc3972711ed1be1094cc3972711ed1bd109) else (0x907e6c5a4836241200, 0x4cc3972711ed1ce1094cc3972711ed1cb1094cc3972711ed1cb0d24cc3972711ed1cb0aa4cc3972711ed1cb0654cc3972711ed1ca1094cc3972711ed1c71094cc3972711ed1c10aa))))))) else (if block < 130 then (if block < 120 then (if block < 115 then (if block < 113 then (if block < 112 then (0x907e6c5a4836241200, 0x4cc3972711ed1de02f4cc3972711ed1dc1094cc3972711ed1db1094cc3972711ed1d81094cc3972711ed1d71094cc3972711ed1d31094cc3972711ed1d21094cc3972711ed1cf109) else (0x907e6c5a4836241200, 0x4cc3972711ed1de0c84cc3972711ed1de0be4cc3972711ed1de0b34cc3972711ed1de0aa4cc3972711ed1de07b4cc3972711ed1de06e4cc3972711ed1de0654cc3972711ed1de050)) else (if block < 114 then (0x907e6c5a4836241200, 0x4cc3972711ed1ea0aa4cc3972711ed1ea0654cc3972711ed1e70aa4cc3972711ed1e70654cc3972711ed1e507b4cc3972711ed1e20aa4cc3972711ed1e20654cc3972711ed1e00c8) else (0x907e6c5a4836241200, 0x4cc3972711f506501f4cc3972711f41ed0654cc3972711f310901f4cc3972711f31090094cc3972711f21090d24cc3972711f210903e4cc3972711f01ed02f4cc3972711f010901f))) else (if block < 117 then (if block < 116 then (0x907e6c5a4836241200, 0x4cc3972711f910901f4cc3972711f91090124cc3972711f81090d24cc3972711f81090884cc3972711f61ed07b4cc3972711f51ed06e4cc3972711f510901f4cc3972711f510900d) else (0x907e6c5a4836241200, 0x4cc3972711fd10901f4cc3972711fd10901a4cc3972711fc1ed0c84cc3972711fb1ed0b34cc3972711fb10901f4cc3972711fb1090164cc3972711fb0aa01f4cc3972711fa1ed0aa)) else (if block < 118 then (0x907e6c5a4836241200, 0x4cc39727120501f01a4cc39727120501f0164cc39727120501f0124cc39727120501f00d4cc39727120501f0094cc39727120501f0054cc3972711fe1ed1094cc3972711fe10901f) else (if block < 119 then (0x907e6c5a4836241200, 0x4cc39727120512b01f4cc39727120510901f4cc3972712050fa01f4cc3972712050d201f4cc3972712050aa01f4cc39727120509001f4cc39727120506501f4cc39727120504501f) else (0x907e6c5a4836241200, 0x4cc3972712051ed06e4cc3972712051ed04a4cc3972712051ed02f4cc3972712051c701f4cc3972712051a901f4cc39727120518f01f4cc39727120516b01f4cc39727120514e01f))))) else (if block < 125 then (if block < 122 then (if block < 121 then (0x907e6c5a4836241200, 0x4cc3972712051ed1094cc3972712051ed0ec4cc3972712051ed0dc4cc3972712051ed0d74cc3972712051ed0c84cc3972712051ed0b34cc3972712051ed0954cc3972712051ed07b) else (0x907e6c5a4836241200, 0x4cc3972712161ed1094cc39727121510901f4cc3972712131ed1094cc3972712121ed1094cc3972712111ed02f4cc39727120d10901f4cc39727120a20501f4cc3972712051fe01f)) else (if block < 123 then (0x907e6c5a4836241200, 0x4cc3972712281ed1094cc3972712271ed0244cc3972712251ed1094cc3972712241ed1094cc3972712231ed02f4cc39727121a20501f4cc39727121a1ed0244cc39727121910901f) else (if block < 124 then (0x907e6c5a4836241200, 0x4cc39727123a10901f4cc3972712381ed1094cc3972712371ed1094cc3972712361ed02f4cc39727123210901f4cc39727122f20501f4cc39727122f1ed06e4cc39727122e1ed06e) else (0x907e6c5a4836241200, 0x4cc39727124b1ed1094cc39727124a1ed1094cc3972712491ed02f4cc39727123f20501f4cc39727123f1ed06e4cc39727123f1ed02a4cc39727123e10901f4cc39727123b1ed109)))) else (if block < 127 then (if block < 126 then (0x907e6c5a4836241200, 0x4cc39727125710900d4cc3972712570fa01f4cc3972712570aa01f4cc39727125706501f4cc39727125220501f4cc39727125210901f4cc39727124e1ed1094cc39727124d1ed02a) else (0x907e6c5a4836241200, 0x4cc39727125720501f4cc3972712571ed0b34cc3972712571ed06e4cc3972712571090954cc39727125710904a4cc39727125710901f4cc39727125710901a4cc397271257109016)) else (if block < 128 then (0x907e6c5a4836241200, 0x4cc39727126210901f4cc39727125f10901f4cc39727125d10901f4cc39727125c1090d24cc39727125c10901f4cc39727125910901f4cc39727125810901f4cc39727125725201f) else (if block < 129 then (0x907e6c5a4836241200, 0x4cc3972712661ed0b34cc39727126425701f4cc3972712641ed0b34cc3972712641ed0a14cc3972712641ed0954cc3972712641ed06e4cc3972712641ed05c4cc3972712641ed04a) else (0x907e6c5a4836241200, 0x4cc3972761ed1090aa4cc3972761ed10901f4cc3972761ed1090164cc3972741ed1090654cc3972741ed10901f4cc3972741ed10900d4cc39727126e20501f4cc39727126a1ed06e)))))) else (if block < 139 then (if block < 134 then (if block < 132 then (if block < 131 then (0x907e6c5a4836241200, 0x4cc39727b1ed1090654cc39727b1ed1090454cc39727b1ed1090314cc39727927120501f4cc3972791ed1090d24cc3972791ed10901a4cc3972791ed1090054cc3972791ed02e01f) else (0x907e6c5a4836241200, 0x4cc3972861ed1090904cc3972861ed1090814cc3972842711ed06e4cc3972831ed1090d24cc3972831ed10905c4cc3972811ed1090d24cc3972811ed10903e4cc39727f1ed109045)) else (if block < 133 then (0x907e6c5a4836241200, 0x4cc3972911ed1090d24cc39728f2711ed0b34cc39728e1ed1090d24cc39728e1ed1090a14cc39728b1ed1090d24cc39728b1ed1090884cc3972891ed1090904cc3972861ed1090aa) else (0x907e6c5a4836241200, 0x4cc3972932641ed0d24cc39729325c1090d24cc3972931ed1c71094cc3972931ed1090d24cc3972931ed02e01f4cc3972921ed1090d24cc3972921ed1090cd4cc3972912711ed0d2))) else (if block < 136 then (if block < 135 then (0x907e6c5a4836241200, 0x4cc39729d2711ed0454cc39729d2711ed02f4cc3972991ed1090d24cc3972961ed1090d24cc3972932911ed1094cc39729327120501f4cc3972932711ed0b34cc3972932711ed06e) else (0x907e6c5a4836241200, 0x4cc39729e2711ed04e4cc39729e2711ed02f4cc39729e1ed1c002f4cc39729d2711ed0d24cc39729d2711ed0cd4cc39729d2711ed0aa4cc39729d2711ed0904cc39729d2711ed065)) else (if block < 137 then (0x907e6c5a4836241200, 0x4cc39729e2831ed1094cc39729e2711ed0c84cc39729e2711ed0b84cc39729e2711ed0b34cc39729e2711ed0994cc39729e2711ed07b4cc39729e2711ed0734cc39729e2711ed06e) else (if block < 138 then (0x907e6c5a4836241200, 0x4cc3972a12711ed0c84cc3972a02711ed1094cc39729f27120501f4cc39729f2711ed1094cc39729f2711ed02f4cc39729f1ed1c71094cc39729e2921ed1094cc39729e28e1ed109) else (0x907e6c5a4836241200, 0x4cc3972a82711ed1094cc3972a72711ed1094cc3972a62711ed1094cc3972a52711ed1094cc3972a42711ed1094cc3972a32711ed1094cc3972a22711ed1094cc3972a12711ed109))))) else (if block < 144 then (if block < 141 then (if block < 140 then (0x907e6c5a4836241200, 0x4cc3972b12711ed06e4cc3972b12711ed02f4cc3972b12711ba0c84cc3972b11ed1c71094cc3972b02711ed0c84cc3972ae2711ed1094cc3972ad2711ed0cb4cc3972ad2711ed0b3) else (0x907e6c5a4836241200, 0x4cc3972b127b1ed1094cc3972b127120501f4cc3972b12711ed1094cc3972b12711ed0f84cc3972b12711ed0cb4cc3972b12711ed0c84cc3972b12711ed0b34cc3972b12711ed07b)) else (if block < 142 then (0x907e6c5a4836241200, 0x4cc3972bc2711ed1094cc3972bb2711ed1094cc3972bb2711ed0aa4cc3972bb2711ed0654cc3972b92711ed1094cc3972b62711ed1094cc3972b42711ed1094cc3972b32711ed109) else (if block < 143 then (0x907e6c5a4836241200, 0x4cc3972c42711ed0454cc3972c42711ed0314cc3972c32711ed1094cc3972c22711ed1094cc3972c02711ed1094cc3972bd2711ed1094cc3972bd2711ed0904cc3972bd2711ed045) else (0x907e6c5a4836241200, 0x4cc3972cd2711ed1094cc3972cc2711ed06e4cc3972c42711ed1094cc3972c42711ed0d24cc3972c42711ed0c84cc3972c42711ed0aa4cc3972c42711ed0904cc3972c42711ed065)))) else (if block < 146 then (if block < 145 then (0x907e6c5a4836241200, 0x4cc3972d72711090d24cc3972d72711090344cc3972d727110901f4cc3972d32711ed1094cc3972d22711ed1094cc3972d127110901f4cc3972d02711ed1094cc3972ce2711ed109) else (0x907e6c5a4836241200, 0x4cc3972f41ed1090454cc3972f41ed1090314cc3972f41ed10901f4cc3972ef2b11ed1094cc3972ef2ad1ed1094cc3972e21ed1090d24cc3972d92711ed1094cc3972d72711ed0c8)) else (if block < 147 then (0x907e6c5a4836241200, 0x4cc3972f42931ed1094cc3972f42051ed1094cc3972f41ed1090d24cc3972f41ed1090c84cc3972f41ed1090c24cc3972f41ed1090aa4cc3972f41ed1090904cc3972f41ed109065) else (if block < 148 then (0x907e6c5a4836241200, 0x4cc3972f42e21ed1094cc3972f42db1ed1094cc3972f42d72b11094cc3972f42c41ed1094cc3972f42b11ed1094cc3972f42b11ed0c84cc3972f42ad1ed1094cc3972f42a11ed109) else (0x907e6c5a4836241200, 0x4cc3972fc2711ed1094cc3972fb2711ed1094cc3972fa2711ed1094cc3972f92f41ed1094cc3972f92711ed1094cc3972f82711ed1094cc3972f72f41ed1094cc3972f42ec1ed109))))))))) else (if block < 224 then (if block < 186 then (if block < 167 then (if block < 158 then (if block < 153 then (if block < 151 then (if block < 150 then (0x907e6c5a4836241200, 0x4cc3973042711ed1094cc3973032711ed0c04cc3973032711ed0b34cc3973032711ed06e4cc3973002711ed1094cc3972ff2711ed1094cc3972fe2711ed1094cc3972fd2711ed109) else (0x907e6c5a4836241200, 0x4cc3973062711ed0b34cc3973062711ed07b4cc3973062711ed06e4cc3973062711ed02f4cc3973061ed1c71094cc3973052711ed0be4cc3973052711ed0aa4cc3973052711ed065)) else (if block < 152 then (0x907e6c5a4836241200, 0x4cc3973092711ed1094cc3973082711ed1094cc3973072711ed1094cc3973062f41ed1094cc39730627120501f4cc3973062711ed1094cc3973062711ed0c84cc3973062711ed0c0) else (0x907e6c5a4836241200, 0x4cc3973112711ed0384cc3973102711ed1094cc39730f2711ed1094cc39730e2711ed1094cc39730d2711ed1094cc39730c2711ed1094cc39730b2711ed1094cc39730a2711ed109))) else (if block < 155 then (if block < 154 then (0x907e6c5a4836241200, 0x4cc3973182711ed1094cc3973172711ed1094cc3973152711ed1094cc3973142711ed1094cc3973132711ed1094cc3973112711ed1094cc3973112711ed0904cc3973112711ed045) else (0x907e6c5a4836241200, 0x4cc3973322711ed02f4cc3973312711ed1094cc3973302f91ed1094cc3973301ed1090d24cc39732b3061ed1094cc39732b3031ed1094cc39731b2711ed1094cc39731a27110901f)) else (if block < 156 then (0x907e6c5a4836241200, 0x4cc3973372711ed1094cc3973362711ed1094cc3973352711ed1094cc3973342711ed1094cc3973332711ed1094cc3973322711ed1094cc3973322711ed0b84cc3973322711ed0b3) else (if block < 157 then (0x907e6c5a4836241200, 0x4cc39733c2711ed0b34cc39733c2711ed07b4cc39733c2711ed06e4cc39733c2711ed02f4cc39733c1ed1c71094cc39733b2711ed1094cc39733a2711ed1094cc3973392711ed109) else (0x907e6c5a4836241200, 0x4cc39733c2e21ed1094cc39733c28b1ed1094cc39733c2811ed1094cc39733c2791ed1094cc39733c27120501f4cc39733c2711ed1094cc39733c2711ed0c84cc39733c2711ed0b8))))) else (if block < 162 then (if block < 160 then (if block < 159 then (0x907e6c5a4836241200, 0x4cc3973422711ed1094cc3973412711ed1094cc3973402711ed1094cc39733f2711ed1094cc39733e2711ed1094cc39733d2711ed1094cc39733c3301ed1094cc39733c2f41ed109) else (0x907e6c5a4836241200, 0x4cc3973482711ed1094cc3973472711ed1094cc3973462711ed1094cc3973452711ed1094cc3973442711ed1094cc3973432711ed1094cc3973432711ed0aa4cc3973432711ed065)) else (if block < 161 then (0x907e6c5a4836241200, 0x4cc39734d2711ed0654cc39734d2711ed0454cc39734d2711ed03e4cc39734c2711ed1094cc39734b2711ed1094cc39734a2931ed1094cc39734a2711ed1094cc3973492711ed109) else (0x907e6c5a4836241200, 0x4cc3973531ed1090d24cc3973502711ed1094cc39734f2711ed1094cc39734e2711ed1094cc39734d2711ed1094cc39734d2711ed0d24cc39734d2711ed0aa4cc39734d2711ed090))) else (if block < 164 then (if block < 163 then (0x907e6c5a4836241200, 0x4cc3973582711ed1094cc3973572711090d24cc3973572711090414cc39735727110903e4cc39735727110901f4cc3973552711ed1094cc3973542711ed1094cc3973542051ed109) else (0x907e6c5a4836241200, 0x4cc3973652711ed1094cc3973642711ed1094cc3973612711ed1094cc3973602711ed1094cc39735f2711ed1094cc39735d2711ed1094cc39735b2711ed1094cc3973592711ed109)) else (if block < 165 then (0x907e6c5a4836241200, 0x4cc39736b1ed1c71094cc39736a27120501f4cc39736a2711ed0b34cc39736a1ed1c71094cc3973692711ed1094cc3973682711ed1094cc3973672711ed1094cc3973662711ed109) else (if block < 166 then (0x907e6c5a4836241200, 0x4cc39736b27f1ed1094cc39736b27120501f4cc39736b2711ed0f34cc39736b2711ed0cb4cc39736b2711ed0c04cc39736b2711ed0b34cc39736b2711ed06e4cc39736b2471ed0b3) else (0x907e6c5a4836241200, 0x4cc3973792711ed1094cc3973742711ed0af4cc3973701ed1c71094cc39736e2711ed0d24cc39736e2711ed0b34cc39736b32b1ed1094cc39736b2f41ed1094cc39736b2ef1ed109)))))) else (if block < 176 then (if block < 171 then (if block < 169 then (if block < 168 then (0x907e6c5a4836241200, 0x4cc3973852711a20654cc3973832711ed1094cc3973802711ed1094cc39737f2711ed1094cc39737e2711ed1094cc39737d2711ed1094cc39737b2711ed1094cc39737b2711ed0ac) else (0x907e6c5a4836241200, 0x4cc3973852711ed0b34cc3973852711ed0aa4cc3973852711ed07b4cc3973852711ed06e4cc3973852711ed0654cc3973852711ed0504cc3973852711ed02f4cc3973852711a20aa)) else (if block < 170 then (0x907e6c5a4836241200, 0x4cc3973882711ed0c84cc3973882711ed0aa4cc3973882711ed0654cc3973852711ed1004cc3973852711ed0f14cc3973852711ed0e24cc3973852711ed0c84cc3973852711ed0be) else (0x907e6c5a4836241200, 0x4cc3993972711ed1094cc3973952711ed1094cc39739227120501f4cc3973922711ed0b34cc39738e2711ed0aa4cc39738e2711ed0654cc39738d2711ed02f4cc39738b2711ed06e))) else (if block < 173 then (if block < 172 then (0x907e6c5a4836241200, 0x4cc39f2711ed1090d24cc39f2711ed10901f4cc39f2711ed10901a4cc39d3972711ed1094cc39b3972711ed1094cc39b2711ed1090654cc39b2711ed10901f4cc39b2711ed10900d) else (0x907e6c5a4836241200, 0x4cc3a13972711ed1094cc3a13062711ed1094cc3a12711ed1090aa4cc3a12711ed1090454cc3a12711ed1090164cc3a12711ed1090094cc3a12711ed0aa01f4cc39f3972711ed109)) else (if block < 174 then (0x907e6c5a4836241200, 0x4cc3aa2711ed0650454cc3a93972711ed1094cc3a73972711ed1094cc3a73972711ed0904cc3a73972711ed0654cc3a63972711ed1094cc3a63972711ed02f4cc3a139727120501f) else (if block < 175 then (0x907e6c5a4836241200, 0x4cc3aa3972711ed07b4cc3aa3972711ed0454cc3aa33c2711ed1094cc3aa2b12711ed1094cc3aa2711ed1090aa4cc3aa2711ed1090504cc3aa2711ed1090454cc3aa2711ed109031) else (0x907e6c5a4836241200, 0x4cc3af2711ed1090d24cc3af2711ed1090904cc3af2711ed1090884cc3ad3972711ed1094cc3ab3972711ed1094cc3ab3972711ed06e4cc3aa3972711ed1094cc3aa3972711ed090))))) else (if block < 181 then (if block < 178 then (if block < 177 then (0x907e6c5a4836241200, 0x4cc3b33972711ed1094cc3b33062711ed1094cc3b32711ed1090aa4cc3b32711ed1090814cc3b32711ed1090454cc3b32711ed1090384cc3b32711ed0aa0904cc3af3972711ed109) else (0x907e6c5a4836241200, 0x4cc3b83972711ed1094cc3b73972711ed1094cc3b63972711ed1094cc3b63972711ed0aa4cc3b63972711ed0454cc3b62711ed1090aa4cc3b62711ed1090454cc3b43972711ed109)) else (if block < 179 then (0x907e6c5a4836241200, 0x4cc3ba3972711ed1094cc3b93972711ed1094cc3b933c2711ed1094cc3b92b12711ed1094cc3b92711ed1090aa4cc3b92711ed1090a14cc3b92711ed1090454cc3b92711ed10903e) else (if block < 180 then (0x907e6c5a4836241200, 0x4cc3bf2711ed0aa0904cc3bf2711ed0aa0454cc3bf2711ed0aa01f4cc3bf2711ed0650454cc3be3972711ed1094cc3bd33c2711ed1094cc3bc3972711ed1094cc3bb3972711ed109) else (0x907e6c5a4836241200, 0x4cc3bf2b12711ed0454cc3bf2712051ed0454cc3bf2711ed1de0aa4cc3bf2711ed1a91094cc3bf2711ed14e1094cc3bf2711ed1090aa4cc3bf2711ed1090454cc3bf2711ed0d2045)))) else (if block < 183 then (if block < 182 then (0x907e6c5a4836241200, 0x4cc3bf3971ed1c71094cc3bf3852711ed0aa4cc3bf3852711ed0454cc3bf3662711ed1094cc3bf3432711ed1094cc3bf33c2711ed0454cc3bf30b2711ed1094cc3bf2bb2711ed109) else (0x907e6c5a4836241200, 0x4cc3bf3972711ed0954cc3bf3972711ed0904cc3bf3972711ed07b4cc3bf3972711ed06e4cc3bf3972711ed04a4cc3bf3972711ed0454cc3bf3972711ed0384cc3bf3972711ed02f)) else (if block < 184 then (0x907e6c5a4836241200, 0x4cc3bf39727120501f4cc3bf3972711ed1094cc3bf3972711ed0ec4cc3bf3972711ed0dc4cc3bf3972711ed0d74cc3bf3972711ed0c84cc3bf3972711ed0b34cc3bf3972711ed09d) else (if block < 185 then (0x907e6c5a4836241200, 0x4cc3c539727110901f4cc3c53971ed1090d24cc3c52711ed1090aa4cc3c52711ed1090454cc3bf3b62711ed1094cc3bf3973541ed1094cc3bf3972f41ed1094cc3bf39727125701f) else (0x907e6c5a4836241200, 0x4cc3d13972711ed1094cc3d03972711ed1094cc3cf2711ed1090aa4cc3cf2711ed1090454cc3cd3972711ed1094cc3cc3972711ed1094cc3cb39727110901f4cc3c93972711ed109))))))) else (if block < 205 then (if block < 195 then (if block < 190 then (if block < 188 then (if block < 187 then (0x907e6c5a4836241200, 0x4cc3da39727110901f4cc3d93972711ed0aa4cc3d93972711ed0654cc3d939727110901f4cc3d83972711ed1094cc3d73972711ed1094cc3d73971ed1c71094cc3d63971ed1090d2) else (0x907e6c5a4836241200, 0x4cc3df3972710aa01f4cc3df3972710a801f4cc3df39727106501f4cc3df3432711ed1094cc3df2bb2711ed1094cc3de39727110901f4cc3dd39727110901f4cc3da3972711090d2)) else (if block < 189 then (0x907e6c5a4836241200, 0x4cc3df3972711090d74cc3df3972711090b34cc3df39727110906e4cc3df39727110901f4cc3df3972711090124cc3df3972711090094cc3df3972710fa04a4cc3df3972710fa01f) else (0x907e6c5a4836241200, 0x4cc3df39736b2710b34cc3df3972711ed0c84cc3df3972711ed0b34cc3df3972711ed07e4cc3df3972711ed07b4cc3df3972711ed06e4cc3df3972711ed04e4cc3df3972711ed02f))) else (if block < 192 then (if block < 191 then (0x907e6c5a4836241200, 0x4cc3e239727110901f4cc3e23971ed1c71094cc3e22711ed1a91094cc3e22711ed14e1094cc3df3bf39727101f4cc3df3bf2711ed0454cc3df3b92711ed1094cc3df3aa2711ed109) else (0x907e6c5a4836241200, 0x4cc3e939733c1ed1094cc3e93971ed1090d24cc3e439733c1ed1094cc3e23bf39727101f4cc3e23973541ed1094cc3e239727120501f4cc3e23972711ed1094cc3e23972711ed04a)) else (if block < 193 then (0x907e6c5a4836241200, 0x4cc3fa3971ed1090454cc3fa3971ed10901f4cc3f739736b1ed1094cc3f739736a1ed1094cc3f73972051ed1094cc3f339727110901f4cc3ed39733c1ed1094cc3ed33c2711ed109) else (if block < 194 then (0x907e6c5a4836241200, 0x4cc3fa3972711ed0b34cc3fa3972051ed1094cc3fa3971ed1090d24cc3fa3971ed1090b34cc3fa3971ed1090aa4cc3fa3971ed1090a34cc3fa3971ed1090904cc3fa3971ed109065) else (0x907e6c5a4836241200, 0x4cc3fa3973321ed1094cc3fa3973211ed1094cc3fa3973061ed1094cc3fa3973031ed1094cc3fa3972df1ed1094cc3fa3972b11ed1094cc3fa3972ad1ed1094cc3fa3972931ed109))))) else (if block < 200 then (if block < 197 then (if block < 196 then (0x907e6c5a4836241200, 0x4cc3fa3f33971ed1094cc3fa3bf3971ed1094cc3fa3973711ed1094cc3fa39736e1ed1094cc3fa39736b1ed1094cc3fa39736b1ed0b34cc3fa39736a1ed1094cc3fa39733c1ed109) else (0x907e6c5a4836241200, 0x4cc4083851ed1090aa4cc4083851ed1090454cc4073972711ed0d24cc4073972711ed0a14cc4073971ed1090d24cc40439727110901f4cc4003973741ed1094cc3fd3fa3971ed109)) else (if block < 198 then (0x907e6c5a4836241200, 0x4cc40839736b1ed1094cc4083972931ed1094cc4083971ed1090d24cc4083971ed1090aa4cc4083971ed1090904cc4083971ed1090654cc4083971ed1090454cc4083971ed10903e) else (if block < 199 then (0x907e6c5a4836241200, 0x4cc40c3971ed10901f4cc40b3971ed1090d24cc4093971ed1090904cc4083f13971ed1094cc4083da3973851094cc4083bf3971ed1094cc4083973851ed0aa4cc4083973851ed065) else (0x907e6c5a4836241200, 0x4cc40f3971ed1090d24cc40f3971ed1090884cc40f3971ed10903e4cc40f3971ed10901a4cc40f3971ed1090054cc40f3971ed02e01f4cc40f3871ed1090d24cc40c3973921ed109)))) else (if block < 202 then (if block < 201 then (0x907e6c5a4836241200, 0x4cc40f3972831ed1094cc40f39727120501f4cc40f3972711ed0b34cc40f3972711ed06e4cc40f3971ed1c71094cc40f3971ed1091004cc40f3971ed1090f14cc40f3971ed1090e2) else (0x907e6c5a4836241200, 0x4cc40f39735733c1094cc40f39734a1ed1094cc40f39733c1ed1094cc40f3972f91ed1094cc40f3972f41ed1094cc40f3972db1ed1094cc40f3972921ed1094cc40f39728e1ed109)) else (if block < 203 then (0x907e6c5a4836241200, 0x4cc40f3fa3971ed1094cc40f3ed3971ed1094cc40f3e43971ed1094cc40f3b92711ed1094cc40f3b91ed1090d24cc40f39737b1ed1094cc40f3973711ed1094cc40f39735d1ed109) else (if block < 204 then (0x907e6c5a4836241200, 0x4cc4143972711ed1094cc4133fa3971ed1094cc4133972711ed04e4cc4133972711ed02f4cc41139734a1ed1094cc4113971ed1090d24cc40f4073971ed0d24cc40f4023971ed109) else (0x907e6c5a4836241200, 0x4cc41a3972711ed1094cc4193972711ed1094cc4183972711ed1094cc41639733c1ed1094cc4163972f41ed1094cc4163972711ed1094cc4163971ed1090d24cc4153972711ed109)))))) else (if block < 214 then (if block < 209 then (if block < 207 then (if block < 206 then (0x907e6c5a4836241200, 0x4cc42d2711ed1090454cc42b3972711ed1094cc42939727110901f4cc4213fa3971ed1094cc4203972711ed1094cc41f3972711ed1094cc41d3972711ed1094cc41c3972711ed109) else (0x907e6c5a4836241200, 0x4cc42e2711ed0aa01f4cc42e2711ed0650454cc42e2711ed0500454cc42d3972711ed09d4cc42d3972711ed0904cc42d3972711ed0454cc42d30b2711ed1094cc42d2711ed1090aa)) else (if block < 208 then (0x907e6c5a4836241200, 0x4cc42e2711ed10907b4cc42e2711ed1090454cc42e2711ed1090384cc42e2711ed1090164cc42e2711ed1090094cc42e2711ed0aa09d4cc42e2711ed0aa0904cc42e2711ed0aa045) else (0x907e6c5a4836241200, 0x4cc42e2711ed1de0aa4cc42e2711ed1a91094cc42e2711ed14e1094cc42e2711ed1090f14cc42e2711ed1090dc4cc42e2711ed1090be4cc42e2711ed1090aa4cc42e2711ed109081))) else (if block < 211 then (if block < 210 then (0x907e6c5a4836241200, 0x4cc42e3972711ed0564cc42e3972711ed02f4cc42e3971ed1c71094cc42e3662711ed1094cc42e3432711ed1094cc42e30b2711ed1094cc42e3062711ed1094cc42e2bb2711ed109) else (0x907e6c5a4836241200, 0x4cc42e3aa2711ed1094cc42e3972f41ed1094cc42e39727120501f4cc42e3972711ed1094cc42e3972711ed0c84cc42e3972711ed0b34cc42e3972711ed07b4cc42e3972711ed06e)) else (if block < 212 then (0x907e6c5a4836241200, 0x4cc4323972711ed1094cc4322711ed10901f4cc4303972711ed1094cc42e42d2711ed0454cc42e41f3971ed1094cc42e3fa3971ed1094cc42e3bf2711ed0454cc42e3b92711ed109) else (if block < 213 then (0x907e6c5a4836241200, 0x4cc43842e2711ed1094cc4383972711ed1094cc4382711ed1090454cc4363972711ed1094cc4362711ed1090aa4cc4362711ed1090454cc4353972711ed1094cc4333972711ed109) else (0x907e6c5a4836241200, 0x4cc43b2711ed1090d24cc43b2711ed1090aa4cc43b2711ed1090904cc43b2711ed1090814cc43b2711ed1090654cc43b2711ed1090454cc43b2711ed10901f4cc4393972711ed109))))) else (if block < 219 then (if block < 216 then (if block < 215 then (0x907e6c5a4836241200, 0x4cc43b41c2711ed1094cc43b3bf2711ed1094cc43b3972711ed1094cc43b33c2711ed1094cc43b3062711ed1094cc43b2bb2711ed1094cc43b2b12711ed1094cc43b2712051ed109) else (0x907e6c5a4836241200, 0x4cc43f3972711ed0aa4cc43f3972711ed0654cc43f3972711ed0504cc43f2711ed1090aa4cc43f2711ed1090454cc43e3972711ed1094cc43d3972711ed1094cc43b42e2711ed109)) else (if block < 217 then (0x907e6c5a4836241200, 0x4cc4453972711ed1094cc4443972711ed1094cc4433fa3971ed1094cc4433972711ed0b34cc43f43b2711ed1094cc43f42e2711ed0aa4cc43f41f3971ed1094cc43f3972711ed109) else (if block < 218 then (0x907e6c5a4836241200, 0x4cc4482711ed1090d24cc4482711ed1090aa4cc4482711ed1090904cc4482711ed10906e4cc4482711ed1090654cc4482711ed1090544cc4482711ed1090454cc4463972711ed109) else (0x907e6c5a4836241200, 0x4cc44e3972711ed1094cc44d43b2711ed1094cc44c3972711ed0564cc44b3972711ed1094cc4493972711ed1094cc4492712051ed1094cc4483bf2711ed1094cc4483972711ed06e)))) else (if block < 221 then (if block < 220 then (0x907e6c5a4836241200, 0x4cc4524162711ed1094cc45233c2711ed1094cc4522f92711ed1094cc4522712051ed1094cc4522711ed1090d24cc4522711ed10909b4cc4522711ed1090884cc4522711ed10901f) else (0x907e6c5a4836241200, 0x4cc45b3972711ed1094cc45a3972711ed1094cc4593972711ed1094cc4593972711ed0994cc4593972711ed02f4cc4583972711ed1094cc4574163971ed1094cc45740f3971ed109)) else (if block < 222 then (0x907e6c5a4836241200, 0x4cc4652bb2711ed1094cc4643972711ed1094cc4633971ed1090d24cc4613972711ed1094cc4603972711ed1094cc45e3972711ed1094cc45d3972711ed1094cc45c3972711ed109) else (if block < 223 then (0x907e6c5a4836241200, 0x4cc4653971ed1090e24cc4653971ed1090d24cc4653971ed1090884cc4653971ed10903e4cc4653971ed10901a4cc4653971ed1090054cc4653971ed02e01f4cc46533c31d1ed109) else (0x907e6c5a4836241200, 0x4cc4653972711ed0b34cc4653972711ed0994cc4653972711ed07b4cc4653972711ed06e4cc4653972711ed02f4cc4653971ed1c71094cc4653971ed1091004cc4653971ed1090f1)))))))) else (if block < 261 then (if block < 242 then (if block < 233 then (if block < 228 then (if block < 226 then (if block < 225 then (0x907e6c5a4836241200, 0x4cc4653972f41ed1094cc4653972db1ed1094cc4653972921ed1094cc46539728e1ed1094cc4653972831ed1094cc46539727120501f4cc4653972711ed1094cc4653972711ed0c8) else (0x907e6c5a4836241200, 0x4cc4653fa3971ed1094cc46539737b1ed1094cc4653973711ed1094cc46539735d1ed1094cc46539735733c1094cc46539734a1ed1094cc46539733c1ed1094cc4653972f91ed109)) else (if block < 227 then (0x907e6c5a4836241200, 0x4cc46d3972711ed1094cc46b3972711ed1094cc46a3972711ed1094cc4693972711ed1094cc4693971ed10901f4cc4663972711ed1094cc4654573971ed1094cc46543b2711ed109) else (0x907e6c5a4836241200, 0x4cc4743972711ed1094cc4723972711ed1094cc4723971ed1090454cc4714653971ed1094cc4713972711ed1094cc46f3972711ed1094cc46f3971ed1090d24cc46e3972711ed109))) else (if block < 230 then (if block < 229 then (0x907e6c5a4836241200, 0x4cc47a3971ed1090884cc47a3971ed1090654cc47a3971ed1090454cc47a3971ed10901f4cc47a2bb2711ed1094cc4783972711ed1094cc4773972711ed1094cc4753972711ed109) else (0x907e6c5a4836241200, 0x4cc47a3972b11ed1094cc47a3972a31ed1094cc47a3972931ed1094cc47a3972711ed1094cc47a3972051ed1094cc47a3971ed1090d24cc47a3971ed1090aa4cc47a3971ed109090)) else (if block < 231 then (0x907e6c5a4836241200, 0x4cc47a42e3971ed1094cc47a41c3971ed1094cc47a40f3971ed1094cc47a3bf3971ed1094cc47a39736b1ed1094cc47a39733c1ed1094cc47a3973061ed1094cc47a3972bb1ed109) else (if block < 232 then (0x907e6c5a4836241200, 0x4cc47f3972711ed05c4cc47f3971ed1090d24cc47e3972711ed1094cc47d3972711ed1094cc47a4653971ed1094cc47a45c3971ed1094cc47a43b3971ed1094cc47a43b2711ed109) else (0x907e6c5a4836241200, 0x4cc4813972711ed1094cc48039727110901f4cc47f47a3971ed1094cc47f4653971ed0d24cc47f3972711ed1094cc47f3972711ed0d24cc47f3972711ed0aa4cc47f3972711ed065))))) else (if block < 237 then (if block < 235 then (if block < 234 then (0x907e6c5a4836241200, 0x4cc4883971ed1090aa4cc4883971ed1090904cc4883971ed10906e4cc4883971ed1090654cc4883971ed10905e4cc4883971ed1090454cc4833972711ed1094cc4823972711ed109) else (0x907e6c5a4836241200, 0x4cc4884593971ed1094cc4883bf3971ed1094cc48839736b1ed1094cc48839731c1ed1094cc4883973031ed1094cc4883972931ed1094cc4883972711ed06e4cc4883971ed1090d2)) else (if block < 236 then (0x907e6c5a4836241200, 0x4cc4913972711ed1094cc4903972711ed1094cc48f3972711ed1094cc48e47a3971ed1094cc48d39727110901f4cc48b3972711ed1094cc4893972711ed1094cc4893972051ed109) else (0x907e6c5a4836241200, 0x4cc49c4653971ed1094cc49c3972711ed1094cc4993972711ed1094cc4983972711ed1094cc4953972711ed1094cc49339733c1ed1094cc4933972711ed1094cc4933971ed1090d2))) else (if block < 239 then (if block < 238 then (0x907e6c5a4836241200, 0x4cc4a339727110901f4cc4a33971ed1c71094cc4a23972711ed1094cc4a13972711ed1094cc4a03972711ed1094cc49f3972711ed1094cc49e3972711ed1094cc49d3972711ed109) else (0x907e6c5a4836241200, 0x4cc4a83972710fa0954cc4a83972710fa01f4cc4a83972710aa01f4cc4a839727106501f4cc4a839727106301f4cc4a83971ed1c71094cc4a339727120501f4cc4a33972711ed095)) else (if block < 240 then (0x907e6c5a4836241200, 0x4cc4a83972711ed0b34cc4a83972711ed06e4cc4a83972711090d74cc4a83972711090b34cc4a839727110906e4cc4a839727110901f4cc4a83972711090124cc4a8397271109009) else (if block < 241 then (0x907e6c5a4836241200, 0x4cc4a847a3971ed1094cc4a83fa3971ed1094cc4a83bf39727101f4cc4a839736b2710b34cc4a83972f41ed1094cc4a83972ef1ed1094cc4a839727120501f4cc4a83972711ed0cb) else (0x907e6c5a4836241200, 0x4cc4af3971ed1c71094cc4ae39727110901f4cc4ad47a3971ed1094cc4ad3972711090d24cc4ad39727110901f4cc4aa39727110901f4cc4a939727110901f4cc4a84a339727101f)))))) else (if block < 251 then (if block < 246 then (if block < 244 then (if block < 243 then (0x907e6c5a4836241200, 0x4cc4bc3972711ed1094cc4b93972711ed1094cc4b83972711ed1094cc4b839727110901f4cc4b83971ed1090d24cc4b63972711ed1094cc4b439727110901f4cc4b13971ed1090d2) else (0x907e6c5a4836241200, 0x4cc4c03972711ed02f4cc4c03852711ed0454cc4c02bb2711ed1094cc4c02b12711ed0454cc4c02b02711ed0454cc4bf3972711ed1094cc4be3972711ed1094cc4bd3972711ed109)) else (if block < 245 then (0x907e6c5a4836241200, 0x4cc4c03972711ed09d4cc4c03972711ed0954cc4c03972711ed0904cc4c03972711ed07b4cc4c03972711ed06e4cc4c03972711ed04a4cc4c03972711ed0454cc4c03972711ed038) else (0x907e6c5a4836241200, 0x4cc4c03fa3971ed1094cc4c03bf2711ed0454cc4c039727125701f4cc4c03972711ed0ec4cc4c03972711ed0dc4cc4c03972711ed0d74cc4c03972711ed0c84cc4c03972711ed0b3))) else (if block < 248 then (if block < 247 then (0x907e6c5a4836241200, 0x4cc4c43972711ed0904cc4c43972711ed0454cc4c33972711ed0b34cc4c04a839727101f4cc4c047a3971ed1094cc4c043b2711ed1094cc4c042e2711ed0454cc4c042d2711ed045) else (0x907e6c5a4836241200, 0x4cf4cc3972711ed1094ce4cc3972711ed1094cc4ca3972711ed1094cc4c939727120501f4cc4c73972711ed02f4cc4c53972711ed0aa4cc4c53972711ed0454cc4c43972711ed0c8)) else (if block < 249 then (0x907e6c5a4836241200, 0x4d34cc2b32711ed1094d33972711ed1090904d33972711ed1090654d33972711ed1090124d33972711ed10900d4d33972711ed06501f4d24cc3972711ed1094d14cc3972711ed109) else (if block < 250 then (0x907e6c5a4836241200, 0x4d44cc40f3971ed1094d34cc4693971ed1094d34cc4322711ed1094d34cc39727120501f4d34cc3972711ed1094d34cc3972711ed0aa4d34cc3972711ed06e4d34cc3972711ed065) else (0x907e6c5a4836241200, 0x4d83972711ed1090384d83972711ed1090314d83972711ed0650454d82b12711ed1090454d74cc3972711ed1094d54cc3972711ed1094d54cc3972711ed02f4d44cc4653971ed109))))) else (if block < 256 then (if block < 253 then (if block < 252 then (0x907e6c5a4836241200, 0x4d84cc3972711ed07b4d84cc3972711ed0654d84cc2bb2711ed1094d84cc2b12711ed1094d83973062711ed1094d83972b12711ed1094d83972711ed1090904d83972711ed109065) else (0x907e6c5a4836241200, 0x4dc4cc3972711ed0654dc3972711ed1090904dc3972711ed1090654d94cc3972711ed1094d84cc4723971ed1094d84cc42e2711ed1094d84cc3972711ed1094d84cc3972711ed0aa)) else (if block < 254 then (0x907e6c5a4836241200, 0x4e03972711ed1090814e03972711ed1090654e03972711ed1090504e03972711ed0aa0904df4cc3972711ed1094dd4cc3972711ed1094dc4cc3972711ed1094dc4cc3972711ed090) else (if block < 255 then (0x907e6c5a4836241200, 0x4e14cc3972711ed0b34e04cc43b2711ed1094e04cc42e2711ed1094e04cc3972711ed1094e04cc2b12711ed1094e042e3972711ed1094e042e2711ed1090aa4e03972711ed109090) else (0x907e6c5a4836241200, 0x4e44653971ed1090d24e43972711ed1090904e43972711ed1090884e43972711ed1090654e43972711ed10905c4e34cc3972711ed1094e24cc3972711ed1094e14cc3972711ed109)))) else (if block < 258 then (if block < 257 then (0x907e6c5a4836241200, 0x4e74cc3972711ed1094e64cc3972711ed1094e54cc3972711ed1094e44cc47a3971ed1094e44cc4653971ed1094e44cc40f3971ed1094e44cc3972711ed1094e44653972711ed109) else (0x907e6c5a4836241200, 0x4e93972711ed1090904e93972711ed1090654e93972711ed0aa0904e93972711ed0900654e93972711671090654e92bb2711ed1090904e92bb2711ed1090654e84cc3972711ed109)) else (if block < 259 then (0x907e6c5a4836241200, 0x4e943b2711ed1090904e943b2711ed1090654e94363972711ed1094e93bf3972711ed0904e939730e2711ed1094e93972bd2711ed1094e93972711ed18f1094e93972711ed16b109) else (if block < 260 then (0x907e6c5a4836241200, 0x4e94cc2bb2711ed0aa4e94cc2bb2711ed0654e94cc2b12711ed0aa4e94c03972711ed0904e94c03972711ed0654e947a3971ed1090904e947a3971ed1090654e946f3972711ed109) else (0x907e6c5a4836241200, 0x4e94cc3972711ed0654e94cc3972711ed0504e94cc3972711ed02f4e94cc3972711670654e94cc3971ed1c71094e94cc35f2711ed1094e94cc2cd2711ed1094e94cc2bb2711ed109))))))) else (if block < 280 then (if block < 270 then (if block < 265 then (if block < 263 then (if block < 262 then (0x907e6c5a4836241200, 0x4e94cc3972711ed0f14e94cc3972711ed0e24e94cc3972711ed0c84e94cc3972711ed0be4e94cc3972711ed0b34e94cc3972711ed0aa4e94cc3972711ed07b4e94cc3972711ed06e) else (0x907e6c5a4836241200, 0x4e94cc43b2711ed0654e94cc42e2711ed0aa4e94cc3fa3971ed1094e94cc3bf2711ed0aa4e94cc3972f41ed1094e94cc39727120501f4e94cc3972711ed1094e94cc3972711ed100)) else (if block < 264 then (0x907e6c5a4836241200, 0x4e94cc47a43b1ed1094e94cc47a3971ed1094e94cc47a3971ed0aa4e94cc47a3971ed0654e94cc47a2bb1ed1094e94cc4492711ed1094e94cc43b2711ed1094e94cc43b2711ed0aa) else (0x907e6c5a4836241200, 0x4ef4cc3972711ed1094ee4cc3972711ed1094ed4cc3972711ed0684ec4cc3972711ed1094ea4cc3972711ed0674e94dc3972711ed1094e94cc4ad47a3971094e94cc4893971ed109))) else (if block < 267 then (if block < 266 then (0x907e6c5a4836241200, 0x4f74cc3972711ed06e4f74cc3972711ed0654f74cc3972711ed0454f64cc3972711ed1094f54cc3972711ed1094f54cc3971ed1c71094f34cc3972711ed1094f24cc3972711ed109) else (0x907e6c5a4836241200, 0x4f94cc2cc2711ed06e4f94cc2bb2711ed1094f93972711ed18e06e4f84cc3972711ed0aa4f84cc3972711ed0654f74cc3972711ed0d24f74cc3972711ed0aa4f74cc3972711ed090)) else (if block < 268 then (0x907e6c5a4836241200, 0x4f94cc3972711ed0b34f94cc3972711ed07e4f94cc3972711ed07b4f94cc3972711ed0734f94cc3972711ed06e4f94cc3972711ed02f4f94cc39727119f06e4f94cc3972211ed06e) else (if block < 269 then (0x907e6c5a4836241200, 0x4f94cc43b2711ed1094f94cc3fa3971ed1094f94cc3df39727106e4f94cc39732b1ed1094f94cc3972891ed1094f94cc3972711ed0e44f94cc3972711ed0c84f94cc3972711ed0c0) else (0x907e6c5a4836241200, 0x4fa4cc2bb2711ed1094fa3972711ed18f1094fa3972711ed16b1094f94cc4a839727106e4f94cc4883df3971094f94cc4883971ed06e4f94cc47a3971ed1094f94cc4482711ed06e))))) else (if block < 275 then (if block < 272 then (if block < 271 then (0x907e6c5a4836241200, 0x4fa4cc47a3971ed1094fa4cc4492711ed1094fa4cc43b2711ed1094fa4cc39727120501f4fa4cc3972711ed1094fa4cc3972711ed06e4fa4cc3971ed1c71094fa4cc2cd2711ed109) else (0x907e6c5a4836241200, 0x5014cc39727110908b5014cc3972711090885014cc39727110901f4fd4cc4653971ed1094fd4653972711ed1094fb4cc4653971ed1094fb4cc40f3971ed1094fa4cc4893971ed109)) else (if block < 273 then (0x907e6c5a4836241200, 0x5054cc4653971ed1095054cc4593971ed1095054cc40f3971ed1095054cc3971ed1090d25034cc4a83971ed1095034cc4a33971ed1095034cc3972051ed1095014cc3972711090d2) else (if block < 274 then (0x907e6c5a4836241200, 0x5094cc3972711ed06e5094cc3971ed1c71095094cc2f42db1ed10950940f3973221ed10950940f3972e21ed1095084cc3972931ed1095074cc3972711ed0d25074cc3972711ed088) else (0x907e6c5a4836241200, 0x5094cc3973301ed1095094cc3972f41ed1095094cc3972e21ed1095094cc39728b1ed1095094cc3972811ed1095094cc3972791ed1095094cc39727120501f5094cc3972711ed0b3)))) else (if block < 277 then (if block < 276 then (0x907e6c5a4836241200, 0x5094cc4524161ed1095094cc45240f1ed1095094cc4163971ed1095094cc40f3971ed1095094cc40f2db1ed1095094cc3fa3971ed1095094cc3e93971ed1095094cc3af2711ed109) else (0x907e6c5a4836241200, 0x5094fd4cc3971ed1095094e43972711ed1095094cc49c3971ed1095094cc4933971ed1095094cc47a3971ed1095094cc4654521ed1095094cc4653971ed1095094cc4652db1ed109)) else (if block < 278 then (0x907e6c5a4836241200, 0x5113973062711ed1095113972b12711ed10950d4cc3972711ed10950c4cc3972711ed07350c4cc3972711ed06e50c4cc3972711ed02f50a4cc47a3971ed1095095014cc465397109) else (if block < 279 then (0x907e6c5a4836241200, 0x5164cc3972711ed1095154cc3972711ed1095144cc3972711ed1095114cc42e2711ed1095114cc3972711ed1095114cc3062711ed1095114cc2b12711ed10951142e3972711ed109) else (0x907e6c5a4836241200, 0x51a4cc3971ed1090aa51a4cc3971ed10909051a4cc3971ed10908151a4cc3971ed10907b51a4cc3971ed10907551a4cc3971ed10906551a4cc3971ed10904551a4cc3971ed10901f)))))) else (if block < 289 then (if block < 284 then (if block < 282 then (if block < 281 then (0x907e6c5a4836241200, 0x51a4cc3973061ed10951a4cc3972f91ed10951a4cc3972b11ed10951a4cc3972931ed10951a4cc3972711ed10951a4cc3972711ed07b51a4cc3972051ed10951a4cc3971ed1090d2) else (0x907e6c5a4836241200, 0x51a4cc4a83971ed10951a4cc4653971ed10951a4cc42e3971ed10951a4cc4163971ed10951a4cc40f3971ed10951a4cc3bf3971ed10951a4cc39736b1ed10951a4cc39733c1ed109)) else (if block < 283 then (0x907e6c5a4836241200, 0x5204cc3972711ed10951e4e94cc3971ed10951e4cc3bf3971ed10951e4cc3972711ed10951c4cc3972711ed10951a5144cc3971ed10951a5094cc3971ed10951a4e94cc3971ed109) else (0x907e6c5a4836241200, 0x52e4cc3971ed1090d252e4cc33c2711ed10952e4cc2b12711ed10952e4cc2a12711ed10952a4cc3972711ed1095294cc3972711ed1095274cc3972711ed10952051a4cc3971ed109))) else (if block < 286 then (if block < 285 then (0x907e6c5a4836241200, 0x52f4cc3972711ed10952e51a4cc3971ed10952e5094cc3971ed10952e4cc46533c1ed10952e4cc42e2711ed10952e4cc4162711ed10952e4cc39733c1ed10952e4cc3972711ed109) else (0x907e6c5a4836241200, 0x5353972f92711ed1095353972b12711ed1095353972a12711ed1095344cc3972711ed1095334cc3972711ed1095324cc3972711ed1095314cc47a3971ed1095314cc3972711ed109)) else (if block < 287 then (0x907e6c5a4836241200, 0x5364cc3972711ed10953551a4cc3971ed1095354cc4653971ed1095354cc40f3971ed1095354cc3972711ed10953546539733c1ed1095354653972711ed1095353973062711ed109) else (if block < 288 then (0x907e6c5a4836241200, 0x5404cc3972711ed0b353f4cc39727110901f53b51a4cc3971ed10953b4cc3972711090d253b4cc39727110908453b4cc39727110901f5384cc3972711ed1095374cc3972711ed109) else (0x907e6c5a4836241200, 0x5454cc3972711ed0815454cc3972711ed07b5454cc3972711ed0655454cc3972711ed0455444cc3972711ed1095434cc3972711ed1095424cc3972711ed1095404cc3fa3971ed109))))) else (if block < 294 then (if block < 291 then (if block < 290 then (0x907e6c5a4836241200, 0x5474cc3972711ed0aa5474cc3972711ed0655464cc3bf2711ed1095464cc3972711ed0905464cc3972711ed0455454cc3972711ed0d25454cc3972711ed0aa5454cc3972711ed090) else (0x907e6c5a4836241200, 0x5483973062711ed07b5483972f42b11ed1095483972bd2711ed1095483972b12711ed1095483972b12711ed0c85483972b12711ed07b5483062b12711ed1095474e93972711ed109)) else (if block < 292 then (0x907e6c5a4836241200, 0x5484cc2b12711ed1095484cc2b12711ed0c85484cc2b12711ed07b5484933972711ed10954842e3062711ed10954842e2b12711ed10954839730e2711ed1095483973062711ed109) else (if block < 293 then (0x907e6c5a4836241200, 0x5484cc3972711ed06e5484cc3972711ed02f5484cc39727117c07b5484cc3971ed1c71095484cc37b2711ed1095484cc35d2711ed1095484cc2f42b11ed1095484cc2bb2711ed109) else (0x907e6c5a4836241200, 0x5484cc3972861ed1095484cc39727120501f5484cc3972711ed1095484cc3972711ed0e75484cc3972711ed0c85484cc3972711ed0b35484cc3972711ed07e5484cc3972711ed07b)))) else (if block < 296 then (if block < 295 then (0x907e6c5a4836241200, 0x5484cc47a3971ed1095484cc43b2711ed1095484cc42e2711ed1095484cc42e2711ed07b5484cc3fa3971ed1095484cc3b32711ed1095484cc3a12711ed1095484cc3972f41ed109) else (0x907e6c5a4836241200, 0x54851a4cc3971ed10954851a4cc3971ed07b54851a4cc2b11ed10954851a3973061ed10954851a3972b11ed1095485114cc2711ed1095485113972711ed1095484e03972711ed109)) else (if block < 297 then (0x907e6c5a4836241200, 0x54b4cc2bb2711ed10954b39730e2711ed10954b3972bd2711ed10954a4cc3972711ed1095494cc3972711ed10954853b51a4cc39710954851e4cc3971ed10954851a4cc42e1ed109) else (if block < 298 then (0x907e6c5a4836241200, 0x54c4cc3972711ed07b54c4cc3972711ed06e54b51e4cc3971ed10954b51a4cc3971ed10954b4cc47a3971ed10954b4cc43b2711ed10954b4cc3972711ed10954b4cc3972711ed07b) else (0x4836241200, 0x55351a4cc3971ed1095524cc3fa3971ed10954d4cc3972711ed10954c4cc3972711ed07e))))))))))
private def precedingKey (i : Nat) : Nat := readVariable precedingKeyBlocks 2 i
def preceding : IndexedLayer := ⟨2388, fun i => unpackKey wordDictionary 8 (precedingKey i), fun _ => [], fun _ => 0⟩

private def f6KeyBlocks (_block : Nat) : Nat :=
  0x4cc3972711ed1090900654cc3972711ed1de1090450000004cc39727120501f
private def f6Key (i : Nat) : Nat := readPacked f6KeyBlocks 21 i
private def f6CutsBlocks (_block : Nat) : Nat :=
  0x2d670000000081000421ce7d4002000800000224468
private def f6Cuts (i : Nat) : Nat := readPacked f6CutsBlocks 19 i
private def f6MovesBlocks (_block : Nat) : Nat × Nat :=
  (0xd70c80c0000, 0x52940614071053918fa1c2134a925d94971233138111ed144891e9127591f2132311e493b8903811dd143a11dc900e129311dd901112fd102b11dc11f5902091de100b122691db900c900a900013de11d693e611d612aa91d712b411d5920491d7920a11d511e41024d01f9)
private def f6Moves (i : Nat) : Nat := readVariable f6MovesBlocks 3 i
def level6 : IndexedLayer := ⟨3, fun i => unpackKey wordDictionary 8 (f6Key i), fun i => readCuts cutDictionary (f6Cuts i), f6Moves⟩

def exampleFuel : Nat := 6
def exampleLayer : IndexedLayer := level6
def exampleEdges : List Nat := [48, 2, 4]

end Certificate46868.IndexedSearch.Pin2


namespace Certificate46868.IndexedSearch.Pin2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem denseExample : checkBlock (checkRow goal (actions ConcreteSymmetries.pin2Perms)
    preceding exampleLayer exampleFuel) 0 1 = true := by
  decide +kernel
end Certificate46868.IndexedSearch.Pin2
