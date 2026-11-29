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


namespace Certificate46868.Pin0

def goal : W := 358045567
def cuts : List Cut := [⟨28, 29⟩, ⟨18, 19⟩, ⟨17, 21⟩, ⟨28, 30⟩, ⟨3, 11⟩, ⟨6, 7⟩, ⟨22, 30⟩, ⟨3, 7⟩, ⟨5, 7⟩, ⟨9, 25⟩, ⟨26, 30⟩, ⟨14, 30⟩, ⟨17, 25⟩, ⟨12, 13⟩, ⟨17, 19⟩, ⟨25, 26⟩, ⟨3, 19⟩, ⟨11, 26⟩, ⟨4, 21⟩, ⟨5, 29⟩, ⟨9, 13⟩, ⟨10, 11⟩, ⟨5, 23⟩, ⟨20, 23⟩, ⟨10, 27⟩, ⟨21, 28⟩, ⟨9, 11⟩, ⟨1, 7⟩, ⟨1, 21⟩, ⟨24, 29⟩, ⟨7, 22⟩, ⟨25, 28⟩, ⟨3, 27⟩, ⟨9, 27⟩, ⟨13, 14⟩, ⟨10, 30⟩, ⟨20, 30⟩, ⟨24, 30⟩, ⟨1, 13⟩, ⟨2, 11⟩, ⟨5, 13⟩, ⟨8, 11⟩, ⟨20, 21⟩, ⟨24, 25⟩, ⟨1, 11⟩, ⟨2, 7⟩, ⟨3, 23⟩, ⟨5, 21⟩, ⟨6, 23⟩, ⟨6, 30⟩, ⟨7, 14⟩, ⟨11, 14⟩, ⟨12, 30⟩, ⟨13, 28⟩, ⟨14, 15⟩, ⟨16, 25⟩, ⟨17, 29⟩, ⟨21, 22⟩, ⟨24, 27⟩, ⟨26, 27⟩]
def terminalCuts : List Cut := [⟨24, 25⟩, ⟨5, 7⟩, ⟨5, 13⟩, ⟨14, 15⟩, ⟨3, 19⟩, ⟨14, 30⟩, ⟨22, 30⟩, ⟨19, 22⟩, ⟨5, 21⟩, ⟨3, 11⟩, ⟨19, 28⟩]

def layer3 : StateTree :=
  (.branch 0x1555f555f377737770fff0fff0000ffff (.branch 0x1555755573f3f3f3f03ff03ff0000ffff (.branch 0x1555555553f3f3f3f03ff03ff0003ffff (.branch 0x1555555553333ffff0fff0fff000f333f .empty .empty) .empty) (.branch 0x1555757573f3f3f3f00ff00ff0000ffff .empty .empty)) (.branch 0x1575757573d3d3d3d00ff00ff0000ffff (.branch 0x15757575715153f3f00ff00ff0000ffff .empty .empty) (.branch 0x1777777775f5f5f5f15ff15ff0000ffff .empty .empty)))
def layer4 : StateTree :=
  (.branch 0x155555555333333770f0f0f0f00ffffff000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000efff (.branch 0x155555555333333330f0f0f0f00ee00ee0000eeee (.branch 0x15555555533333333050f0f0f00ffffff000000ff (.branch 0x155555500333333770f0f0f0f00ff00ff0000ffff (.branch 0x155545554333333330f0f0f0f00ff00ff0000ffff (.branch 0x155545454333333330f0f0f0f00ff00ff0000ffff (.branch 0x1333333332aaaaaaa0f0f0f0f00ff00ff0000ffff (.branch 0x133333333155555550f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x155545554333333330f0f0f0f00ff00ff0000fffc .empty .empty)) (.branch 0x155550000333377770f0f5f5f00ff00ff0000ffff (.branch 0x155545555333333330f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x155555050333377770f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x15555555511ff11ff0f0f0f0f00cccccc0000ffff (.branch 0x1555555503333333f0f0f0f0f00ff00ff0000ffff (.branch 0x155555544333333330f0f0f0f00ffffff000000ff .empty .empty) (.branch 0x155555554333333330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x1555555551f1f1f1f00ff00ff00cccccc0000ffff (.branch 0x155555555133313330f0f0f0f00ff00ff00005fff .empty .empty) (.branch 0x15555555533333333050f0f0f00ff00ff000055ff .empty .empty)))) (.branch 0x155555555333333330f0a0f0a00ffffff000000ff (.branch 0x155555555333333330e0e0e0e00ee00ee0000eeee (.branch 0x155555555333333330c0f0f0f00ff00ff0000ccff (.branch 0x1555555553333333305f5f5f500ff00ff0000ffff .empty .empty) (.branch 0x155555555333333330c0f0f0f00ffffff000000ff .empty .empty)) (.branch 0x155555555333333330e0f0e0f00ff00ff0000eeff (.branch 0x155555555333333330e0e0e0e00ffffff000000ff .empty .empty) (.branch 0x155555555333333330f0a0a0a00ffffff000000ff .empty .empty))) (.branch 0x155555555333333330f0f0f0f005fffff000000ff (.branch 0x155555555333333330f0f0f0c00ffffff000000ff (.branch 0x155555555333333330f0f0f0a00ffffff000000ff .empty .empty) (.branch 0x155555555333333330f0f0f0f005f5f5f000000ff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00cfffff000000ff (.branch 0x155555555333333330f0f0f0f00cfcfcf000000ff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ea00ea0000eaea .empty .empty))))) (.branch 0x155555555333333330f0f0f0f00ff00ff00005fff (.branch 0x155555555333333330f0f0f0f00fa00fa0000eeee (.branch 0x155555555333333330f0f0f0f00eeeeee000000ff (.branch 0x155555555333333330f0f0f0f00ee44ee0000ffff (.branch 0x155555555333333330f0f0f0f00ee11ff0000ffff (.branch 0x155555555333333330f0f0f0f00ee00ff0000eeee .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ee55ff0000ffff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00eeffff000000ff (.branch 0x155555555333333330f0f0f0f00eeffff000000ee .empty .empty) (.branch 0x155555555333333330f0f0f0f00ef00ef0000eeee .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00bb0000eeee (.branch 0x155555555333333330f0f0f0f00fe00fe0000fefe (.branch 0x155555555333333330f0f0f0f00fe00fe0000eeee .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00aa0000eeee .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff00004fff (.branch 0x155555555333333330f0f0f0f00ff00ee0000eeee .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff000057ff .empty .empty)))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eaee (.branch 0x155555555333333330f0f0f0f00ff00ff0000cfff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ceee (.branch 0x155555555333333330f0f0f0f00ff00ff00007fff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ceff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eaaa (.branch 0x155555555333333330f0f0f0f00ff00ff0000dfff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eaea .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeee (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeea (.branch 0x155555555333333330f0f0f0f00ff00ff0000eaff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeec .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eefe (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeef .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeff .empty .empty)))))) (.branch 0x155555555333333330f0f0f0f05ff05ff0000fefe (.branch 0x155555555333333330f0f0f0f00ffff55000000aa (.branch 0x155555555333333330f0f0f0f00ff03ff0000fcfc (.branch 0x155555555333333330f0f0f0f00ff00ff0000fffc (.branch 0x155555555333333330f0f0f0f00ff00ff0000fefe (.branch 0x155555555333333330f0f0f0f00ff00ff0000fefc (.branch 0x155555555333333330f0f0f0f00ff00ff0000feee .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000feff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000fffe (.branch 0x155555555333333330f0f0f0f00ff00ff0000fffd .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ffaa00000055ff (.branch 0x155555555333333330f0f0f0f00ff33ff0000ccff (.branch 0x155555555333333330f0f0f0f00ff0fff000055ff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff55ff0000aaff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ffff00000000ff (.branch 0x155555555333333330f0f0f0f00ffaaff000055ff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ffff0f000000ff .empty .empty)))) (.branch 0x155555555333333330f0f0f0f00ffffff000000fc (.branch 0x155555555333333330f0f0f0f00ffffff0000003f (.branch 0x155555555333333330f0f0f0f00ffffaa000000ff (.branch 0x155555555333333330f0f0f0f00ffff55000000ff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ffffcc000000ff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ffffff000000af (.branch 0x155555555333333330f0f0f0f00ffffff000000aa .empty .empty) (.branch 0x155555555333333330f0f0f0f00ffffff000000ee .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ffffff000044ff (.branch 0x155555555333333330f0f0f0f00ffffff000003ff (.branch 0x155555555333333330f0f0f0f00ffffff000000ff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ffffff000005ff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ffffff0000c0ff (.branch 0x155555555333333330f0f0f0f00ffffff000055ff .empty .empty) (.branch 0x155555555333333330f0f0f0f01ff01ff0000fefe .empty .empty))))) (.branch 0x155555555333333330fffffff000f0f0f000000ff (.branch 0x155555555333333330f0f5f5f00ff00ff0000eeee (.branch 0x155555555333333330f0f1f1f00ff00ff0000eeee (.branch 0x155555555333333330f0f0f0f05ffffff000005ff (.branch 0x155555555333333330f0f0f0f05ffffff000000ff .empty .empty) (.branch 0x155555555333333330f0f0f0f0cffffff000000ff .empty .empty)) (.branch 0x155555555333333330f0f5f5f00ff00ff00000fff (.branch 0x155555555333333330f0f4f4f00ff00ff0000eeee .empty .empty) (.branch 0x155555555333333330f0f5f5f00ff00ff00005fff .empty .empty))) (.branch 0x155555555333333330fff0fff000f333f0000ffff (.branch 0x155555555333333330f1f0f1f00ff00ff0000eeee (.branch 0x155555555333333330f0fff0f00ff00ff00000fff .empty .empty) (.branch 0x155555555333333330f5f0f5f00ff00ff0000eeee .empty .empty)) (.branch 0x155555555333333330fff0fff000ff00f0000ffff (.branch 0x155555555333333330fff0fff000f555f0000ffff .empty .empty) (.branch 0x155555555333333330fff0fff000fffff0000000f .empty .empty)))) (.branch 0x155555555333333331f1f1f1f00ff00ff0000eeff (.branch 0x155555555333333331f0f1f0f00ff00ff0000eeff (.branch 0x1555555553333333315ff15ff0f0f0f0f0000eaea (.branch 0x1555555553333333311ff11ff0f0f0f0f0000eeff .empty .empty) (.branch 0x155555555333333331f0f1f0f00ff00ff0000eeee .empty .empty)) (.branch 0x155555555333333331f1f1f1f00ee00ee0000eeee (.branch 0x155555555333333331f1f0f0f00ff00ff0000eeee .empty .empty) (.branch 0x155555555333333331f1f1f1f00ff00ff0000eeee .empty .empty))) (.branch 0x1555555553333333f0f0f0f0f00ff00ff0000ffff (.branch 0x155555555333333370f0f0f0f00ff00ff0000ffff (.branch 0x155555555333333331f1f1f1f11ff11ff0000eeee .empty .empty) (.branch 0x1555555553333333b0f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x155555555333333730f0f0f0f00ff00ff0000ffff (.branch 0x1555555553333333f0f0f0f0f00ffffff000000ff .empty .empty) (.branch 0x155555555333333770f0f0f0f00ff00ff0000ffff .empty .empty))))))) (.branch 0x1555555553f3f3f3f2c2c2c2c00ff00ff0000ffff (.branch 0x1555555553333c3c30f0f0f0f00ff00ff0000ffff (.branch 0x155555555333377770f0f0f0f00ff00ff0000aaaa (.branch 0x155555555333373730f0f0f0f00ff00ff0000aaaa (.branch 0x155555555333337770f0f0f0f00ff00ff0000ffff (.branch 0x155555555333333cc0f0f0f0f00ff00ff0000ffff (.branch 0x1555555553333337f0f0f0f0f00ff00ff0000ffff (.branch 0x155555555333333770f0f0f5f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x155555555333333ff0f0f0f3f00ff00ff0000ffff .empty .empty)) (.branch 0x155555555333372720f0f0f0f00ff00ff0000ffff (.branch 0x155555555333366660f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x155555555333373330f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x155555555333377330f0f5f0f00ff00ff0000ffff (.branch 0x155555555333373770f0f0f0f00ff00ff0000ffff (.branch 0x155555555333373730f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x155555555333377330f0f0f0f00ff00ff0000aaff .empty .empty)) (.branch 0x155555555333377770f0f0f0f00ff00aa0000aaaa (.branch 0x155555555333377730f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x155555555333377770f0f0f0f00ff00ff00000fff .empty .empty)))) (.branch 0x155555555333377770f0f5f0f00ff00ff0000ffff (.branch 0x155555555333377770f0f0f0f00ffffff000000ff (.branch 0x155555555333377770f0f0f0f00ff00ff0000eeee (.branch 0x155555555333377770f0f0f0f00ff00ff0000aaff .empty .empty) (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x155555555333377770f0f1f1f00ff00ff0000ffff (.branch 0x155555555333377770f0f0f5f00ff00ff0000ffff .empty .empty) (.branch 0x155555555333377770f0f4f4f00ff00ff0000ffff .empty .empty))) (.branch 0x1555555553333777f0f0f0f0f00ff00ff0000ffff (.branch 0x155555555333377770f0f5f5f00ff00ff0000ffff (.branch 0x155555555333377770f0f5f5f00ff00ff0000aaaa .empty .empty) (.branch 0x155555555333377770f0f5f5f00ff55ff0000ffff .empty .empty)) (.branch 0x155555555333399990f0f0f0f00ff00ff0000ffff (.branch 0x155555555333388880f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x1555555553333b3330f0f0f0f00ff00ff0000ffff .empty .empty))))) (.branch 0x155555555337777770f5f5f5f00ff00ff0000ffff (.branch 0x155555555333777770f0f0f0f00ff00ff0000ffff (.branch 0x1555555553333f3330f0f0f0f00ff00ff0000aaaa (.branch 0x1555555553333dddd0f0f0f0f00ff00ff0000ffff (.branch 0x1555555553333dddd0f0f0f0f00ff00ff0000aaaa (.branch 0x1555555553333cccc0f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x1555555553333f3330f0f0f0f00ff00ff00000fff .empty .empty)) (.branch 0x1555555553333f3730f0f0f0f00ff00ff0000ffff (.branch 0x1555555553333f3330f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x1555555553333f7770f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x155555555337733770f0f5f5f00ff00ff0000ffff (.branch 0x155555555337377770f0f0f0f00ff00ff0000ffff (.branch 0x155555555337373730f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x155555555337733770f0f0f0f00ff00ff0000eeee .empty .empty)) (.branch 0x155555555337777770f0f0f0f00ff00ff0000ffff (.branch 0x155555555337777770f0f0f0f00ff00ff0000aaaa .empty .empty) (.branch 0x155555555337777770f0f0f0f00ffffff000000ff .empty .empty)))) (.branch 0x155555555377777770f0f0f0f00ff00ff0000ffff (.branch 0x155555555373737370f0f0f0f00ffffff000000ff (.branch 0x155555555373737370f0f0f0f00ff00ff0000eaea (.branch 0x15555555533cccccc0f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x155555555373737370f0f0f0f00ff00ff0000fefe .empty .empty)) (.branch 0x155555555373737371f1f1f1f00ff00ff0000ffff (.branch 0x155555555373737370f0f5f5f00ff00ff0000ffff .empty .empty) (.branch 0x155555555373777770f0f5f5f00ff00ff0000ffff .empty .empty))) (.branch 0x1555555553f3f3f3f00ff00ff00fcfcfc0000ffff (.branch 0x1555555553f0f3f0f3333333300ff00ff0000cfff (.branch 0x1555555553f0f0f0f00ff00ff00cccccc0000ffff .empty .empty) (.branch 0x1555555553f3333330f0f0f0f00ffffff000000ff .empty .empty)) (.branch 0x1555555553f3f3f3f1717171700ff00ff0000ffff (.branch 0x1555555553f3f3f3f0303030300ffffff000000ff .empty .empty) (.branch 0x1555555553f3f3f3f2828282800ff00ff0000ffff .empty .empty)))))) (.branch 0x15555dddd3333ffff0f0f0f0f00ff00ff0000aaaa (.branch 0x15555555f333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555544cccccc0f0f0f0f00ffffff000000ff (.branch 0x155555555434343433f3f3f3f00ff00ff0000ffff (.branch 0x1555555553f3f3f3f3d3d3d3d00ff00ff0000ffff (.branch 0x1555555553f3f3f3f3c3cfcfc00ff00ff0000ffff (.branch 0x1555555553f3f3f3f3c3c3c3c00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555555540cccccc0f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x155555555447777770f0f0f0f00ff00ff0000ffff (.branch 0x155555555444ccccc0f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x15555555544cccccc0f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x15555555550f050f03333333300ff00ff00005fff (.branch 0x1555555554ccc4ccc0f0f0f0f00ff00ff00005fff (.branch 0x155555555474747473f3f3f3f00ff00ff0000ffff .empty .empty) (.branch 0x1555555554ccccccc0f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x155555557333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555550f0f0f044cccccc00ff00ff0000ffff .empty .empty) (.branch 0x15555555d333333330f0f0f0f00ff00ff0000ffff .empty .empty)))) (.branch 0x1555555ff333377770f0f0f0f00ff00ff0000ffff (.branch 0x15555557f333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555f3333333f0f0f0f0f00ff00ff0000ffff (.branch 0x15555555f333333330f0f0f0f00ffffff000000ff .empty .empty) (.branch 0x155555577333333ff0f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x1555555ff333333330f0f0f0f00ffffff000000aa (.branch 0x1555555aa333333330f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x1555555ff333333770f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x155559999333333330f0f0f0f00ff00ff0000ffff (.branch 0x155557777333333330f0f0f0f00ff00ff0000eeee (.branch 0x155555757333333330f0f0f0f00ff00ff0000fcfc .empty .empty) (.branch 0x1555577773333ffff0f0f0f0f00ff00ff0000aaaa .empty .empty)) (.branch 0x15555aaaa333377770f0f0f0f00ff00ff0000ffff (.branch 0x15555aaaa333333330f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x15555dddd333377770f0f0f0f00ff00ff0000ffff .empty .empty))))) (.branch 0x166666666555555550f0f0f0f00ff00ff0000eeee (.branch 0x157575757550055003f3f3f3f00ff00ff0000ffff (.branch 0x155aaaaaa333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555ffff333377770f0f5f5f00ff00ff0000ffff (.branch 0x15555ffff333377770f0f0f0f00ff00ff0000aaaa .empty .empty) (.branch 0x155575557333333330f0f0f0f00ff00ff0000fffc .empty .empty)) (.branch 0x1575757573f3f3f3f1515151500ff00ff0000ffff (.branch 0x157035703555555553f3f3f3f00ff00ff0000ffff .empty .empty) (.branch 0x1575757573f3f3f3f2a2a2a2a00ff00ff0000ffff .empty .empty))) (.branch 0x15f5f5f5f555555553737373705ff05ff0000ffff (.branch 0x1575757575555ffff3f3f3f3f00ff00ff0000ffff (.branch 0x157575757555555553f3f3f3f00ff00ff0000ffff .empty .empty) (.branch 0x15f00000055555555333333330f0f0f0f000000ff .empty .empty)) (.branch 0x163636363555555550f0f0f0f00ff00ff0000ffff (.branch 0x162626262555555550f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x166666666333333330f0f0f0f00ff00ff0000eeee .empty .empty)))) (.branch 0x177777777555555551f0f1f0f00ff00ff0000ffff (.branch 0x16666cccc555555550f0f0f0f00ff00ff0000ffff (.branch 0x166666666555555551f1f1f1f00ff00ff0000ffff (.branch 0x166666666555555550f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x166667777555555550f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x177337733555555551f0f1f0f00ff00ff0000ffff (.branch 0x173737373555555551f1f1f1f00ff00ff0000ffff .empty .empty) (.branch 0x177337733555555551f1f1f1f00ff00ff0000ffff .empty .empty))) (.branch 0x177777777555555553f0f0f0f00ff00ff0000ffff (.branch 0x177777777555555551f1f1f1f00ff00ff0000ffff (.branch 0x177777777555555551f1f1f1f00ff00ff0000eeee .empty .empty) (.branch 0x177777777555555551f1f5f5f00ff00ff0000ffff .empty .empty)) (.branch 0x17c7c7c7c555555553f3f3f3f00ff00ff0000ffff (.branch 0x1777777775f5f5f5f1515151500ff00ff0000ffff .empty .empty) (.branch 0x17d7d7d7d555555553f3f3f3f00ff00ff0000ffff .empty .empty))))))))
def layer5 : StateTree :=
  (.branch 0x155555555333333330f0f0f0f00ffffff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000dd (.branch 0x155555555333333330f0f0f0c00ff00ff0000ffff000000ff (.branch 0x155550000333333330f0f0f0f00ff00aa0000ffff00005555 (.branch 0x155555555333377770f0f0f0f00ff00ff0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0000eaea (.branch 0x155555555333333330f0f0f0f00ff00ff00005fff (.branch 0x155555555333333330f0f0f0f00ee00ee0000eeee (.branch 0x155545554333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000cfff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000fefe (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeff (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeee .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000fffc .empty .empty))) (.branch 0x155555555333333331f1f1f1f00ff00ff0000eeee (.branch 0x155555555333333330f0f0f0f00ffffff000000ff (.branch 0x155555555333333330f0f0f0f00ffffff000000aa (.branch 0x155555555333333330f0f0f0f00ffff00000000ff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ffffff000055ff .empty .empty)) (.branch 0x155555555333333770f0f0f0f00ff00ff0000ffff (.branch 0x1555555553333333f0f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x155555555333373730f0f0f0f00ff00ff0000ffff .empty .empty)))) (.branch 0x157575757555555553f3f3f3f00ff00ff0000ffff (.branch 0x155555555337777770f0f0f0f00ff00ff0000ffff (.branch 0x1555555553333cccc0f0f0f0f00ff00ff0000ffff (.branch 0x155555555333377770f0f5f5f00ff00ff0000ffff (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x1555555553333f3330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x15555555f333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555544cccccc0f0f0f0f00ff00ff0000ffff (.branch 0x1555555553f3f3f3f3c3c3c3c00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555aaaa333333330f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x155000000333333330f0f0f0f00ff00ff00aaaaaa0000ffff (.branch 0x15151515144444444333333330f0f0f0f00ff00ff0000ffff (.branch 0x177777777555555551f1f1f1f00ff00ff0000ffff (.branch 0x166666666555555550f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x155000000333333330f0f0f0f00ff00ff005555550000ffff .empty .empty)) (.branch 0x155005500333333330f0f0f0f00ff00ff00aaaaaa0000ffff (.branch 0x155005500333333330f0f0f0f00ff00ff005555550000ffff .empty .empty) (.branch 0x15550555044444444333333330f0f0f0f00ff00ff0000ffff .empty .empty))))) (.branch 0x155555555333300000f0f0f0f00ff00ff0000ffff00008888 (.branch 0x155554444333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x155550055333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x155550000333333330f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x155550000333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x155550000333333330f0f0f0f00ff00ff0000aaaa00005555 .empty .empty) .empty) (.branch 0x155550000333377770f0f0f0f00ff00ff0000ffff00005555 .empty .empty)) (.branch 0x155551111333333330f0f0f0f00ff00ff0000ffff00004444 (.branch 0x155551111333333330f0f0f0f00ff00ff0000cccc0000aaaa (.branch 0x155550055333333330f0f0f0f00ff00ff0000ffff0000aaaa .empty .empty) .empty) (.branch 0x155551111333333330f0f0f0f00ff00ff0000ffff00008888 .empty .empty))) (.branch 0x155555550333333330f0f0f0f00ff00ff0000ffff0000000f (.branch 0x155555500333333330f0f0f0f00ff00ff0000ffff000000aa (.branch 0x155555500333333330f0f0f0f00ff00ff0000ffff00000055 (.branch 0x155554444333333330f0f0f0f00ff00ff0000ffff0000aaaa .empty .empty) .empty) (.branch 0x155555544333333330f0f0f0f00ff00ff0000ffff000000ff .empty .empty)) (.branch 0x155555555323232320f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555303330330f0f0f0f00ff00ff0000ffff0000cccc .empty .empty) (.branch 0x155555555332233220f0f0f0f00ff00ff0000ffff0000ccdd .empty .empty)))) (.branch 0x155555555333333000f0f0f0f00ff00ff0000ffff000000cc (.branch 0x155555555333311110f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333311110f0f0f0f00ff00ff0000cccc0000aaaa (.branch 0x155555555333300330f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333300000f0f0f0f00ff00ff0000ffff0000cccc .empty .empty) .empty) (.branch 0x155555555333311110f0f0f0f00ff00ff0000ffff00008888 .empty .empty)) (.branch 0x155555555333322220f0f0f0f00ff00ff0000ffff0000dddd (.branch 0x155555555333322220f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333322220f0f0f0f00ff00ff0000ffff00004444 .empty .empty) .empty) (.branch 0x155555555333330300f0f0f0f00ff00ff0000ffff0000cccc .empty .empty))) (.branch 0x155555555333333330f0f030300ff00ff0000ffff0000c0c0 (.branch 0x155555555333333330f0a0f0a00ff00ff0000ffff00000055 (.branch 0x155555555333333330e0e0e0e00ff00ff0000ffff000000ff (.branch 0x155555555333333300f0f0f0f00ff00ff0000ffff0000000f .empty .empty) .empty) (.branch 0x155555555333333330f0a0f0a00ff00ff0000ffff000000ff .empty .empty)) (.branch 0x155555555333333330f0f0f0a00ff00ff0000ffff00000055 (.branch 0x155555555333333330f0f0a0a00ff00aa0000ffff00005555 .empty .empty) (.branch 0x155555555333333330f0f0f0a00ff00ff0000ffff000000ff .empty .empty)))))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeee0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff0000555500000fff (.branch 0x155555555333333330f0f0f0f00ff00aa0000aaaa00005555 (.branch 0x155555555333333330f0f0f0f00fa00fa0000ffff0000cccc (.branch 0x155555555333333330f0f0f0f00ee00ee0000ffff0000cccc (.branch 0x155555555333333330f0f0f0f00ee00ee0000ffff0000aaaa (.branch 0x155555555333333330f0f0f0f00ee00ee0000ffff00005555 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ee00ee0000ffff0000eeee .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff003f0000ffff0000c0c0 (.branch 0x155555555333333330f0f0f0f00ff00000000ffff000055ff (.branch 0x155555555333333330f0f0f0f00ff00000000ff00000000ff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff003f0000ffff0000cccc .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00af0000ffff00005555 (.branch 0x155555555333333330f0f0f0f00ff00aa0000ffff0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00aa0000ffff00005555 (.branch 0x155555555333333330f0f0f0f00ff00aa0000ffff00004444 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00aa0000ffff0000cccc .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00bb0000ffff0000cccc (.branch 0x155555555333333330f0f0f0f00ff00bb0000ffff00004444 .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ee0000ffff00005555 .empty .empty)))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000cccc0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff0000aaaa000055ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000aaaa00004444 (.branch 0x155555555333333330f0f0f0f00ff00ff0000aa00000055ff (.branch 0x155555555333333330f0f0f0f00ff00ff00005f5f000000ff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000aaaa00005555 .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000c0c00000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff0000bbbb00004444 (.branch 0x155555555333333330f0f0f0f00ff00ff0000aaff00005555 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000cccc00000fff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeee000000ee (.branch 0x155555555333333330f0f0f0f00ff00ff0000cfcf000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ccff0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff0000cccc0000aaff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000dddd0000aaaa .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeee00004444 (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeee000000ff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeee00005555 .empty .empty))))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffcc000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ff00000055ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000fafa0000c8c8 (.branch 0x155555555333333330f0f0f0f00ff00ff0000f0f000000fff (.branch 0x155555555333333330f0f0f0f00ff00ff0000f00000000fff (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeee0000cccc .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000f3f30000cccc .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ff00000000aa (.branch 0x155555555333333330f0f0f0f00ff00ff0000fcfc0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff0000fafa0000cccc .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ff00000000ff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ff55000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ff33000000cc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ff0f000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ff000000aaff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ff55000000aa .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffaa000000aa (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffaa00000055 .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffaa000000ff .empty .empty)))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000044 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000000a (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000003 (.branch 0x155555555333333330f0f0f0f00ff00ff0000fff00000cccc (.branch 0x155555555333333330f0f0f0f00ff00ff0000fff00000000f .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000005 .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000000f (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000000c .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000003f .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000af (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000088 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000005f (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000055 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000aa .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000cc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000c0 .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000cf .empty .empty))))))) (.branch 0x155555555333333330f0f0f0f00ff00ff000fffff0000cccc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000c0ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000cff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000555 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000fc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000ee .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000003ff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000aff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000aaa (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000005ff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000ccc .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00004455 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00004040 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00003fff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000fff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00004444 .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000044ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000044cc .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00005454 .empty .empty)))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000a8a8 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00008080 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000055ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000055dd (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000555f .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00005fff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000088cc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000088aa (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00008888 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000088ff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000afff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaee (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaaf (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaaa .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000c0c0 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000c000 .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000c0cc .empty .empty))))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000fccc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cfff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccf (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000ccc0 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000c8c8 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000c4c4 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccc .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000ccfc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000ccee (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000ccdd .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000ccff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000eaea (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000dddd (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000dcdc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000d5d5 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000ddff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000eeee (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000ecec .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000eeff .empty .empty)))) (.branch 0x155555555333333330f0f0f0f00ff00ff000affff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000fffc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000fdfd (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000fcff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000fcfc .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000fefe .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0005ffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff000555550000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0003ffff0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff000aaaaa0000ffff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff000faaaf0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff000f333f0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff000cffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff000ccccc0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff000f555f0000ffff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff000ff0ff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff000fcccf0000ffff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff000fffff0000aaaa .empty .empty)))))) (.branch 0x155555555333333330f0f0f0f00ff00ff00ccffff0000cccc (.branch 0x155555555333333330f0f0f0f00ff00ff008888880000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0055aaff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff004455550000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff003fffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff003f3f3f0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff000fffff0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff004444440000ffff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff005555550000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff0044ffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0044cccc0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff005555550000ffff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff0055ffff0000cccc (.branch 0x155555555333333330f0f0f0f00ff00ff0055ffff00005555 (.branch 0x155555555333333330f0f0f0f00ff00ff0055ff550000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0055ccdd0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0055ffff0000aaaa .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff005f5f5f0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0055ffff0000ffff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff005fffff0000ffff .empty .empty)))) (.branch 0x155555555333333330f0f0f0f00ff00ff00afffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00aaccee0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0088ffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0088cccc0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0088aaaa0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff00aaaaaa0000ffff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff00aaffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00aaffff0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff00aaffaa0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff00afafaf0000ffff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff00cccccc0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00c0ffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00c0cccc0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00c0c0c00000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff00cccccc0000aaaa .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff00ccffcc0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00ccf0fc0000ffff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff00ccffff0000aaaa .empty .empty))))) (.branch 0x155555555333333330f0f0f0f00ffaaff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f00ff0fff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff00ddffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00cfffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00cfcfcf0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00ccffff0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff00dddddd0000ffff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff00fcfcfc0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00eeffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00eeeeee0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff00fcffff0000ffff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff55ff005555550000ffff (.branch 0x155555555333333330f0f0f0f00ff55ff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f00ff55ff0000ffff00000055 (.branch 0x155555555333333330f0f0f0f00ff555500ff00ff0000aaaa .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff55ff0000ffff000055ff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff55ff00ff00ff0000aaaa (.branch 0x155555555333333330f0f0f0f00ff55ff00cc44cc0000ffff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ffaaff0000ffff000000aa .empty .empty)))) (.branch 0x155555555333333330f0f0f0f00ffffff000000ff00000055 (.branch 0x155555555333333330f0f0f0f00ffeeff00ff00ff0000eeee (.branch 0x155555555333333330f0f0f0f00ffccff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f00ffccff0000ffff000000cc (.branch 0x155555555333333330f0f0f0f00ffc0ff0000ffff0000c0c0 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ffccff00ff00ff0000aaaa .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ffff0000ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f00ffff000000ffff000000ff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ffffff000000ff0000000f .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ffffff0000aaaa000000ff (.branch 0x155555555333333330f0f0f0f00ffffff00005555000000ff (.branch 0x155555555333333330f0f0f0f00ffffff000000ff000000cc (.branch 0x155555555333333330f0f0f0f00ffffff000000ff000000aa .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ffffff0000aaaa000000aa .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ffffff0000ff00000000ff (.branch 0x155555555333333330f0f0f0f00ffffff0000cccc000000ff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ffffff0000ffff000000aa .empty .empty)))))))) (.branch 0x1555555554444ffff333333330f0f0f0f00ff00ff00004444 (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff00004444 (.branch 0x155555555333333330f0f0fff0f0f0f0f00ffffff000000ff (.branch 0x155555555333333330f0f0f0f0555555500ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000aaaa (.branch 0x155555555333333330f0f0f0f00ffffff00aa00aa0000aaaa (.branch 0x155555555333333330f0f0f0f00ffffff00555555000000ff (.branch 0x155555555333333330f0f0f0f00ffffff000f0f0f000000ff (.branch 0x155555555333333330f0f0f0f00ffffff0000ffff000055ff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ffffff0055ff550000ffff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff00000fff (.branch 0x155555555333333330f0f0f0f00ffffff00cccccc000000ff (.branch 0x155555555333333330f0f0f0f00ffffff00aaaaaa000000ff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff000055ff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000eeee (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000ccff (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000aaff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000fcfc .empty .empty)) (.branch 0x155555555333333330f0f0f0f03ffffff00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f00ffffff00ffff00000000ff .empty .empty) (.branch 0x155555555333333330f0f0f0f0505050500ffffff000000ff .empty .empty)))) (.branch 0x155555555333333330f0f0f0f0ccccccc00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f0a0a0a0a00ffffff000000ff (.branch 0x155555555333333330f0f0f0f05ff05ff0000ffff000005ff (.branch 0x155555555333333330f0f0f0f05ff05ff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f0555ffff00ff00ff0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f05ffffff00ff00ff0000ffff .empty .empty)) (.branch 0x155555555333333330f0f0f0f0affffff00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f0aaaffff00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f0aaaaaaa00ff00ff0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f0c0c0c0c00ffffff000000ff .empty .empty))) (.branch 0x155555555333333330f0f0f0f0f000f0000ffffff000000ff (.branch 0x155555555333333330f0f0f0f0cffffff00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f0cff0cff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f0cccffff00ff00ff0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f0f00000000ffffff000000ff .empty .empty)) (.branch 0x155555555333333330f0f0f0f0f0f0f0000ffffff000000ff (.branch 0x155555555333333330f0f0f0f0f0f000000ff00ff000055ff .empty .empty) (.branch 0x155555555333333330f0f0fff00ff00ff0000ffff0000000f .empty .empty))))) (.branch 0x155555555333333331111ffff0f0f0f0f00ff00ff0000cccc (.branch 0x155555555333333330fff00000f0f0f0f00ff00ff00005555 (.branch 0x155555555333333330f0fcf0f00ff00ff0000ffff0000cccc (.branch 0x155555555333333330f0f5f5f00ff00ff0000ffff00004444 (.branch 0x155555555333333330f0f4f4f00ff00ff0000ffff0000cccc (.branch 0x155555555333333330f0f4f4f00ff00ff0000ffff00004444 .empty .empty) .empty) (.branch 0x155555555333333330f0f5f5f00ff00ff0000ffff0000cccc .empty .empty)) (.branch 0x155555555333333330f0fffff0f0f0f0f00ffffff000000ff (.branch 0x155555555333333330f0fffff0f0f0f0f00ff00ff0000aaff (.branch 0x155555555333333330f0fffff00ff00ff00000f0f000000ff .empty .empty) .empty) (.branch 0x155555555333333330f5f0f5f00ff00ff0000ffff0000cccc .empty .empty))) (.branch 0x155555555333333330fffffff0f0f0f0f00ff00ff00000fff (.branch 0x155555555333333330fff0fff0f0f0f0f00ff00ff0000cfff (.branch 0x155555555333333330fff0fff0f0f0f0f00ff00ff00005fff (.branch 0x155555555333333330fff00000f0f0f0f00ff00ff0000cccc .empty .empty) .empty) (.branch 0x155555555333333330fff0fff0f0f0f0f00ff00ff0000eeee .empty .empty)) (.branch 0x155555555333333330fffffff0f0f0f0f00ff00ff0000ffff (.branch 0x155555555333333330fffffff0f0f0f0f00ff00ff0000aaaa .empty .empty) (.branch 0x155555555333333330fffffff0f0f0f0f00ffffff000000ff .empty .empty)))) (.branch 0x155555555333333770f0f0f0f00ff00ff0000ffff000000ff (.branch 0x155555555333333331f1f1f1f00ff00ff0000ffff0000eeee (.branch 0x15555555533333333151515150f0f0f0f00ff00ff0000eaea (.branch 0x1555555553333333311ff11ff0f0f0f0f00ff00ff0000eeee (.branch 0x155555555333333331111ffff0f0f0f0f00ff00ff0000eeee .empty .empty) .empty) (.branch 0x155555555333333331f1f1f1f00ff00ff0000ffff0000cccc .empty .empty)) (.branch 0x1555555553333333f0f0f0f0f00ff00ff0000ffff000000ff (.branch 0x1555555553333333f0f0f0f0f00ff00ff0000ffff0000000f (.branch 0x15555555533333333333311110f0f0f0f00ff00ff0000cccc .empty .empty) .empty) (.branch 0x155555555333333770f0f0f0f00ff00ff0000ffff00000055 .empty .empty))) (.branch 0x155555555333377770f0f0f0f00ff00aa0000ffff00005555 (.branch 0x155555555333333ff0f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333333ff0f0f0f0f00ff00ff0000ffff000000cc (.branch 0x155555555333333770f0f0f0f00ff00ff0000ffff00005555 .empty .empty) .empty) (.branch 0x155555555333373730f0f0f0f00ff00ff0000ffff00005555 .empty .empty)) (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff00000055 (.branch 0x155555555333377770f0f0f0f00ff00ff0000aaaa00005555 .empty .empty) (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff000000ff .empty .empty)))))) (.branch 0x155555555373737370f0f0f0f00ff00ff0000ffff0000c8c8 (.branch 0x1555555553333ffff0f0f0f0f00ff00ff00cccccc0000ffff (.branch 0x1555555553333cccc0f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333377770f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff00008888 (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff00005555 .empty .empty) .empty) (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff0000cccc .empty .empty)) (.branch 0x1555555553333bbbb0f0f0f0f00ff00ff0000ffff00008888 (.branch 0x1555555553333bbbb0f0f0f0f00ff00ff0000cccc0000aaaa (.branch 0x155555555333377770f0f5f5f00ff00ff0000ffff00005555 .empty .empty) .empty) (.branch 0x1555555553333bbbb0f0f0f0f00ff00ff0000ffff0000cccc .empty .empty))) (.branch 0x1555555553333ffff0f0f0f0f00ff00ff0000cccc0000aaaa (.branch 0x1555555553333f3f30f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x1555555553333f3f30f0f0f0f00ff00ff0000ffff0000c0c0 (.branch 0x1555555553333cccc333333330f0f0f0f00ff00ff0000cccc .empty .empty) .empty) (.branch 0x1555555553333ffff0f0f0f0f00ff00ff0000aaaa00008888 .empty .empty)) (.branch 0x1555555553333ffff0f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x1555555553333ffff0f0f0f0f00ff00ff0000ffff00008888 .empty .empty) (.branch 0x1555555553333ffff0f0f0f0f00ff00ff0000ffff0000dddd .empty .empty)))) (.branch 0x155555555337777770f0f0f0f00ff00ff005555550000ffff (.branch 0x1555555553333ffff3333cccc0f0f0f0f00ff00ff0000ffff (.branch 0x1555555553333ffff333333330f0f0f0f00ff00ff0000eeee (.branch 0x1555555553333ffff333333330f0f0f0f00ff00ff00000fff (.branch 0x1555555553333ffff333300000f0f0f0f00ff00ff0000cccc .empty .empty) .empty) (.branch 0x1555555553333ffff333377770f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x155555555337733770f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555337733770f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x155555555337733770f0f0f0f00ff00ff0000ffff00005555 .empty .empty) .empty) (.branch 0x155555555337733770f0f0f0f00ff00ff0055ffff0000ffff .empty .empty))) (.branch 0x15555555533ff33ff333377770f0f0f0f00ff00ff0000ffff (.branch 0x15555555533ff0000333333330f0f0f0f00ff00ff0000cccc (.branch 0x15555555533f333f30f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555337777770f0f0f0f00ffffff00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555555533ff33ff333333330f0f0f0f00ff00ff0000eeee .empty .empty)) (.branch 0x15555555533ffffff0f0f0f0f00ff00ff00cccccc0000ffff (.branch 0x15555555533ff77ff333377770f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x155555555373737370f0f0f0f00ff00ff0000ffff000000ff .empty .empty))))) (.branch 0x15555555544440000333333330f0f0f0f00ff00ff0000aaaa (.branch 0x1555555553fffffff333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555553f3f3f3f0f0f0f0f00ff00ff00cccccc0000ffff (.branch 0x1555555553f3f0000333333330f0f0f0f00ff00ff0000c0c0 (.branch 0x1555555553f3333330f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x155555555373737370f0f0f0f00ffffff00ff00ff0000ffff .empty .empty) .empty) (.branch 0x1555555553f3f3f3f0303030300ff00ff0000ffff000000ff .empty .empty)) (.branch 0x1555555553f3f3f3f333333ff0f0f0f0f00ff00ff0000ffff (.branch 0x1555555553f3f3f3f333333330f0f0f0f00ffffff000000ff (.branch 0x1555555553f3f3f3f333333330f0f0f0f00ff00ff0000eaea .empty .empty) .empty) (.branch 0x1555555553f3f3f3f3333f3f30f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x1555555554040c0c0333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555540404444333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555540404040333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555540004000333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555555540405555333333330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x1555555554040ffff333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555554040cccc333333330f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x15555555544404440333333330f0f0f0f00ff00ff0000ffff .empty .empty)))) (.branch 0x155555555444444ff333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555544444444333333330f0f0f0f00ffffff000000ff (.branch 0x15555555544444444333333330f0f0f0f00ff00ff0000eeee (.branch 0x155555555444444440f0f0f0f00ff00ff00cccccc0000ffff (.branch 0x15555555544440000333377770f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555555544444444333333330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x15555555544444455333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555544444444333377770f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x155555555444444cc333333330f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x1555555554444cccc333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555544447777333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555544445555333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555544445454333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x1555555554444c4c4333333330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x1555555554444eeee333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555554444cccc3333ffff0f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x1555555554444f4f4333333330f0f0f0f00ff00ff0000ffff .empty .empty))))))) (.branch 0x15555ffff44445555333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555dd55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555555454fcfc333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555544ccffff333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555554455ccff333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555554444ffff333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555554444ffff333333330f0f0f0f00ff00ff0000cccc (.branch 0x1555555554444ffff333333330f0f0f0f00ff00ff00005555 .empty .empty) .empty) (.branch 0x15555555544555555333333330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x15555555544cccccc0f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x15555555544cc44cc0f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x1555555554455ffff333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555555544cccccc333333330f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x1555555555050ffff333333330f0f0f0f00ff00ff0000cccc (.branch 0x15555555550505050333373730f0f0f0f00ff00ff0000ffff (.branch 0x15555555550505050333333330f0f0f0f00ff00ff0000eeee (.branch 0x15555555544ffffff333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555555550505050333377770f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x15555555554545454333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555554445444333333330f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x15555555554545555333333330f0f0f0f00ff00ff0000ffff .empty .empty)))) (.branch 0x15555555555550000333333330f0f0f0f00ff00ff0000eeee (.branch 0x15555555555005500333333330f0f0f0f00ffffff000000ff (.branch 0x15555555555000000333333330f0f0f0f00ffffff000000ff (.branch 0x15555555555000000333333330f0f0f0f00ff00ff0000aaff (.branch 0x1555555555454ffff333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555555555005500333333330f0f0f0f00ff00ff0000eeff .empty .empty)) (.branch 0x15555555555550000333333330f0f0f0f00ff00ff0000aaaa (.branch 0x15555555555550000333333330f0f0f0f00ff00ff00000fff (.branch 0x15555555555545554333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555555555550000333333330f0f0f0f00ff00ff0000aaff .empty .empty))) (.branch 0x15555555555555500333333330f0f0f0f00ffffff000000ff (.branch 0x15555555555551111333333330f0f0f0f00ff00ff0000eeee (.branch 0x15555555555550055333333330f0f0f0f00ff00ff0000aaaa (.branch 0x15555555555550000333377770f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555555555553333333333330f0f0f0f00ff00ff0000cccc .empty .empty)) (.branch 0x15555555f333333330f0f0f0f00ff00ff0000ffff000000ff (.branch 0x15555555f333333330f0f0f0f00ff00ff0000ffff0000000f .empty .empty) (.branch 0x15555555f55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty))))) (.branch 0x15555dddd333333330f0f0f0f00ff00ff0000ffff00004444 (.branch 0x155557777555555553333ffff0f0f0f0f00ff00ff0000ffff (.branch 0x1555555ff44444444333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555ff333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x1555555ff333333330f0f0f0f00ff00ff0000ffff000000aa (.branch 0x1555555ff333333330f0f0f0f00ff00ff0000ffff00000055 .empty .empty) .empty) (.branch 0x1555555ff333333330f0f0f0f00ff00ff0000ffff0000aaaa .empty .empty)) (.branch 0x155555fff55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555ff55555555333333330f0f0f0f00ffffff000000ff (.branch 0x1555555ff55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555777755555555333333330f0f0f0f00ff00ff0000cccc .empty .empty))) (.branch 0x15555aaaa55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555aaaa55555555333333330f0f0f0f00ff00ff00005555 (.branch 0x15555aaaa333333330f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x15555aaaa333333330f0f0f0f00ff00ff0000ffff00005555 .empty .empty) .empty) (.branch 0x15555aaaa55555555333333330f0f0f0f00ff00ff0000aaaa .empty .empty)) (.branch 0x15555d5d555555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555cccc55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x15555dddd333333330f0f0f0f00ff00ff0000cccc0000aaaa .empty .empty)))) (.branch 0x15555ffff333333330f0f0f0f00ff00aa0000ffff00005555 (.branch 0x15555dddd55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555dddd333333330f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x15555dddd333333330f0f0f0f00ff00ff0000ffff00008888 (.branch 0x15555dddd333333330f0f0f0f00ff00ff0000ffff00005555 .empty .empty) .empty) (.branch 0x15555dddd44444444333333330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x15555ddff55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555dddd555555553333ffff0f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x15555fdfd55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x15555ffff333333330f0f0f0f00ff00ff005555550000ffff (.branch 0x15555ffff333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x15555ffff333333330f0f0f0f00ff00ff0000cccc0000aaaa (.branch 0x15555ffff333333330f0f0f0f00ff00ff0000aaaa00005555 .empty .empty) .empty) (.branch 0x15555ffff333333330f0f0f0f00ff00ff0000ffff0000aaaa .empty .empty)) (.branch 0x15555ffff333333330f0f0f0f00ffffff00ff00ff0000aaaa (.branch 0x15555ffff333333330f0f0f0f00ff00ff00aaaaaa0000ffff .empty .empty) (.branch 0x15555ffff333377770f0f0f0f00ff00ff0000ffff00005555 .empty .empty)))))) (.branch 0x155ffffff55555555333333330f0f0f0f00ff00ff000055ff (.branch 0x15555ffff5555555544cccccc0f0f0f0f00ff00ff0000ffff (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000ccff (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff00004444 (.branch 0x15555ffff55550000333333330f0f0f0f00ff00ff0000aaaa (.branch 0x15555ffff55550000333333330f0f0f0f00ff00ff00005555 (.branch 0x15555ffff54545454333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15555ffff55555555333333330f0f0f0f00ff00aa00005555 .empty .empty)) (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000c0c0 (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff000055ff (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff00005555 .empty .empty) .empty) (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000cccc .empty .empty))) (.branch 0x15555ffff55555555333333330f0f0f0f00ffffff000000ff (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000fcfc (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000eeee (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000dddd .empty .empty) .empty) (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x15555ffff55555555333377770f0f0f0f00ff00ff0000ffff (.branch 0x15555ffff55555555333377770f0f0f0f00ff00ff00005555 .empty .empty) (.branch 0x15555ffff555555553333ffff0f0f0f0f00ff00ff0000cccc .empty .empty)))) (.branch 0x155ff55ff55555555333333330f0f0f0f0055ffff0000ffff (.branch 0x155ff000055555555333333330f0f0f0f00ff00ff0000aaaa (.branch 0x155dddddd55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555fffff55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555ffff5555aaaa333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x155ddffff55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x155ff55ff333333330f0f0f0f00ffffff00aaaaaa0000ffff (.branch 0x155ff55ff333333330f0f0f0f00ffffff005555550000ffff (.branch 0x155ff00ff55555555333333330f0f0f0f00ff00ff0000aaaa .empty .empty) .empty) (.branch 0x155ff55ff55555555333333330f0f0f0f005555550000ffff .empty .empty))) (.branch 0x155ff55ff55555555333333330f0f0f0f00ffffff000055ff (.branch 0x155ff55ff55555555333333330f0f0f0f00ff00ff00005fff (.branch 0x155ff55ff55555555333333330f0f0f0f00ccffff0000ffff (.branch 0x155ff55ff55555555333333330f0f0f0f00cccccc0000ffff .empty .empty) .empty) (.branch 0x155ff55ff55555555333333330f0f0f0f00ff00ff0000eeee .empty .empty)) (.branch 0x155ffffff333333330f0f0f0f00ff00ff005555550000ffff (.branch 0x155ff55ff55555555333377770f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x155ffffff333333330f0f0f0f00ff00ff00aaaaaa0000ffff .empty .empty))))) (.branch 0x17777777755555555333333330f0f0f0f00ff00ff0000eeee (.branch 0x16666666644444444333333330f0f0f0f00ff00ff0000ffff (.branch 0x15f5f5f5f55555555333333330f0f0f0f00ffffff000000ff (.branch 0x155ffffff5555555544cccccc0f0f0f0f00ff00ff0000ffff (.branch 0x155ffffff55555555333333330f0f0f0f00ffffff000000ff (.branch 0x155ffffff55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15f005f0055555555333333330f0f0f0f0000ffff000000ff .empty .empty)) (.branch 0x15fff5fff55555555333333330f0f0f0f00ff00ff00005fff (.branch 0x15f5f5f5f555555ff333333330f0f0f0f00ff00ff0000ffff (.branch 0x15f5f5f5f555555554c4c4c4c3f3f3f3f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x15fffffff55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x17777000055555555333333330f0f0f0f00ff00ff00008888 (.branch 0x17373737355555555404040400f0f0f0f00ff00ff0000ffff (.branch 0x173737373555555553333ffff0f0f0f0f00ff00ff0000ffff (.branch 0x16666666655555555444444440f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x17373737355555555444444440f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x177773333555555553333ffff0f0f0f0f00ff00ff0000ffff (.branch 0x17777000055555555333333330f0f0f0f00ff00ff0000cccc .empty .empty) (.branch 0x17777555555555555333333330f0f0f0f00ff00ff0000cccc .empty .empty)))) (.branch 0x17777777755555555444444440f0f0f0f00ff00ff0000ffff (.branch 0x177777777555555553333ffff0f0f0f0f00ff00ff0000aaaa (.branch 0x177777777555555553333bbbb0f0f0f0f00ff00ff0000ffff (.branch 0x17777777755555555333377770f0f0f0f00ff00ff0000ffff (.branch 0x17777777755555555333333ff0f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x177777777555555553333f3f30f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x1777777775555555533ffffff0f0f0f0f00ff00ff0000ffff (.branch 0x177777777555555553333ffff0f0f0f0f00ff00ff0000ffff .empty .empty) (.branch 0x17777777755555555404040400f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x1777777775555dddd333333330f0f0f0f00ff00ff0000ffff (.branch 0x177777777555555554444cccc0f0f0f0f00ff00ff0000ffff (.branch 0x17777777755555555444477770f0f0f0f00ff00ff0000ffff (.branch 0x17777777755555555444455550f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x177777777555555554444ffff0f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x17777777766666666555555550f0f0f0f00ff00ff0000ffff (.branch 0x1777777775f5f5f5f555555553f3f3f3f00ff00ff0000ffff .empty .empty) (.branch 0x17777ffff555555554444cccc0f0f0f0f00ff00ff0000ffff .empty .empty)))))))))
def layer6 : StateTree :=
  (.branch 0x155555555333333330f0f0f0f00ff00ff00aa00aa0000ffff0000aaaa (.branch 0x1555555553333ffff0f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000000f (.branch 0x155555555333300000f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f00ffffff000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000eeee .empty .empty) .empty) (.branch 0x155550000333333330f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x155550000333333330f0f0f0f00ff00ff0000ffff00005555 .empty .empty) .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000cccc0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff0000aaaa00005555 (.branch 0x155555555333333330f0f0f0f00ff00aa0000ffff00005555 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ff00000000ff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000fff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000cc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000aa (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000055 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000ff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000055ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00004444 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00008888 .empty .empty)))) (.branch 0x155555555333333330f0f0f0f00ff00ff0055ffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000dddd (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000c0c0 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000ccff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff000fffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000fcfc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000eeee .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff005555550000ffff .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ffffff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff00cccccc0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00aaffff0000ffff (.branch 0x155555555333333330f0f0f0f00ff00ff00aaaaaa0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff00ccffff0000ffff .empty .empty)) (.branch 0x155555555333333330fffffff0f0f0f0f00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000aaaa .empty .empty) .empty) (.branch 0x155555555333377770f0f0f0f00ff00ff0000ffff00005555 .empty .empty))))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000ff000000cc (.branch 0x15555ffff333333330f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x15555555554545454333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555544445555333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555544444444333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555540404040333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x1555555554444ffff333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555554444cccc333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty)) (.branch 0x15555dddd55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555ff55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555555555550000333333330f0f0f0f00ff00ff0000aaaa .empty .empty) .empty) (.branch 0x15555ffff333333330f0f0f0f00ff00ff0000ffff00005555 .empty .empty))) (.branch 0x177777777555555553333ffff0f0f0f0f00ff00ff0000ffff (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000cccc (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff00005555 .empty .empty) .empty) (.branch 0x155ffffff55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000ff00000055 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000ff0000000f (.branch 0x17777777755555555444444440f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000ff000000aa .empty .empty)))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccc000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaaa000000aa (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00005555000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000555500000055 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00000f0f000000ff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000555500004444 .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaaa00008888 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaaa00005555 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaaa000000ff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccc000000cc .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccc0000c0c0 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccc00008888 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccc00005555 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccc00004444 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccc0000aaaa .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff005500550000ffff00005555 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000ff00000000ff (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000f0f00000cccc .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff00aa00aa0000ffff00005555 .empty .empty)))))) (.branch 0x15555555544444444333333330f0f0f0f00ff00ff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f0303030300ff00ff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f00ff55ff00ff00ff0000ffff00005555 (.branch 0x155555555333333330f0f0f0f00ff00ff00ff00000000ffff0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff00cc00cc0000ffff0000cccc (.branch 0x155555555333333330f0f0f0f00ff00ff00cc00cc0000ffff0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff00cc00cc0000ffff00005555 .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff00ff00000000ffff00005555 (.branch 0x155555555333333330f0f0f0f00ff00ff00f000f00000ffff0000cccc .empty .empty) .empty)) (.branch 0x155555555333333330f0f0f0f00ff00ff00ff00550000ffff0000aaaa (.branch 0x155555555333333330f0f0f0f00ff00ff00ff00330000ffff0000cccc (.branch 0x155555555333333330f0f0f0f00ff00ff00ff00000000ffff0000cccc .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff00ff00aa0000ffff00005555 .empty .empty))) (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000ffff0000aaaa (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f00ffccff00ff00ff0000ffff0000cccc (.branch 0x155555555333333330f0f0f0f00ffaaff00ff00ff0000ffff0000aaaa .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000ffff00005555 .empty .empty)) (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff00aaaaaa0000ffff (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff005555550000ffff (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000ffff0000cccc .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff00cccccc0000ffff .empty .empty)))) (.branch 0x155555555333333330fff0fff0f0f0f0f00ff00ff0000ffff00005555 (.branch 0x155555555333333330f0f0f0f0f0f0f0000ff00ff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f0c0c0c0c00ff00ff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f0a0a0a0a00ff00ff0000ffff000000ff (.branch 0x155555555333333330f0f0f0f0505050500ff00ff0000ffff000000ff .empty .empty) .empty) (.branch 0x155555555333333330f0f0f0f0f000f0000ff00ff0000ffff000000ff .empty .empty)) (.branch 0x155555555333333330f0fffff0f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x155555555333333330f0fffff0f0f0f0f00ff00ff0000ffff000000ff (.branch 0x155555555333333330f0f0fff0f0f0f0f00ff00ff0000ffff000000ff .empty .empty) .empty) (.branch 0x155555555333333330fff0fff0f0f0f0f00ff00ff0000ffff00000fff .empty .empty))) (.branch 0x1555555553333ffff333333330f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333333330fffffff0f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x155555555333333330fff0fff0f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333333330fff0fff0f0f0f0f00ff00ff0000ffff0000aaaa .empty .empty) .empty) (.branch 0x15555555533333333333300000f0f0f0f00ff00ff0000ffff0000cccc .empty .empty)) (.branch 0x1555555553f3f3f3f333333330f0f0f0f00ff00ff0000ffff0000c0c0 (.branch 0x1555555553f3f3f3f333333330f0f0f0f00ff00ff0000ffff000000ff (.branch 0x15555555533ff33ff333333330f0f0f0f00ff00ff0000ffff0000cccc .empty .empty) .empty) (.branch 0x1555555553f3f3f3f333333330f0f0f0f00ffffff00ff00ff0000ffff .empty .empty))))) (.branch 0x15555dddd55555555333333330f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x15555555555000000333333330f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x15555555544444444333333330f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x15555555544444444333333330f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x15555555544444444333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x15555555544444444333333330f0f0f0f00ff00ff0000ffff00004444 .empty .empty) .empty) (.branch 0x15555555544444444333333330f0f0f0f00ff00ff0000ffff0000cccc .empty .empty)) (.branch 0x15555555550505050333333330f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x1555555554444ffff44444444333333330f0f0f0f00ff00ff0000ffff (.branch 0x1555555554444444440404040333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x1555555555050505044444444333333330f0f0f0f00ff00ff0000ffff .empty .empty))) (.branch 0x15555555555550000333333330f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x15555555555005500333333330f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x15555555555005500333333330f0f0f0f00ff00ff0000ffff0000aaff (.branch 0x15555555555005500333333330f0f0f0f00ff00ff0000ffff000000ff .empty .empty) .empty) (.branch 0x15555555555550000333333330f0f0f0f00ff00ff0000ffff00005555 .empty .empty)) (.branch 0x15555555555555500333333330f0f0f0f00ff00ff0000ffff000000ff (.branch 0x15555555555551111333333330f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x15555555555550000333333330f0f0f0f00ff00ff0000ffff0000cccc .empty .empty) .empty) (.branch 0x1555555ff55555555333333330f0f0f0f00ff00ff0000ffff000000ff .empty .empty)))) (.branch 0x155ff55ff55555555333333330f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x15555ffff55555555333333330f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000ffff0000aaaa (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000ffff000000ff .empty .empty) .empty) (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000ffff0000cccc .empty .empty)) (.branch 0x155ff55ff55555555333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x15555ffff555555554444cccc333333330f0f0f0f00ff00ff0000ffff (.branch 0x15555ffff5555555544444444333333330f0f0f0f00ff00ff0000ffff .empty .empty) .empty) (.branch 0x155ff55ff55555555333333330f0f0f0f00ff00ff0000ffff000055ff .empty .empty))) (.branch 0x15f5f5f5f55555555333333330f0f0f0f00ff00ff0000ffff000000ff (.branch 0x155ffffff55555555333333330f0f0f0f00ffffff00ff00ff0000ffff (.branch 0x155ff55ff5555ffff55555555333333330f0f0f0f00ff00ff0000ffff (.branch 0x155ff55ff55555555333333330f0f0f0f00ff00ff0000ffff0000cccc .empty .empty) .empty) (.branch 0x155ffffff5555ffff55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty)) (.branch 0x17777777755555555333333330f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x17777777755555555333333330f0f0f0f00ff00ff0000ffff00008888 (.branch 0x15f5f5f5f55555555333333330f0f0f0f00ffffff00ff00ff0000ffff .empty .empty) .empty) (.branch 0x1777777775555555544444444333333330f0f0f0f00ff00ff0000ffff .empty .empty)))))))
def layer7 : StateTree :=
  (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000cccc (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff00005555 (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff000000ff .empty .empty) (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff0000aaaa .empty .empty)) (.branch 0x15555555544444444333333330f0f0f0f00ff00ff0000ffff (.branch 0x155555555333333330f0f0f0f00ffffff00ff00ff0000ffff .empty .empty) (.branch 0x15555ffff55555555333333330f0f0f0f00ff00ff0000ffff .empty .empty)))
def layer8 : StateTree :=
  (.branch 0x155555555333333330f0f0f0f00ff00ff0000ffff .empty .empty)

def table : Nat → StateTree
  | 3 => layer3
  | 4 => layer4
  | 5 => layer5
  | 6 => layer6
  | 7 => layer7
  | 8 => layer8
  | _ => .empty

def firstTerminal : Nat → StateTree
  | 3 => (.branch 0x1555555553333ffff0fff0fff000f333f .empty .empty)
  | _ => .empty

end Certificate46868.Pin0

namespace Certificate46868.Pin0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem level7Checked : checkLevel cuts goal ConcreteSymmetries.pin0Perms table 7 = true := by
  decide +kernel
end Certificate46868.Pin0
