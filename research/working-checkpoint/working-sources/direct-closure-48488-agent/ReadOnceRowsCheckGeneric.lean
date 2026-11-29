import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Outside.L_meta_48488

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl


private theorem tightStep {mask goal k a b op : Nat} {S : Finset Nat} {keepA keepB : Bool}
    (fresh : binOp mask op a b ∉ S) (tight : S.card = k + 2)
    (child : LiveBin mask goal k
      (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S)))) :
    keepA = false ∧ keepB = false ∧
      (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))).card = k + 1 := by
  have h1 := dropIf_card_le (!keepB) b S
  have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
  have hnot : binOp mask op a b ∉ dropIf (!keepA) a (dropIf (!keepB) b S) :=
    fun h => fresh (dropIf_subset _ _ _ (dropIf_subset _ _ _ h))
  have h3 := Finset.card_insert_of_notMem hnot
  have h4 := liveBin_card_le child
  have first : (dropIf (!keepB) b S).card = k + 1 := by omega
  have second : (dropIf (!keepA) a (dropIf (!keepB) b S)).card = k := by omega
  refine ⟨?_, ?_, by omega⟩
  · cases keepA
    · rfl
    · change (dropIf (!keepB) b S).card = k at second
      omega
  · cases keepB
    · rfl
    · change S.card = k + 1 at first
      omega

abbrev CareRows (mask : Nat) := {i : Nat // mask.testBit i = true}

def rowBits (mask w : Nat) (r : CareRows mask) : Bool := w.testBit r.val

def SignedRows {Row : Type} (Q : Finset Nat → (Row → Bool) → Prop) (S : Finset Nat)
    (f : Row → Bool) : Prop := Q S f ∧ Q S (fun r => !f r)

def RowJoin {Row : Type} (Q : Finset Nat → (Row → Bool) → Prop) : Prop :=
  ∀ A B f g, Disjoint A B → Q A f → Q B g →
    Q (A ∪ B) (fun r => f r && g r) ∧ Q (A ∪ B) (fun r => f r || g r)

def ReadOnceRows {Row : Type} (column : Nat → Row → Bool) (S : Finset Nat)
    (f : Row → Bool) : Prop :=
  ∀ Q : Finset Nat → (Row → Bool) → Prop,
    (∀ i, SignedRows Q {i} (column i)) → RowJoin Q → Q S f

private theorem signedNot {Row : Type} {Q : Finset Nat → (Row → Bool) → Prop}
    {A : Finset Nat} {f : Row → Bool} (h : SignedRows Q A f) :
    SignedRows Q A (fun r => !f r) := ⟨h.2, by simpa using h.1⟩

private theorem signedJoin {Row : Type} {Q : Finset Nat → (Row → Bool) → Prop}
    (join : RowJoin Q) {A B : Finset Nat} {f g : Row → Bool} (disj : Disjoint A B)
    (ha : SignedRows Q A f) (hb : SignedRows Q B g) :
    SignedRows Q (A ∪ B) (fun r => f r && g r) ∧
      SignedRows Q (A ∪ B) (fun r => f r || g r) := by
  have direct := join _ _ _ _ disj ha.1 hb.1
  have flipped := join _ _ _ _ disj ha.2 hb.2
  exact ⟨⟨direct.1, by simpa only [Bool.not_and] using flipped.2⟩,
    ⟨direct.2, by simpa only [Bool.not_or] using flipped.1⟩⟩

private theorem rowBitsAnd (mask a b : Nat) :
    rowBits mask (a &&& b) = fun r => rowBits mask a r && rowBits mask b r := by
  funext r; exact Nat.testBit_and a b r.val

private theorem rowBitsOr (mask a b : Nat) :
    rowBits mask (a ||| b) = fun r => rowBits mask a r || rowBits mask b r := by
  funext r; exact Nat.testBit_or a b r.val

private theorem rowBitsFlip (mask w : Nat) : rowBits mask (mask ^^^ w) = fun r => !rowBits mask w r := by
  funext r
  simp [rowBits, Nat.testBit_xor, r.property]

private theorem signedCanon {mask w : Nat} {Q : Finset Nat → (CareRows mask → Bool) → Prop}
    {A : Finset Nat} (h : SignedRows Q A (rowBits mask w)) :
    SignedRows Q A (rowBits mask (canon mask w)) := by
  have eq : rowBits mask (w &&& mask) = rowBits mask w := by
    funext r; simp [rowBits, Nat.testBit_and, r.property]
  have raw : canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask) := by
    rcases canon_cases mask w with ⟨hz, hz' | hf⟩ | ⟨_, hor⟩
    · exact Or.inl (hz.trans hz'.symm)
    · right; rw [hz, hf, Nat.xor_self]
    · exact hor
  rcases raw with hc | hc
  · rwa [hc, eq]
  · rw [hc, rowBitsFlip, eq]
    exact signedNot h

private theorem signedBinOp {mask op a b : Nat} {Q : Finset Nat → (CareRows mask → Bool) → Prop}
    (join : RowJoin Q) {A B : Finset Nat} (disj : Disjoint A B)
    (ha : SignedRows Q A (rowBits mask a)) (hb : SignedRows Q B (rowBits mask b)) :
    SignedRows Q (A ∪ B) (rowBits mask (binOp mask op a b)) := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;>
    simp only [bsel_true, bsel_false]
  all_goals apply signedCanon
  all_goals simp only [rowBitsAnd, rowBitsOr, rowBitsFlip]
  all_goals first
    | exact (signedJoin join disj ha hb).1
    | exact (signedJoin join disj ha hb).2
    | exact (signedJoin join disj ha (signedNot hb)).1
    | exact (signedJoin join disj (signedNot ha) hb).1

private theorem tightReadOnceCore {mask goal k : Nat} {S : Finset Nat}
    (live : LiveBin mask goal k S) (tight : S.card = k + 1)
    {Q : Finset Nat → (CareRows mask → Bool) → Prop} (join : RowJoin Q)
    (support : Nat → Finset Nat)
    (each : ∀ w ∈ S, SignedRows Q (support w) (rowBits mask w))
    (separate : (S : Set Nat).PairwiseDisjoint support) :
    SignedRows Q (S.biUnion support) (rowBits mask goal) := by
  induction live generalizing support with
  | done => simpa using each goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab _ _ _ _ hf keepA keepB live ih =>
    obtain ⟨rfl, rfl, tight'⟩ := tightStep hf tight live
    simp only [Bool.not_false, dropIf, ite_true] at tight' ih
    let z := binOp mask op a b
    let rest := (S.erase b).erase a
    let next := fun w => if w = z then support a ∪ support b else support w
    have old {w : Nat} (hw : w ∈ rest) : w ≠ a ∧ w ≠ b ∧ w ∈ S := by
      simpa only [rest, Finset.mem_erase, and_assoc] using hw
    have same {w : Nat} (hw : w ∈ rest) : next w = support w := by
      have hne : w ≠ z := fun e => (show z ∉ S from hf) (e ▸ (old hw).2.2)
      simp [next, hne]
    have disjointOld {w : Nat} (hw : w ∈ rest) : Disjoint (support a ∪ support b) (support w) :=
      Finset.disjoint_union_left.mpr ⟨separate ha (old hw).2.2 (old hw).1.symm,
        separate hb (old hw).2.2 (old hw).2.1.symm⟩
    have each' : ∀ w ∈ insert z rest, SignedRows Q (next w) (rowBits mask w) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simpa only [next, ite_true] using
          (signedBinOp (op := op) join (separate ha hb hab) (each a ha) (each b hb))
      · rw [same hw]; exact each w (old hw).2.2
    have separate' : ((insert z rest : Finset Nat) : Set Nat).PairwiseDisjoint next := by
      intro u hu v hv huv
      change Disjoint (next u) (next v)
      rcases Finset.mem_insert.mp hu with rfl | hu <;> rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (huv rfl).elim
      · simpa only [next, ite_true, same hv] using disjointOld hv
      · simpa only [next, ite_true, same hu] using (disjointOld hu).symm
      · rw [same hu, same hv]; exact separate (old hu).2.2 (old hv).2.2 huv
    have oldSet : insert a (insert b rest) = S := by
      rw [Finset.insert_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hab, ha⟩),
        Finset.insert_erase hb]
    have sameUnion : (insert z rest).biUnion next = S.biUnion support := by
      have remain : rest.biUnion next = rest.biUnion support := Finset.biUnion_congr rfl (fun _ hw => same hw)
      calc
        _ = (support a ∪ support b) ∪ rest.biUnion support := by
          rw [Finset.biUnion_insert, remain]; simp only [next, ite_true]
        _ = _ := by rw [← oldSet, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
    rw [← sameUnion]
    exact ih tight' next each' separate'

theorem liveBin_tight_readOnce {mask goal k : Nat} {S : Finset Nat}
    (live : LiveBin mask goal k S) (tight : S.card = k + 1) :
    ReadOnceRows (rowBits mask) S (rowBits mask goal) := by
  intro Q leaf join
  have sep : (S : Set Nat).PairwiseDisjoint (fun w => ({w} : Finset Nat)) := by
    intro a _ b _ h
    simpa using h
  have yes := tightReadOnceCore live tight join (fun w => {w}) (fun w _ => leaf w) sep
  simpa [Finset.biUnion_singleton] using yes.1


def AgreeOnRows {Row : Type} (column : Nat → Row → Bool) (S : Finset Nat) (r s : Row) : Prop :=
  ∀ w ∈ S, column w r = column w s

def DependsOnRows {Row : Type} (column : Nat → Row → Bool) (S : Finset Nat)
    (f : Row → Bool) : Prop :=
  ∀ ⦃r s⦄, AgreeOnRows column S r s → f r = f s

def MatchesRows {Row : Type} (pos neg : Set Row) (f : Row → Bool) : Prop :=
  (∀ r ∈ pos, f r = true) ∧ ∀ r ∈ neg, f r = false

def ForcedRows {Row : Type} (column : Nat → Row → Bool) (S : Finset Nat)
    (labeled other : Set Row) : Set Row :=
  {r | r ∈ other ∧ ∃ s ∈ labeled, AgreeOnRows column S r s}

def SeparatedRows {Row : Type} (column : Nat → Row → Bool) (S : Finset Nat)
    (pos neg : Set Row) : Prop :=
  ∀ r ∈ pos, ∀ s ∈ neg, ¬ AgreeOnRows column S r s

private theorem sameLeafRows {Row : Type} {column : Nat → Row → Bool} (i : Nat) :
    SignedRows (DependsOnRows column) {i} (column i) := by
  constructor <;> intro r s h
  · exact h i (Finset.mem_singleton_self i)
  · dsimp only
    rw [h i (Finset.mem_singleton_self i)]

private theorem sameJoinRows {Row : Type} {column : Nat → Row → Bool} :
    RowJoin (DependsOnRows column) := by
  intro A B f g _ hf hg
  constructor <;> intro r s h <;> dsimp only <;>
    rw [hf (fun w hw => h w (Finset.mem_union_left _ hw)),
      hg (fun w hw => h w (Finset.mem_union_right _ hw))]

theorem readOnceRows_depends {Row : Type} {column : Nat → Row → Bool} {S : Finset Nat}
    {f : Row → Bool} (readOnce : ReadOnceRows column S f) : DependsOnRows column S f :=
  readOnce _ sameLeafRows sameJoinRows

theorem dependsOnRows_sep {Row : Type} {column : Nat → Row → Bool} {S : Finset Nat}
    {f : Row → Bool} {pos neg : Set Row} (dep : DependsOnRows column S f)
    (fits : MatchesRows pos neg f) : SeparatedRows column S pos neg := by
  intro p hp n hn same
  have opposite := dep same
  rw [fits.1 p hp, fits.2 n hn] at opposite
  exact Bool.noConfusion opposite

theorem forcedRows_and {Row : Type} {column : Nat → Row → Bool} {A B : Finset Nat}
    {f g : Row → Bool} {pos neg : Set Row} (hf : DependsOnRows column A f)
    (hg : DependsOnRows column B g) (ok : MatchesRows pos neg (fun r => f r && g r)) :
    MatchesRows pos (ForcedRows column B pos neg) f ∧
      MatchesRows pos (ForcedRows column A pos neg) g := by
  have both (r : Row) (hr : r ∈ pos) : f r = true ∧ g r = true := Bool.and_eq_true_iff.mp (ok.1 r hr)
  constructor
  · refine ⟨fun r hr => (both r hr).1, ?_⟩
    rintro r ⟨hn, p, hp, same⟩
    have other := (hg same).trans (both p hp).2
    simpa only [other, Bool.and_true] using ok.2 r hn
  · refine ⟨fun r hr => (both r hr).2, ?_⟩
    rintro r ⟨hn, p, hp, same⟩
    have other := (hf same).trans (both p hp).1
    simpa only [other, Bool.true_and] using ok.2 r hn

theorem forcedRows_or {Row : Type} {column : Nat → Row → Bool} {A B : Finset Nat}
    {f g : Row → Bool} {pos neg : Set Row} (hf : DependsOnRows column A f)
    (hg : DependsOnRows column B g) (ok : MatchesRows pos neg (fun r => f r || g r)) :
    MatchesRows (ForcedRows column B neg pos) neg f ∧
      MatchesRows (ForcedRows column A neg pos) neg g := by
  have both (r : Row) (hr : r ∈ neg) : f r = false ∧ g r = false := Bool.or_eq_false_iff.mp (ok.2 r hr)
  constructor
  · refine ⟨?_, fun r hr => (both r hr).1⟩
    rintro r ⟨hp, n, hn, same⟩
    have other := (hg same).trans (both n hn).2
    simpa only [other, Bool.or_false] using ok.1 r hp
  · refine ⟨?_, fun r hr => (both r hr).2⟩
    rintro r ⟨hp, n, hn, same⟩
    have other := (hf same).trans (both n hn).1
    simpa only [other, Bool.false_or] using ok.1 r hp

theorem readOnceRows_dp {Row : Type} {column : Nat → Row → Bool}
    {pass : Finset Nat → Set Row → Set Row → Prop}
    (lit : ∀ i P N, MatchesRows P N (column i) ∨ MatchesRows P N (fun r => !column i r) →
      pass {i} P N)
    (joinAnd : ∀ A B P N, A.Nonempty → B.Nonempty → Disjoint A B → SeparatedRows column (A ∪ B) P N →
      pass A P (ForcedRows column B P N) → pass B P (ForcedRows column A P N) → pass (A ∪ B) P N)
    (joinOr : ∀ A B P N, A.Nonempty → B.Nonempty → Disjoint A B → SeparatedRows column (A ∪ B) P N →
      pass A (ForcedRows column B N P) N → pass B (ForcedRows column A N P) N → pass (A ∪ B) P N)
    {S : Finset Nat} {f : Row → Bool} {pos neg : Set Row}
    (readOnce : ReadOnceRows column S f) (fits : MatchesRows pos neg f) : pass S pos neg := by
  let Q := fun A f => A.Nonempty ∧ DependsOnRows column A f ∧ ∀ P N, MatchesRows P N f → pass A P N
  have leaves : ∀ i, SignedRows Q {i} (column i) := by
    intro i
    have h := sameLeafRows (column := column) i
    exact ⟨⟨⟨i, Finset.mem_singleton_self i⟩, h.1, fun P N hm => lit i P N (Or.inl hm)⟩,
      ⟨⟨i, Finset.mem_singleton_self i⟩, h.2, fun P N hm => lit i P N (Or.inr hm)⟩⟩
  have joins : RowJoin Q := by
    intro A B u v hAB hA hB
    have d := sameJoinRows A B u v hAB hA.2.1 hB.2.1
    have ne : (A ∪ B).Nonempty := hA.1.mono (Finset.subset_union_left)
    refine ⟨⟨ne, d.1, ?_⟩, ⟨ne, d.2, ?_⟩⟩
    · intro P N ok
      have h := forcedRows_and hA.2.1 hB.2.1 ok
      exact joinAnd A B P N hA.1 hB.1 hAB (dependsOnRows_sep d.1 ok) (hA.2.2 _ _ h.1) (hB.2.2 _ _ h.2)
    · intro P N ok
      have h := forcedRows_or hA.2.1 hB.2.1 ok
      exact joinOr A B P N hA.1 hB.1 hAB (dependsOnRows_sep d.2 ok) (hA.2.2 _ _ h.1) (hB.2.2 _ _ h.2)
  exact (readOnce Q leaves joins).2.2 pos neg fits

theorem tightRows_refute {mask goal cap k : Nat} {S : Finset Nat}
    {pass : Finset Nat → Set (CareRows mask) → Set (CareRows mask) → Prop}
    (sound : ∀ {xs f P N}, ReadOnceRows (rowBits mask) xs f → MatchesRows P N f → pass xs P N)
    (reject : ¬pass S {r | rowBits mask goal r = true} {r | rowBits mask goal r = false})
    (tight : S.card = cap + 1) (hk : k ≤ cap) (live : LiveBin mask goal k S) : False := by
  have lower := liveBin_card_le live
  have hit := liveBin_tight_readOnce live (show S.card = k + 1 by omega)
  exact reject (sound hit ⟨fun _ hr => hr, fun _ hr => hr⟩)


def roUnion (a b : Nat × Nat) : Nat × Nat :=
  match a, b with
  | (ap, an), (bp, bn) =>
    forceW (Nat.lor ap bp) fun p => forceW (Nat.lor an bn) fun n => (p, n)

def roClash : List Nat → Nat → Nat → Nat × Nat
  | [], p, n => bsel (Nat.beq p 0 || Nat.beq n 0) (0, 0) (p, n)
  | w :: ws, p, n => bsel (Nat.beq p 0 || Nat.beq n 0) (0, 0)
    (forceW (Nat.land p w) fun up => forceW (Nat.land n w) fun dn =>
      roUnion (roClash ws up dn) (roClash ws (Nat.xor p up) (Nat.xor n dn)))

def roScanSplit {α : Type} : List α → (List α → List α → Bool) → Bool
  | [], test => test [] []
  | w :: ws, test => roScanSplit ws fun a b =>
    bsel (test (w :: a) b) true (test a (w :: b))

def roTryPair (go : List Nat → Nat → Nat → Bool) (a b : List Nat) (p n : Nat) : Bool :=
  match roClash a p n, roClash b p n with
  | (ap, an), (bp, bn) =>
    bsel (bsel (Nat.beq (Nat.land an bn) 0)
      (bsel (go a p bn) (go b p an) false) false) true
      (bsel (Nat.beq (Nat.land ap bp) 0) (bsel (go a bp n) (go b ap n) false) false)

def roPassCore (go : List Nat → Nat → Nat → Bool) : List Nat → Nat → Nat → Bool
  | w :: a :: ws, p, n => roScanSplit (a :: ws) fun l r =>
    bsel r.isEmpty false (roTryPair go (w :: l) r p n)
  | _, _, _ => true

def roPassRows (budget : Nat) : List Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ => true) (fun _ go ws p n =>
    bsel (Nat.beq p 0 || Nat.beq n 0) true (roPassCore go ws p n)) budget


private theorem roL (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem roX (a b : Nat) : Nat.xor a b = a ^^^ b := rfl

private theorem roUnion_eq (a b : Nat × Nat) : roUnion a b = (a.1 ||| b.1, a.2 ||| b.2) := by
  cases a; cases b; simp only [roUnion, forceW_eq]; rfl

private theorem roClash_swap (ws : List Nat) (p n : Nat) :
    roClash ws n p = (roClash ws p n).swap := by
  induction ws generalizing p n with
  | nil =>
    simp only [roClash, Bool.or_comm (Nat.beq n 0)]
    cases Nat.beq p 0 || Nat.beq n 0 <;> rfl
  | cons w ws ih =>
    simp only [roClash, Bool.or_comm (Nat.beq n 0), forceW_eq]
    cases Nat.beq p 0 || Nat.beq n 0
    · simp only [bsel_false]
      rw [ih (Nat.land p w) (Nat.land n w), ih (Nat.xor p (Nat.land p w)) (Nat.xor n (Nat.land n w))]
      simp [roUnion_eq, Prod.swap]
    · rfl

private theorem roCutBit (p w i : Nat) : (p ^^^ (p &&& w)).testBit i = (p.testBit i && !w.testBit i) := by
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases p.testBit i <;> cases w.testBit i <;> rfl

theorem roClash_neg (ws : List Nat) (p n i : Nat) :
    (roClash ws p n).2.testBit i = true ↔
      n.testBit i = true ∧ ∃ j, p.testBit j = true ∧ ∀ w ∈ ws, w.testBit i = w.testBit j := by
  induction ws generalizing p n with
  | nil =>
    by_cases hp : p = 0
    · simp [roClash, hp, bsel]
    · by_cases hn : n = 0
      · simp [roClash, hn, bsel]
      · have hit := Nat.exists_testBit_of_ne_zero hp
        simp [roClash, beq_false_ne hp, beq_false_ne hn, bsel, hit]
  | cons w ws ih =>
    by_cases hp : p = 0
    · simp [roClash, hp, bsel]
    · by_cases hn : n = 0
      · simp [roClash, hn, bsel]
      · simp only [roClash, beq_false_ne hp, beq_false_ne hn, Bool.false_or, bsel_false, forceW_eq,
          roUnion_eq, Nat.testBit_or, Bool.or_eq_true, ih, roL, roX, Nat.testBit_and, roCutBit, Bool.and_eq_true]
        constructor
        · rintro (⟨⟨ni, wi⟩, j, ⟨pj, wj⟩, h⟩ | ⟨⟨ni, wi⟩, j, ⟨pj, wj⟩, h⟩)
          · refine ⟨ni, j, pj, ?_⟩
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact wi.trans wj.symm
            · exact h v hv
          · refine ⟨ni, j, pj, ?_⟩
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · simp only [Bool.not_eq_true'] at wi wj
              exact wi.trans wj.symm
            · exact h v hv
        · rintro ⟨ni, j, pj, h⟩
          have eq := h w List.mem_cons_self
          have tail v hv := h v (List.mem_cons_of_mem _ hv)
          cases wi : w.testBit i
          · exact Or.inr ⟨⟨ni, rfl⟩, j, ⟨pj, by simp only [←eq, wi, Bool.not_false]⟩, tail⟩
          · exact Or.inl ⟨⟨ni, rfl⟩, j, ⟨pj, eq.symm.trans wi⟩, tail⟩

def EncRows (mask bits : Nat) : Set (CareRows mask) := {r | bits.testBit r.val = true}

private theorem roMaskBit {mask w i : Nat} (hm : Masked mask w) (hi : w.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) hm
  simpa only [Nat.testBit_and, hi, Bool.true_and] using h

private theorem roClash_masked {mask p n : Nat} (ws : List Nat) (hn : Masked mask n) :
    Masked mask (roClash ws p n).2 := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [Nat.testBit_and]
  cases h : (roClash ws p n).2.testBit r
  · rfl
  · rw [roMaskBit hn ((roClash_neg ws p n r).mp h).1]
    rfl

private theorem roClash_enc {mask p n : Nat} {ws : List Nat} {A : Finset Nat}
    (ha : ws.toFinset = A) (hp : Masked mask p) : EncRows mask (roClash ws p n).2 =
      ForcedRows (rowBits mask) A (EncRows mask p) (EncRows mask n) := by
  ext r
  change (roClash ws p n).2.testBit r.val = true ↔
    n.testBit r.val = true ∧ ∃ s : CareRows mask, p.testBit s.val = true ∧ AgreeOnRows (rowBits mask) A r s
  rw [roClash_neg, ← ha]
  constructor
  · rintro ⟨hn, j, hj, ex⟩
    exact ⟨hn, ⟨j, roMaskBit hp hj⟩, hj, fun w hw => ex w (List.mem_toFinset.mp hw)⟩
  · rintro ⟨hn, j, hj, ex⟩
    exact ⟨hn, j.val, hj, fun w hw => ex w (List.mem_toFinset.mpr hw)⟩

private theorem roNoClashOverlap {mask p n : Nat} {A B : Finset Nat} {xs ys : List Nat}
    (ha : xs.toFinset = A) (hb : ys.toFinset = B) (hp : Masked mask p) (hn : Masked mask n)
    (sep : SeparatedRows (rowBits mask) A (EncRows mask p)
      (ForcedRows (rowBits mask) B (EncRows mask p) (EncRows mask n))) :
    (roClash xs p n).2 &&& (roClash ys p n).2 = 0 := by
  by_contra hz
  obtain ⟨i, hw⟩ := Nat.exists_testBit_of_ne_zero hz
  simp only [Nat.testBit_and, Bool.and_eq_true] at hw
  let r : CareRows mask := ⟨i, roMaskBit (roClash_masked xs hn) hw.1⟩
  have ra : r ∈ ForcedRows (rowBits mask) A (EncRows mask p) (EncRows mask n) := by
    rw [← roClash_enc ha hp]; exact hw.1
  have rb : r ∈ ForcedRows (rowBits mask) B (EncRows mask p) (EncRows mask n) := by
    rw [← roClash_enc hb hp]; exact hw.2
  obtain ⟨_, s, hs, fromS⟩ := ra
  exact sep s hs r rb (fun w hw => (fromS w hw).symm)

private theorem roSepSwap {Row : Type} {column : Nat → Row → Bool} {A : Finset Nat} {P N : Set Row}
    (sep : SeparatedRows column A P N) : SeparatedRows column A N P :=
  fun n hn p hp hnP => sep p hp n hn (fun w hw => (hnP w hw).symm)


private theorem roScanSplit_complete (ws : List Nat) (side : Nat → Bool) (test : List Nat → List Nat → Bool)
    (h : test (ws.filter side) (ws.filter fun w => !side w) = true) : roScanSplit ws test = true := by
  induction ws generalizing test with
  | nil => exact h
  | cons w ws ih =>
    rw [roScanSplit]
    apply ih
    cases hw : side w
    · simp only [List.filter_cons, hw, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at h
      rw [h]
      cases test (w :: ws.filter side) (ws.filter fun v => !side v) <;> rfl
    · simp only [List.filter_cons, hw, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h
      rw [h]; rfl

private theorem roSelAnd (a b : Bool) : bsel a b false = (a && b) := by cases a <;> rfl
private theorem roSelOr (a b : Bool) : bsel a true b = (a || b) := by cases a <;> rfl

private theorem roTryPair_eq (go : List Nat → Nat → Nat → Bool) (a b : List Nat) (p n : Nat) :
    roTryPair go a b p n =
      ((Nat.beq ((roClash a p n).2 &&& (roClash b p n).2) 0 &&
        (go a p (roClash b p n).2 && go b p (roClash a p n).2)) ||
       (Nat.beq ((roClash a p n).1 &&& (roClash b p n).1) 0 &&
        (go a (roClash b p n).1 n && go b (roClash a p n).1 n))) := by
  unfold roTryPair
  generalize roClash a p n = ra
  generalize roClash b p n = rb
  cases ra; cases rb; simp only [roSelOr, roSelAnd, roL]

private theorem roTryPair_swap (go : List Nat → Nat → Nat → Bool) (a b : List Nat) (p n : Nat) :
    roTryPair go a b p n = roTryPair go b a p n := by
  simp only [roTryPair_eq, Bool.and_comm, Nat.and_comm]

private theorem roFilterSupport {ws : List Nat} {A B : Finset Nat} (h : ws.toFinset = A ∪ B)
    (disj : Disjoint A B) :
    (ws.filter fun w => decide (w ∈ A)).toFinset = A ∧
      (ws.filter fun w => !decide (w ∈ A)).toFinset = B := by
  constructor <;> ext w
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rw [← List.mem_toFinset, h, Finset.mem_union]
    tauto
  · simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [← List.mem_toFinset, h, Finset.mem_union]
    constructor
    · rintro ⟨hw | hw, no⟩
      · exact (no hw).elim
      · exact hw
    · exact fun hw => ⟨Or.inr hw, fun ha => Finset.disjoint_left.mp disj ha hw⟩

private theorem roCore_pick {w y p n : Nat} {tail : List Nat} {A B : Finset Nat}
    (go : List Nat → Nat → Nat → Bool) (h : (w :: y :: tail).toFinset = A ∪ B)
    (disj : Disjoint A B) (lead : w ∈ A) (nonempty : B.Nonempty) (nd : (w :: y :: tail).Nodup)
    (hit : ∀ a b, a.toFinset = A → b.toFinset = B → a.Nodup → b.Nodup → roTryPair go a b p n = true) :
    roPassCore go (w :: y :: tail) p n = true := by
  let select := fun v => decide (v ∈ A)
  let a := ((y :: tail).filter select)
  let b := ((y :: tail).filter fun v => !select v)
  have pass := roFilterSupport h disj
  have hi : select w = true := decide_eq_true lead
  have al : (w :: y :: tail).filter select = w :: a := by simp [List.filter_cons, hi, a]
  have br : ((w :: y :: tail).filter fun v => !select v) = b := by simp [List.filter_cons, hi, b]
  change ((w :: y :: tail).filter select).toFinset = A ∧
    ((w :: y :: tail).filter fun v => !select v).toFinset = B at pass
  have an := nd.filter select
  have bn := nd.filter (fun v => !select v)
  rw [al, br] at pass
  rw [al] at an
  rw [br] at bn
  have nb : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr fun e =>
    nonempty.ne_empty (pass.2.symm.trans (by simp [e]))
  have ready := hit (w :: a) b pass.1 pass.2 an bn
  unfold roPassCore
  apply roScanSplit_complete _ select
  change bsel b.isEmpty false (roTryPair go (w :: a) b p n) = true
  rw [nb]
  exact ready

private theorem roCore_complete {go : List Nat → Nat → Nat → Bool} {ws : List Nat} {p n : Nat}
    {A B : Finset Nat} (h : ws.toFinset = A ∪ B) (disj : Disjoint A B)
    (na : A.Nonempty) (nb : B.Nonempty) (nd : ws.Nodup)
    (hit : ∀ a b, a.toFinset = A → b.toFinset = B → a.Nodup → b.Nodup → roTryPair go a b p n = true) :
    roPassCore go ws p n = true := by
  rcases ws with _ | ⟨w, _ | ⟨y, tail⟩⟩
  · rfl
  · rfl
  · have hw : w ∈ A ∪ B := h ▸ List.mem_toFinset.mpr List.mem_cons_self
    rcases Finset.mem_union.mp hw with ha | hb
    · exact roCore_pick go h disj ha nb nd hit
    · rw [Finset.union_comm] at h
      apply roCore_pick go h disj.symm hb na nd
      intro a b ha hb hna hnb
      rw [roTryPair_swap]; exact hit b a hb ha hnb hna

private def RowExec (mask : Nat) (A : Finset Nat) (P N : Set (CareRows mask)) : Prop :=
  SeparatedRows (rowBits mask) A P N ∧ ∀ (xs : List Nat) (p n : Nat),
    xs.toFinset = A → xs.Nodup → Masked mask p → Masked mask n →
    EncRows mask p = P → EncRows mask n = N → ∀ gas, roPassRows gas xs p n = true

private theorem roExec_leaf (mask i : Nat) (P N : Set (CareRows mask))
    (fit : MatchesRows P N (rowBits mask i) ∨ MatchesRows P N (fun r => !rowBits mask i r)) :
    RowExec mask {i} P N := by
  refine ⟨?_, ?_⟩
  · have dep := sameLeafRows (column := rowBits mask) i
    exact fit.elim (dependsOnRows_sep dep.1) (dependsOnRows_sep dep.2)
  · intro xs p n hxs nd _ _ _ _ gas
    have h := List.toFinset_card_of_nodup nd
    rw [hxs, Finset.card_singleton] at h
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp h.symm
    cases gas
    · rfl
    · change bsel (p.beq 0 || n.beq 0) true true = true
      cases p.beq 0 || n.beq 0 <;> rfl

private theorem roExec_and (mask : Nat) (A B : Finset Nat) (P N : Set (CareRows mask))
    (na : A.Nonempty) (nb : B.Nonempty) (disj : Disjoint A B) (sep : SeparatedRows (rowBits mask) (A ∪ B) P N)
    (aOK : RowExec mask A P (ForcedRows (rowBits mask) B P N))
    (bOK : RowExec mask B P (ForcedRows (rowBits mask) A P N)) : RowExec mask (A ∪ B) P N := by
  refine ⟨sep, ?_⟩
  intro xs p n hxs nd hp hn eP eN gas
  subst P; subst N
  cases gas with
  | zero => rfl
  | succ k =>
    change bsel (p.beq 0 || n.beq 0) true (roPassCore (roPassRows k) xs p n) = true
    suffices h : roPassCore (roPassRows k) xs p n = true by
      rw [h]; cases p.beq 0 || n.beq 0 <;> rfl
    apply roCore_complete hxs disj na nb nd
    intro a b ha hb hna hnb
    have h := roNoClashOverlap ha hb hp hn aOK.1
    have hA := aOK.2 a p _ ha hna hp (roClash_masked b hn) rfl (roClash_enc hb hp) k
    have hB := bOK.2 b p _ hb hnb hp (roClash_masked a hn) rfl (roClash_enc ha hp) k
    simp only [roTryPair_eq, h, Nat.beq_refl, hA, hB, Bool.true_and, Bool.true_or]

private theorem roExec_or (mask : Nat) (A B : Finset Nat) (P N : Set (CareRows mask))
    (na : A.Nonempty) (nb : B.Nonempty) (disj : Disjoint A B) (sep : SeparatedRows (rowBits mask) (A ∪ B) P N)
    (aOK : RowExec mask A (ForcedRows (rowBits mask) B N P) N)
    (bOK : RowExec mask B (ForcedRows (rowBits mask) A N P) N) : RowExec mask (A ∪ B) P N := by
  refine ⟨sep, ?_⟩
  intro xs p n hxs nd hp hn eP eN gas
  subst P; subst N
  cases gas with
  | zero => rfl
  | succ k =>
    change bsel (p.beq 0 || n.beq 0) true (roPassCore (roPassRows k) xs p n) = true
    suffices h : roPassCore (roPassRows k) xs p n = true by
      rw [h]; cases p.beq 0 || n.beq 0 <;> rfl
    apply roCore_complete hxs disj na nb nd
    intro a b ha hb hna hnb
    have h := roNoClashOverlap ha hb hn hp (roSepSwap aOK.1)
    have hA := aOK.2 a _ n ha hna (roClash_masked b hp) hn (roClash_enc hb hn) rfl k
    have hB := bOK.2 b _ n hb hnb (roClash_masked a hp) hn (roClash_enc ha hn) rfl k
    have eqA : (roClash a p n).1 = (roClash a n p).2 := by rw [roClash_swap a p n]; rfl
    have eqB : (roClash b p n).1 = (roClash b n p).2 := by rw [roClash_swap b p n]; rfl
    simp only [roTryPair_eq, eqA, eqB, h, Nat.beq_refl, hA, hB, Bool.true_and, Bool.or_true]

theorem readOnceRowsF_refutes_tight {mask goal cap k gas : Nat} {words : List Nat}
    (maskedGoal : Masked mask goal) (nd : words.Nodup) (tight : words.length = cap + 1)
    (reject : roPassRows gas words goal (mask ^^^ goal) = false) (budget : k ≤ cap)
    (live : LiveBin mask goal k words.toFinset) : False := by
  have neg : EncRows mask (mask ^^^ goal) = {r | rowBits mask goal r = false} := by
    ext r
    change rowBits mask (mask ^^^ goal) r = true ↔ rowBits mask goal r = false
    simp [rowBitsFlip]
  have maskedNeg : Masked mask (mask ^^^ goal) := by
    unfold Masked; rw [masked_sub_xor (masked_self mask), maskedGoal]
  refine tightRows_refute (pass := RowExec mask)
    (readOnceRows_dp (roExec_leaf mask) (roExec_and mask) (roExec_or mask)) ?_ ?_ budget live
  · intro pass
    have accepted := pass.2 words goal (mask ^^^ goal) rfl nd maskedGoal maskedNeg rfl neg gas
    exact Bool.noConfusion (accepted.symm.trans reject)
  · exact (List.toFinset_card_of_nodup nd).trans tight

end PEqualNP.Outside.L_meta_48488
