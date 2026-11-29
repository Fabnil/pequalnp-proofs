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

end PEqualNP.Outside.L_meta_48488
