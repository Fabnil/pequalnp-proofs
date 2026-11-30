import DropRankSemantics

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

abbrev Word (n q : ℕ) := Fin (3*n+1+4*q) → Bool

def dataCoord (n q : ℕ) (i : Fin n) : Fin (3*n+1+4*q) := ⟨i.val, by omega⟩
def leftRailCoord (n q : ℕ) (i : Fin n) : Fin (3*n+1+4*q) := ⟨n+i.val, by omega⟩
def rightRailCoord (n q : ℕ) (i : Fin n) : Fin (3*n+1+4*q) := ⟨2*n+i.val, by omega⟩
def sideCoord (n q : ℕ) : Fin (3*n+1+4*q) := ⟨3*n, by omega⟩
def leftControlCoord (n q : ℕ) (i : Fin (2*q)) : Fin (3*n+1+4*q) :=
  ⟨3*n+1+i.val, by omega⟩
def rightControlCoord (n q : ℕ) (i : Fin (2*q)) : Fin (3*n+1+4*q) :=
  ⟨3*n+1+2*q+i.val, by omega⟩

variable {n q : ℕ}

def data (X : Word n q) (i : Fin n) : Bool := X (dataCoord n q i)
def leftRail (X : Word n q) (i : Fin n) : Bool := X (leftRailCoord n q i)
def rightRail (X : Word n q) (i : Fin n) : Bool := X (rightRailCoord n q i)
def side (X : Word n q) : Bool := X (sideCoord n q)
def leftControl (X : Word n q) (i : Fin (2*q)) : Bool := X (leftControlCoord n q i)
def rightControl (X : Word n q) (i : Fin (2*q)) : Bool := X (rightControlCoord n q i)

def leftGuard (h : (Fin n → Bool) → Bool) (X : Word n q) : Prop :=
  side X = false ∧ (∀ i, rightRail X i = false) ∧
    (∀ i, leftRail X i = !(data X i)) ∧ h (data X) = true

def rightGuard (h : (Fin n → Bool) → Bool) (X : Word n q) : Prop :=
  side X = true ∧ (∀ i, leftRail X i = true) ∧
    (∀ i, rightRail X i = !(data X i)) ∧ h (data X) = false

instance (h : (Fin n → Bool) → Bool) (X : Word n q) : Decidable (leftGuard h X) := by
  unfold leftGuard
  infer_instance

instance (h : (Fin n → Bool) → Bool) (X : Word n q) : Decidable (rightGuard h X) := by
  unfold rightGuard
  infer_instance

/-- Each bank contributes parity only on the corresponding dual-rail encoding. -/
def target (h : (Fin n → Bool) → Bool) (X : Word n q) : Bool :=
  decide ((leftGuard h X ∧ hammingWeight (leftControl X) % 2 = 1) ∨
    (rightGuard h X ∧ hammingWeight (rightControl X) % 2 = 1))

def pack (z a b : Fin n → Bool) (pick : Bool) (u v : Fin (2*q) → Bool) : Word n q :=
  fun i =>
    if hn : i.val < n then z ⟨i.val,hn⟩
    else if ha : i.val < 2*n then a ⟨i.val-n,by omega⟩
    else if hb : i.val < 3*n then b ⟨i.val-2*n,by omega⟩
    else if hs : i.val = 3*n then pick
    else if hu : i.val < 3*n+1+2*q then u ⟨i.val-(3*n+1),by have := hs; omega⟩
    else v ⟨i.val-(3*n+1+2*q),by have := i.isLt; omega⟩

section Pack
variable (z a b : Fin n → Bool) (pick : Bool) (u v : Fin (2*q) → Bool)

@[simp] theorem data_pack : data (pack z a b pick u v) = z := by
  funext i
  simp [data,pack,dataCoord,i.isLt]

@[simp] theorem leftRail_pack : leftRail (pack z a b pick u v) = a := by
  funext i
  have aBound : n+i.val < 2*n := by omega
  simp [leftRail,pack,leftRailCoord,aBound]

@[simp] theorem rightRail_pack : rightRail (pack z a b pick u v) = b := by
  funext i
  have below : ¬ 2*n+i.val < n := by omega
  have bBound : 2*n+i.val < 3*n := by omega
  simp [rightRail,pack,rightRailCoord,below,bBound]

@[simp] theorem side_pack : side (pack z a b pick u v) = pick := by
  have aBound : ¬ 3*n < n := by omega
  have bBound : ¬ 3*n < 2*n := by omega
  simp [side,pack,sideCoord,aBound,bBound]

@[simp] theorem leftControl_pack : leftControl (pack z a b pick u v) = u := by
  funext i
  change pack z a b pick u v ⟨3*n+1+i.val, _⟩ = u i
  have hu : 3*n+1+i.val < 3*n+1+2*q := by omega
  unfold pack
  simp only [dite_eq_right (show ¬ 3*n+1+i.val < n by omega),
    dite_eq_right (show ¬ 3*n+1+i.val < 2*n by omega),dite_eq_right (show ¬ 3*n+1+i.val < 3*n by omega),
    dite_eq_right (show 3*n+1+i.val ≠ 3*n by omega),dite_eq_left hu]
  congr 1
  exact Fin.ext (by simp)

@[simp] theorem rightControl_pack : rightControl (pack z a b pick u v) = v := by
  funext i
  change pack z a b pick u v ⟨3*n+1+2*q+i.val, _⟩ = v i
  unfold pack
  simp only [dite_eq_right (show ¬ 3*n+1+2*q+i.val < n by omega),
    dite_eq_right (show ¬ 3*n+1+2*q+i.val < 2*n by omega),
    dite_eq_right (show ¬ 3*n+1+2*q+i.val < 3*n by omega),
    dite_eq_right (show 3*n+1+2*q+i.val ≠ 3*n by omega),
    dite_eq_right (show ¬ 3*n+1+2*q+i.val < 3*n+1+2*q by omega)]
  congr 1
  exact Fin.ext (by simp)

end Pack

theorem pack_mono {z a b z' a' b' : Fin n → Bool} {pick pick' : Bool}
    {u v u' v' : Fin (2*q) → Bool}
    (hz : z ≤ z') (ha : a ≤ a') (hb : b ≤ b') (hp : pick ≤ pick')
    (hu : u ≤ u') (hv : v ≤ v') : pack z a b pick u v ≤ pack z' a' b' pick' u' v' := by
  intro i
  simp only [pack]
  split_ifs
  · exact hz _
  · exact ha _
  · exact hb _
  · exact hp
  · exact hu _
  · exact hv _

def pivot (q : ℕ) (z : Fin n → Bool) : Word n q :=
  pack z (fun _ => true) (fun _ => false) false (fun _ => true) (fun _ => false)

theorem pivot_mono (q : ℕ) : Monotone (pivot q (n := n)) :=
  fun _ _ order => pack_mono order le_rfl le_rfl le_rfl le_rfl le_rfl

/-- A pivot substitutes raw variables and constants, so it costs no gates. -/
def pivotSource (n q : ℕ) (i : Fin (3*n+1+4*q)) : Bool ⊕ Fin n :=
  if raw : i.val < n then .inr ⟨i.val,raw⟩
  else .inl (decide (i.val < 2*n ∨ 3*n+1 ≤ i.val ∧ i.val < 3*n+1+2*q))

theorem pivot_eq_project (z : Fin n → Bool) (i : Fin (3*n+1+4*q)) :
    pivot q z i = (pivotSource n q i).elim id z := by
  unfold pivot pack pivotSource
  split_ifs with raw left right mid control
  · rfl
  · change true = decide (i.val < 2*n ∨ 3*n+1 ≤ i.val ∧ i.val < 3*n+1+2*q)
    rw [decide_eq_true (Or.inl left)]
  · symm
    apply decide_eq_false
    omega
  · symm
    apply decide_eq_false
    omega
  · symm
    apply decide_eq_true
    omega
  · symm
    apply decide_eq_false
    omega

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
