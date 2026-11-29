import PartiteColorLoss

namespace PEqualNP.SparsePartite.Collision

variable {k c : ℕ}

/-- A variable part pair has a common possible color. -/
abbrev PartPair (N : Fin k → Finset (Fin c)) :=
  {p : Fin k × Fin k // p.1 < p.2 ∧ ¬ Disjoint (N p.1) (N p.2)}

def collisionPairCount (N : Fin k → Finset (Fin c)) : ℕ :=
  ((Finset.univ : Finset (Fin k × Fin k)).filter
    (fun p => p.1 < p.2 ∧ ¬ Disjoint (N p.1) (N p.2))).card

abbrev Test (N : Fin k → Finset (Fin c)) (m : ℕ) :=
  PartPair N × (Fin m × Fin m)

theorem card_test (N : Fin k → Finset (Fin c)) (m : ℕ) :
    Fintype.card (Test N m) = collisionPairCount N * m * m := by
  have partCard : Fintype.card (PartPair N) = collisionPairCount N := by
    exact Fintype.card_subtype (fun p : Fin k × Fin k =>
      p.1 < p.2 ∧ ¬ Disjoint (N p.1) (N p.2))
  simp only [Test, Fintype.card_prod, partCard, Fintype.card_fin, Nat.mul_assoc]

def pairs (N : Fin k → Finset (Fin c)) (m : ℕ) : TestPairs k m (Test N m) :=
  fun e => ((e.1.val.1,e.2.1),(e.1.val.2,e.2.2))

theorem pairs_injective (N : Fin k → Finset (Fin c)) (m : ℕ) :
    Function.Injective (pairs N m) := by
  intro e f same
  have leftPart : e.1.val.1 = f.1.val.1 :=
    congrArg (fun z : Vertex k m × Vertex k m => z.1.1) same
  have rightPart : e.1.val.2 = f.1.val.2 :=
    congrArg (fun z : Vertex k m × Vertex k m => z.2.1) same
  have leftIndex : e.2.1 = f.2.1 :=
    congrArg (fun z : Vertex k m × Vertex k m => z.1.2) same
  have rightIndex : e.2.2 = f.2.2 :=
    congrArg (fun z : Vertex k m × Vertex k m => z.2.2) same
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext leftPart rightPart
  · exact Prod.ext leftIndex rightIndex

def negative (N : Fin k → Finset (Fin c)) (m : ℕ) (color : Vertex k m → Fin c) :
    Test N m → Bool :=
  fun e => decide (color (pairs N m e).1 ≠ color (pairs N m e).2)

theorem negative_false_iff (N : Fin k → Finset (Fin c)) (m : ℕ)
    (color : Vertex k m → Fin c) (e : Test N m) :
    negative N m color e = false ↔ color (pairs N m e).1 = color (pairs N m e).2 := by
  simp [negative]

/-- A cross-part pair of equal colors is tested and disabled. -/
theorem negative_obstruction (N : Fin k → Finset (Fin c)) (m : ℕ)
    (color : Vertex k m → Fin c) (lists : ∀ i a, color (i,a) ∈ N i) :
    ColorObstruction (pairs N m) c (negative N m color) := by
  refine ⟨color, ?_⟩
  intro i j a b earlier equal
  have intersects : ¬ Disjoint (N i) (N j) := by
    intro separate
    have inRight := lists j b
    rw [← equal] at inRight
    exact (Finset.disjoint_left.mp separate) (lists i a) inRight
  let e : Test N m := (⟨(i,j),earlier,intersects⟩,(a,b))
  exact ⟨e, rfl, (negative_false_iff N m color e).mpr equal⟩

def positive (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m) :
    Test N m → Bool :=
  fun e => fill (pairs N m) choose (signal e)

theorem positive_true_iff (N : Fin k → Finset (Fin c)) (m : ℕ)
    (choose : Fin k → Fin m) (e : Test N m) :
    positive N m choose e = true ↔
      (pairs N m e).1.2 = choose (pairs N m e).1.1 ∧
      (pairs N m e).2.2 = choose (pairs N m e).2.1 := by
  simp [positive, fill, signal]

theorem positive_feasible (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m) :
    Feasible (pairs N m) (positive N m choose) :=
  ⟨choose, fun e left right => (positive_true_iff N m choose e).mpr ⟨left,right⟩⟩

theorem positive_decision (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m) :
    decision (pairs N m) (positive N m choose) = true :=
  (decision_true (pairs N m) (positive N m choose)).mpr (positive_feasible N m choose)

/-- A distinguishing test edge identifies two selected vertices of the same color. -/
theorem collision_of_answers (N : Fin k → Finset (Fin c)) (m : ℕ)
    (choose : Fin k → Fin m) (color : Vertex k m → Fin c) (e : Test N m)
    (yes : positive N m choose e = true) (no : negative N m color e = false) :
    color (e.1.val.1,choose e.1.val.1) = color (e.1.val.2,choose e.1.val.2) := by
  obtain ⟨left, right⟩ := (positive_true_iff N m choose e).mp yes
  change e.2.1 = choose e.1.val.1 at left
  change e.2.2 = choose e.1.val.2 at right
  have equal := (negative_false_iff N m color e).mp no
  change color (e.1.val.1,e.2.1) = color (e.1.val.2,e.2.2) at equal
  simpa only [left, right] using equal

end PEqualNP.SparsePartite.Collision
