import NearFischerRank

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n t : ℕ}

def dropBefore (i : Fin t) : Fin (2*t) := ⟨2*i.val, by omega⟩

def dropAfter (i : Fin t) : Fin (2*t) := ⟨2*i.val+1, by omega⟩

@[simp] theorem dropBefore_val (i : Fin t) : (dropBefore i).val = 2*i.val := rfl

@[simp] theorem dropAfter_val (i : Fin t) : (dropAfter i).val = 2*i.val+1 := rfl

/-- A sorted list of the endpoints of t successive 1-to-0 changes below X. -/
def DropCertificate (f : (Fin n → Bool) → Bool) (X : Fin n → Bool)
    (W : Fin (2*t) → Fin n → Bool) : Prop :=
  Monotone W ∧ (∀ j, W j ≤ X) ∧ ∀ i : Fin t,
    f (W (dropBefore i)) = true ∧ f (W (dropAfter i)) = false

theorem DropCertificate.le_rank {f : (Fin n → Bool) → Bool} {X : Fin n → Bool}
    {W : Fin (2*t) → Fin n → Bool} (certificate : DropCertificate f X W)
    {R : (Fin n → Bool) → ℕ} (rankMono : Monotone R)
    (rankRises : ∀ ⦃A B⦄, A ≤ B → f A = true → f B = false → R A < R B) : t ≤ R X := by
  have rises (i : Fin t) : R (W (dropBefore i)) < R (W (dropAfter i)) :=
    rankRises (certificate.1 (by change 2*i.val ≤ 2*i.val+1; omega))
      (certificate.2.2 i).1 (certificate.2.2 i).2
  have progress : ∀ j (here : j < t), j+1 ≤ R (W (dropAfter ⟨j,here⟩)) := by
    intro j
    induction j with
    | zero =>
      intro here
      have strict := rises ⟨0,here⟩
      omega
    | succ j ih =>
      intro here
      have earlier : j < t := by omega
      have adjacent : dropAfter (⟨j,earlier⟩ : Fin t) ≤ dropBefore ⟨j+1,here⟩ := by
        change 2*j+1 ≤ 2*(j+1)
        omega
      have level := rankMono (certificate.1 adjacent)
      exact Nat.succ_le_of_lt (((ih earlier).trans level).trans_lt (rises ⟨j+1,here⟩))
  by_cases zero : t = 0
  · simp [zero]
  · let last : Fin t := ⟨t-1,by omega⟩
    have bound := (progress last.val last.isLt).trans (rankMono (certificate.2.1 (dropAfter last)))
    dsimp only [last] at bound
    omega

theorem DropCertificate.le_nearFischerRank {f : (Fin n → Bool) → Bool} {X : Fin n → Bool}
    {W : Fin (2*t) → Fin n → Bool} (certificate : DropCertificate f X W) :
    t ≤ nearFischerRank f X :=
  certificate.le_rank (nearFischerRank_mono f) (fun _ _ order one zero =>
    nearFischerRank_lt_of_drop f order one zero)

private theorem truncate_certificate {u v : ℕ} {f : (Fin n → Bool) → Bool} {X : Fin n → Bool}
    (room : u ≤ v) {W : Fin (2*v) → Fin n → Bool} (certificate : DropCertificate f X W) :
    DropCertificate f X (fun j : Fin (2*u) => W (j.castLE (Nat.mul_le_mul_left 2 room))) := by
  refine ⟨fun _ _ ordered => certificate.1 ordered,fun j => certificate.2.1 _,fun i => ?_⟩
  let old := i.castLE room
  have before : (dropBefore i).castLE (Nat.mul_le_mul_left 2 room) = dropBefore old := Fin.ext rfl
  have after : (dropAfter i).castLE (Nat.mul_le_mul_left 2 room) = dropAfter old := Fin.ext rfl
  simpa only [before,after] using certificate.2.2 old

private theorem empty_certificate (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    ∃ W : Fin (2*0) → Fin n → Bool, DropCertificate f X W := by
  refine ⟨fun _ => X,⟨fun _ _ _ => le_rfl,fun _ => le_rfl,fun i => Fin.elim0 i⟩⟩

/-- Maximum number of successive drops along an increasing chain below X. -/
noncomputable def dropCount (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) : ℕ := by
  classical
  exact Nat.findGreatest (fun u => ∃ W : Fin (2*u) → Fin n → Bool, DropCertificate f X W)
    (nearFischerRank f X)

theorem dropCount_certificate (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    ∃ W : Fin (2*dropCount f X) → Fin n → Bool, DropCertificate f X W := by
  classical
  unfold dropCount
  exact Nat.findGreatest_spec (P := fun u => ∃ W : Fin (2*u) → Fin n → Bool, DropCertificate f X W)
    (Nat.zero_le _) (empty_certificate f X)

theorem exists_dropCertificate_iff_le_dropCount (f : (Fin n → Bool) → Bool) (X : Fin n → Bool)
    (t : ℕ) : (∃ W : Fin (2*t) → Fin n → Bool, DropCertificate f X W) ↔ t ≤ dropCount f X := by
  classical
  constructor
  · rintro ⟨W,certificate⟩
    unfold dropCount
    exact Nat.le_findGreatest certificate.le_nearFischerRank ⟨W,certificate⟩
  · intro room
    obtain ⟨W, valid⟩ := dropCount_certificate f X
    exact ⟨_,truncate_certificate room valid⟩

theorem dropCount_mono (f : (Fin n → Bool) → Bool) : Monotone (dropCount f) := by
  intro X Y ordered
  obtain ⟨W,certificate⟩ := dropCount_certificate f X
  exact (exists_dropCertificate_iff_le_dropCount f Y _).mp
    ⟨W,⟨certificate.1,fun j => (certificate.2.1 j).trans ordered,certificate.2.2⟩⟩

private theorem append_drop {f : (Fin n → Bool) → Bool} {X Y : Fin n → Bool}
    {W : Fin (2*t) → Fin n → Bool} (certificate : DropCertificate f X W)
    (ordered : X ≤ Y) (one : f X = true) (zero : f Y = false) :
    ∃ Z : Fin (2*(t+1)) → Fin n → Bool, DropCertificate f Y Z := by
  let tail (j : Fin (2*(t+1))) := if j.val = 2*t then X else Y
  let Z (j : Fin (2*(t+1))) := if h : j.val < 2*t then W ⟨j.val,h⟩ else tail j
  have tailLower (j : Fin (2*(t+1))) : X ≤ tail j := by
    unfold tail
    split
    · exact le_rfl
    · exact ordered
  have tailUpper (j : Fin (2*(t+1))) : tail j ≤ Y := by
    unfold tail
    split
    · exact ordered
    · exact le_rfl
  refine ⟨Z,?_,?_,?_⟩
  · intro a b grows
    change a.val ≤ b.val at grows
    by_cases prior : b.val < 2*t
    · have earlier : a.val < 2*t := grows.trans_lt prior
      simp only [Z,dite_eq_left earlier,dite_eq_left prior]
      exact certificate.1 grows
    · by_cases earlier : a.val < 2*t
      · simp only [Z,dite_eq_left earlier,dite_eq_right prior]
        exact (certificate.2.1 ⟨a.val,earlier⟩).trans (tailLower b)
      · simp only [Z,dite_eq_right earlier,dite_eq_right prior]
        by_cases start : b.val = 2*t
        · have also : a.val = 2*t := by omega
          simp [tail,start,also]
        · simpa only [tail,ite_eq_right start] using tailUpper a
  · intro j
    by_cases earlier : j.val < 2*t
    · simp only [Z,dite_eq_left earlier]
      exact (certificate.2.1 ⟨j.val,earlier⟩).trans ordered
    · simpa only [Z,dite_eq_right earlier] using tailUpper j
  · intro i
    by_cases old : i.val < t
    · let j : Fin t := ⟨i.val,old⟩
      have prevBefore : (dropBefore i).val < 2*t := by simp only [dropBefore_val]; omega
      have prevAfter : (dropAfter i).val < 2*t := by simp only [dropAfter_val]; omega
      simp only [Z,dite_eq_left prevBefore,dite_eq_left prevAfter]
      exact certificate.2.2 j
    · have last : i.val = t := by have := i.isLt; omega
      have notBefore : ¬ (dropBefore i).val < 2*t := by simp [last]
      have notAfter : ¬ (dropAfter i).val < 2*t := by simp only [dropAfter_val,last]; omega
      simp [Z,dite_eq_right notBefore,dite_eq_right notAfter,tail,last,one,zero]

theorem dropCount_lt_of_drop (f : (Fin n → Bool) → Bool) {X Y : Fin n → Bool}
    (ordered : X ≤ Y) (one : f X = true) (zero : f Y = false) : dropCount f X < dropCount f Y := by
  obtain ⟨W,certificate⟩ := dropCount_certificate f X
  exact (exists_dropCertificate_iff_le_dropCount f Y (dropCount f X+1)).mp
    (append_drop certificate ordered one zero)

theorem dropCount_le_nearFischerRank (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    dropCount f X ≤ nearFischerRank f X := by
  obtain ⟨W,certificate⟩ := dropCount_certificate f X
  exact certificate.le_nearFischerRank

/-- Every nondecreasing natural rank that rises at each drop dominates the
canonical drop count pointwise. -/
theorem dropCount_le_rank (f : (Fin n → Bool) → Bool) {R : (Fin n → Bool) → ℕ}
    (rankMono : Monotone R) (rankRises : ∀ ⦃A B⦄, A ≤ B → f A = true → f B = false → R A < R B)
    (X : Fin n → Bool) : dropCount f X ≤ R X := by
  obtain ⟨W,certificate⟩ := dropCount_certificate f X
  exact certificate.le_rank rankMono rankRises

end PEqualNP.ResolutionCover.SliceComparator
