import AffineParityCompiler
import AffineContradiction
import AffineCosetCut
import TwoEdgeVerifierCut

namespace PEqualNP.ResolutionCover.SliceComparator.AffineSyndromeCut

open scoped BigOperators
open AffineParityCut (F₂ bit asBool dot)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n r : ℕ} (H : Fin r → Fin n → F₂) (b : Fin r → F₂)

def solves (d : Fin n → F₂) : Prop := ∀ i, dot (H i) d = b i

def matrixRow (i : Fin r) : Fin (n+1) → F₂ := Fin.lastCases (b i) (H i)

/-- The image of the transpose is computed with a separate private state. -/
def image (y : Fin r → F₂) (j : Fin (n+1)) : F₂ :=
  ∑ i, (matrixRow H b i j) * y i

private def selector (j : Fin (n+1)) : F₂ := if j = Fin.last n then 1 else 0

def accepts (phase : Bool) (x : LayeredWord (n+1)) (y : LayeredWord r) : Bool :=
  decide (∀ j, bit (x j) = image H b (bit ∘ y) j + bit phase * selector j)

abbrev graph := TwoEdgeVerifierCut.graph (accepts H b true) (accepts H b false)

private def w (d : Fin n → F₂) : Fin (n+1) → F₂ := Fin.lastCases 1 d

noncomputable def readSet (d : Fin n → F₂) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun j => w d j ≠ 0)

private theorem dot_selector (z : Fin (n+1) → F₂) : dot z selector = z (Fin.last n) := by
  rw [dot, Finset.sum_eq_single (Fin.last n)]
  · simp [selector]
  · intro j _ h
    simp [selector,h]
  · simp

private theorem from_annihilation {z : Fin (n+1) → F₂}
    (last : z (Fin.last n) = 1) (zero : ∀ i, dot z (matrixRow H b i) = 0) :
    solves H b (fun j => z j.castSucc) := by
  intro i
  have h := zero i
  simp only [dot, Fin.sum_univ_castSucc, matrixRow, Fin.lastCases_castSucc,
    Fin.lastCases_last, last, one_mul] at h
  have flip (a c : F₂) : a+c=0 → a=c := by
    rcases AffineParityCut.field_cases a with rfl | rfl <;>
      rcases AffineParityCut.field_cases c with rfl | rfl <;> decide
  simpa only [dot,mul_comm] using flip _ _ h

private theorem image_dot (z : Fin (n+1) → F₂) (y : Fin r → F₂) :
    dot z (image H b y) = ∑ i, dot z (matrixRow H b i) * y i := by
  simp only [dot,image, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem dot_phase {d : Fin n → F₂} (valid : solves H b d)
    (y : Fin r → F₂) (a : F₂) :
    dot (w d) (fun j => image H b y j + a * selector j) = a := by
  have orth (i) : dot (w d) (matrixRow H b i) = 0 := by
    rw [dot, Fin.sum_univ_castSucc]
    simp only [w,matrixRow,Fin.lastCases_castSucc,Fin.lastCases_last,one_mul]
    have h := valid i
    unfold dot at h
    simp_rw [mul_comm (d _), h]
    exact AffineParityCut.field_cases (b i) |>.elim (fun q => by rw [q]; decide)
      (fun q => by rw [q]; decide)
  have no := image_dot H b (w d) y
  simp only [orth,zero_mul,Finset.sum_const_zero] at no
  calc
    _ = dot (w d) (image H b y) + a * dot (w d) selector := by
      simp only [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = a := by simp [no,dot_selector,w]

noncomputable def label (d : Fin n → F₂) (x : LayeredWord (n+1)) : Bool :=
  decide (dot (w d) (bit ∘ x) = 1)

theorem label_separates {d : Fin n → F₂} (valid : solves H b d) :
    VerifierSeparator (accepts H b true) (accepts H b false) (label d) := by
  have eval (phase : Bool) {x : LayeredWord (n+1)} {y : LayeredWord r}
      (yes : accepts H b phase x y = true) : label d x = phase := by
    have h : (bit ∘ x) = (fun j => image H b (bit ∘ y) j + bit phase * selector j) :=
      funext (of_decide_eq_true yes)
    rw [label,h,dot_phase H b valid]
    exact AffineParityCut.asBool_bit phase
  exact ⟨fun _ _ yes => eval true yes,fun _ _ yes => eval false yes⟩

theorem safe {d : Fin n → F₂} (valid : solves H b d) : ¬ (graph H b).HasFullPath :=
  (TwoEdgeVerifierCut.cutOfSeparator_valid _ _ (label_separates H b valid)).no_fullPath

private def extend (S : Finset (Fin (n+1))) (a : {j // j ∈ S} → F₂)
    (j : Fin (n+1)) : F₂ := if h : j ∈ S then a ⟨j,h⟩ else 0

private theorem dot_extend (S : Finset (Fin (n+1))) (a : {j // j ∈ S} → F₂)
    (v : Fin (n+1) → F₂) :
    dot (extend S a) v = ∑ j : {j // j ∈ S}, a j * v j.val := by
  rw [dot, ← Finset.sum_subset (Finset.subset_univ S) (fun j _ out => by simp [extend,out])]
  rw [← Finset.sum_attach S, ← Finset.univ_eq_attach]
  apply Finset.sum_congr rfl
  intro j _
  simp [extend,j.property]

/-- Reading only S implies a syndrome solution with all its nonzero coordinates
in S, together with the homogenizing bit. -/
theorem readSet_subset_of_separates {S : Finset (Fin (n+1))} {f : LayeredWord (n+1) → Bool}
    (sep : VerifierSeparator (accepts H b true) (accepts H b false) f)
    (depends : AffineCosetCut.DependsOn S f) :
    ∃ d, solves H b d ∧ readSet d ⊆ S := by
  classical
  have inconsistent : ¬ ∃ y : Fin r → F₂, ∀ (j : {j // j ∈ S}), image H b y j.val = selector j.val := by
    rintro ⟨y,h⟩
    let pos : LayeredWord (n+1) := asBool ∘ selector
    let neg : LayeredWord (n+1) := asBool ∘ image H b y
    have posOk : accepts H b true pos (fun _ => false) = true := by
      simp [accepts,pos,Function.comp_def,image,show bit false = 0 by rfl,show bit true = 1 by rfl]
    have negOk : accepts H b false neg (asBool ∘ y) = true := by
      simp [accepts,neg,Function.comp_def,show bit false = 0 by rfl]
    have same : f pos = f neg := depends _ _ (fun j hj => congrArg asBool (h ⟨j,hj⟩).symm)
    exact Bool.false_ne_true (((sep.1 _ _ posOk).symm.trans (same.trans (sep.2 _ _ negOk))).symm)
  obtain ⟨a,zero,last⟩ := (AffineParityCut.no_solution_iff
    (fun (j : {j // j ∈ S}) i => matrixRow H b i j.val) (fun j => selector j.val)).mp inconsistent
  let z := extend S a
  have finish : z (Fin.last n) = 1 := by
    rw [← dot_selector z,dot_extend]
    exact last
  have orth (i) : dot z (matrixRow H b i) = 0 := by
    rw [dot_extend]
    exact zero i
  let d := fun j : Fin n => z j.castSucc
  have same : w d = z := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [w] using finish.symm
    · simp [w,d]
  refine ⟨d,from_annihilation H b finish orth,?_⟩
  intro j hj
  have nz := (Finset.mem_filter.mp hj).2
  rw [same] at nz
  exact by_contra (fun out => nz (by simp [z,extend,out]))

theorem label_depends (d : Fin n → F₂) :
    AffineCosetCut.DependsOn (readSet d) (label d) := by
  intro x y same
  apply congrArg (fun a : F₂ => decide (a = 1))
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : w d j ≠ 0
  · rw [Function.comp_apply, Function.comp_apply, same j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)]
  · simp [not_ne_iff.mp h]

theorem exists_supported_separator_iff (S : Finset (Fin (n+1))) :
    (∃ f, VerifierSeparator (accepts H b true) (accepts H b false) f ∧ AffineCosetCut.DependsOn S f) ↔
      ∃ d, solves H b d ∧ readSet d ⊆ S := by
  constructor
  · rintro ⟨f,ok,dep⟩
    exact readSet_subset_of_separates H b ok dep
  · rintro ⟨d,ok,small⟩
    exact ⟨label d,label_separates H b ok,fun x y same =>
      label_depends d x y (fun j hj => same j (small hj))⟩

theorem safe_iff : ¬ (graph H b).HasFullPath ↔ ∃ d, solves H b d := by
  constructor
  · intro safePath
    obtain ⟨c,valid⟩ := (layeredGraphCut_exists_iff (graph H b)).mpr safePath
    have sep := TwoEdgeVerifierCut.separatorOfCut_valid (accepts H b true) (accepts H b false) valid
    have full : AffineCosetCut.DependsOn Finset.univ (TwoEdgeVerifierCut.separatorOfCut c) := by
      intro x y h
      rw [show x = y from funext fun j => h j (by simp)]
    obtain ⟨d,solves,_⟩ := readSet_subset_of_separates H b sep full
    exact ⟨d,solves⟩
  · rintro ⟨d,ok⟩
    exact safe H b ok

noncomputable def errors (d : Fin n → F₂) : Finset (Fin n) := Finset.univ.filter fun j => d j ≠ 0

theorem readSet_card (d : Fin n → F₂) : (readSet d).card = (errors d).card+1 := by
  let G : Fin 0 → Fin n → F₂ := Fin.elim0
  let u : Fin 0 → F₂ := Fin.elim0
  have mark (j : Fin (n+1)) : j ∈ readSet d ↔ w d j ≠ 0 :=
    ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have form : readSet d = AffineCosetCut.readSet G d u := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [mark]
      simp [w,AffineCosetCut.readSet]
    · rw [mark]
      simp [w,AffineCosetCut.readSet,AffineCosetCut.errors,AffineCosetCut.error,G,u]
  have distance : AffineCosetCut.errors G d u = errors d := by
    ext j
    simp [errors,AffineCosetCut.errors,AffineCosetCut.error,G,u]
  rw [form,AffineCosetCut.readSet_card,distance]

abbrev State (n r : ℕ) := TwoEdgeVerifierCut.State (n+1) r r

private def fillPort : Fin (TwoEdgeVerifierCut.width (n+1) r r) → Fin (n+1) :=
  Fin.addCases id (fun _ => Fin.last n)

private theorem fill_datum (x : LayeredWord (n+1)) : TwoEdgeVerifierCut.datum (x ∘ fillPort (r:=r)) = x := by
  ext j
  simp [TwoEdgeVerifierCut.datum,fillPort]

private theorem filled_separates {c : Fin 3 → State n r → Bool} (valid : LayeredGraphCut (graph H b) c) :
    VerifierSeparator (accepts H b true) (accepts H b false) (fun x => c 1 (x ∘ fillPort)) := by
  constructor
  · intro x y yes
    let start := TwoEdgeVerifierCut.pack x y (fun _ : Fin r => false)
    have validEdge : (graph H b).edge 0 start (x ∘ fillPort) = true :=
      (TwoEdgeVerifierCut.edge_zero_true_iff _ _ _ _).mpr (by simpa [start,fill_datum] using yes)
    exact Bool.le_iff_imp.mp (valid.step (i:=0) validEdge) (valid.accepts start rfl)
  · intro x y no
    let finish := TwoEdgeVerifierCut.pack x (fun _ : Fin r => false) y
    have validEdge : (graph H b).edge 1 (x ∘ fillPort) finish = true :=
      (TwoEdgeVerifierCut.edge_one_true_iff _ _ _ _).mpr (by simpa [finish,fill_datum] using no)
    have implication := valid.step (i:=1) validEdge
    change c 1 (x ∘ fillPort) ≤ c (Fin.last 2) finish at implication
    rw [valid.rejects finish rfl] at implication
    exact le_antisymm implication (Bool.false_le _)

private theorem padded_footprint {c : Fin 3 → State n r → Bool}
    (valid : LayeredGraphCut (graph H b) c) {S : Finset (Fin (TwoEdgeVerifierCut.width (n+1) r r))}
    (depends : AffineCosetCut.DependsOn S (c 1)) :
    ∃ d, solves H b d ∧ (readSet d).card ≤ S.card := by
  let visible := S.image fillPort
  have pdep : AffineCosetCut.DependsOn visible (fun x => c 1 (x ∘ fillPort)) := by
    intro x y h
    exact depends _ _ (fun j present => h (fillPort j) (Finset.mem_image_of_mem _ present))
  obtain ⟨d,sol,reads⟩ := readSet_subset_of_separates H b (filled_separates H b valid) pdep
  exact ⟨d,sol,(Finset.card_le_card reads).trans Finset.card_image_le⟩

theorem support_budget_iff (s : ℕ) :
    (∃ c S, LayeredGraphCut (graph H b) c ∧ AffineCosetCut.DependsOn S (c 1) ∧ S.card ≤ s+1) ↔
      ∃ d, solves H b d ∧ (errors d).card ≤ s := by
  constructor
  · rintro ⟨c,S,valid,depends,budget⟩
    obtain ⟨d,sol,reads⟩ := padded_footprint H b valid depends
    rw [readSet_card] at reads
    exact ⟨d,sol,Nat.le_of_succ_le_succ (reads.trans budget)⟩
  · rintro ⟨d,sol,budget⟩
    let S := (readSet d).map (Fin.castAddEmb (r+r))
    refine ⟨TwoEdgeVerifierCut.cutOfSeparator (label d), S,
      TwoEdgeVerifierCut.cutOfSeparator_valid _ _ (label_separates H b sol),?_,?_⟩
    · intro x y agree
      exact label_depends d (TwoEdgeVerifierCut.datum x) (TwoEdgeVerifierCut.datum y)
        (fun j h => agree (j.castAdd (r+r)) (Finset.mem_map.mpr ⟨j,h,rfl⟩))
    · simpa [S,readSet_card] using Nat.succ_le_succ budget

theorem distance_le_of_compiled {s : ℕ} {c : Fin 3 → State n r → Bool}
    (valid : LayeredGraphCut (graph H b) c)
    (compiled : Cb (Fin (TwoEdgeVerifierCut.width (n+1) r r)) s (c 1)) :
    ∃ d, solves H b d ∧ (errors d).card ≤ s := by
  obtain ⟨S,size,depends⟩ := cb_essential_support compiled
  exact (support_budget_iff H b s).mp ⟨c,S,valid,depends,size⟩

theorem compiled_cut_of_error {d : Fin n → F₂} (valid : solves H b d) :
    ∃ c, LayeredGraphCut (graph H b) c ∧
      ∀ i, Cb (Fin (TwoEdgeVerifierCut.width (n+1) r r)) (max 1 (4*(errors d).card)) (c i) := by
  have compiled : Cb (Fin (n+1)) (max 1 (4*(errors d).card)) (label d) := by
    have cb := AffineParityCut.cb_affine_test (w d) 1
    change Cb _ (max 1 (4*((readSet d).card-1))) (label d) at cb
    simpa [readSet_card] using cb
  simpa [max_assoc] using
    TwoEdgeVerifierCut.compiled_separator_into_cut _ _ (label_separates H b valid) compiled

end PEqualNP.ResolutionCover.SliceComparator.AffineSyndromeCut
