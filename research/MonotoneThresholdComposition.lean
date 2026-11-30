import MinPlusZeroTest
import PEqualNP.Outside.L_lib_1196
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_1196
open PEqualNP.Outside.L_lib_1196.DervishBuild1196 (Build)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196.Build (Read Ext)
open PEqualNP.Outside.L_lib_823 (run)
open scoped BigOperators

private abbrev BooleanCircuit := PEqualNP.CircuitLowerBounds.Circuit
private abbrev BooleanGate := PEqualNP.CircuitLowerBounds.Gate
private abbrev Stock (n : ℕ) := Build (n+2)

variable {n : ℕ}

private theorem input_length (X : Fin n → Bool) : (input X).length = n+2 := by
  simp [input]

private noncomputable def sortKit (n : ℕ) : Sort1196.Kit (Stock n) ℕ (Fin n → Bool) :=
  Build.sortKit (input := input) input_length

private def wireValue (s : Stock n) (X : Fin n → Bool) (j : ℕ) : Bool :=
  (s.circ.wires (input X)).getD j false

private theorem read_constant (s : Stock n) (b : Bool) :
    Read (input (v := n)) s (n+b.toNat) (fun _ => b) := by
  have bound : n+b.toNat < n+2 := by cases b <;> simp
  obtain ⟨valid,value⟩ := Build.read_input input_length s _ bound
  refine ⟨valid, fun X => (value X).trans ?_⟩
  change (List.ofFn X ++ [false,true]).getD (n+b.toNat) false = b
  rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  cases b <;> rfl

private theorem read_variable (s : Stock n) (i : Fin n) : Read input s i.val (fun X => X i) := by
  obtain ⟨valid,value⟩ := Build.read_input input_length s i.val (Nat.lt_add_right 2 i.isLt)
  refine ⟨valid, fun X => (value X).trans ?_⟩
  change (List.ofFn X ++ [false,true]).getD i.val false = X i
  rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem map_getD_wire (s : Stock n) (ports : List ℕ) (X : Fin n → Bool) (i : ℕ) :
    (ports.map (wireValue s X)).getD i false = wireValue s X (ports.getD i n) := by
  have zero : wireValue s X n = false := (read_constant s false).2 X
  rw [← zero]
  exact List.getD_map ports n (wireValue s X)

private theorem getD_port_valid (s : Stock n) (ports : List ℕ)
    (valid : ∀ p ∈ ports, p < s.size) (i : ℕ) : ports.getD i n < s.size := by
  by_cases here : i < ports.length
  · rw [List.getD_eq_getElem _ _ here]
    exact valid _ (List.getElem_mem here)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt here)]
    exact (read_constant s false).1

private theorem append_code (s : Stock n) (ports : List ℕ) (code : List BooleanGate)
    (valid : ∀ p ∈ ports, p < s.size) (mono : Monotone2 ⟨code,0⟩) :
    ∃ (t : Stock n) (outs : List ℕ), Ext s t ∧ t.cost ≤ s.cost+code.length ∧
      t.nots = s.nots ∧ (∀ p ∈ outs, p < t.size) ∧
      ∀ X, outs.map (wireValue t X) = run code (ports.map (wireValue s X)) := by
  induction code generalizing s ports with
  | nil => exact ⟨s,ports,List.prefix_rfl,by simp,rfl,valid,fun _ => rfl⟩
  | cons g code ih =>
    let moved : BooleanGate := ⟨g.op, g.inputs.map (fun i => ports.getD i n)⟩
    let signal (X : Fin n → Bool) := g.op.eval (g.inputs.map fun i =>
      (ports.map (wireValue s X)).getD i false)
    have head := mono g (List.mem_cons_self)
    have op : g.op = .and ∨ g.op = .or := by simpa using head.1
    have legal : DervishBuild1196.Legal moved :=
      ⟨by rcases op with h | h <;> simp [moved,h], by simpa [moved] using head.2⟩
    have back (p : ℕ) (used : p ∈ moved.inputs) : p < s.size := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
      exact getD_port_valid s ports valid i
    have sem (X : Fin n → Bool) : moved.op.eval
        (moved.inputs.map fun p => (s.circ.wires (input X)).getD p false) = signal X := by
      simp only [moved,signal,List.map_map]
      apply congrArg g.op.eval
      apply List.map_congr_left
      exact fun i _ => (map_getD_wire s ports X i).symm
    obtain ⟨u,out,extended,reads,cost,count⟩ :=
      Build.emit input input_length s moved legal back signal sem
    have noNot : u.nots = s.nots := by
      rcases op with h | h <;> simpa [moved,h,PEqualNP.NotBracket.notCount] using count
    have stable (p : ℕ) (hp : p < s.size) :
        Read input u p (fun X => wireValue s X p) :=
      Build.read_persist input_length extended ⟨hp,fun _ => rfl⟩
    have valid' (p : ℕ) (used : p ∈ ports ++ [out]) : p < u.size := by
      rcases List.mem_append.mp used with old | new
      · exact (stable p (valid p old)).1
      · obtain rfl := List.mem_singleton.mp new
        exact reads.1
    obtain ⟨t,outs,rest,budget,nots,inside,eval⟩ :=
      ih u (ports ++ [out]) valid' (fun g' hg' => mono g' (List.mem_cons_of_mem _ hg'))
    refine ⟨t,outs,extended.trans rest,by simp only [List.length_cons]; omega,
      nots.trans noNot,inside,fun X => ?_⟩
    have old : ports.map (wireValue u X) = ports.map (wireValue s X) :=
      List.map_congr_left (fun p hp => (stable p (valid p hp)).2 X)
    rw [eval X, List.map_append, List.map_singleton, old]
    change run code (ports.map (wireValue s X) ++ [wireValue u X out]) = _
    rw [show wireValue u X out = signal X from reads.2 X]
    rfl

private theorem attach {m : ℕ} (s : Stock n) (ports : Fin m → ℕ)
    (valid : ∀ j, ports j < s.size) (C : BooleanCircuit) (mono : Monotone2 C) :
    ∃ (t : Stock n) (out : ℕ), Ext s t ∧ t.cost ≤ s.cost+C.size ∧ t.nots = s.nots ∧
      Read input t out (fun X => C.eval (List.ofFn fun j => wireValue s X (ports j))) := by
  obtain ⟨t,outs,extended,cost,nots,inside,eval⟩ :=
    append_code s (List.ofFn ports) C.gates (by
      intro p mem
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
      exact valid j) mono
  refine ⟨t,outs.getD C.output n,extended,cost,nots, getD_port_valid t outs inside _,fun X => ?_⟩
  change wireValue t X (outs.getD C.output n) = _
  rw [← map_getD_wire, eval X]
  simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires,
    run, List.map_ofFn, Function.comp_def]

private theorem attach_input (s : Stock n) (C : BooleanCircuit) (mono : Monotone2 C) :
    ∃ (t : Stock n) (out : ℕ), Ext s t ∧ t.cost ≤ s.cost+C.size ∧ t.nots = s.nots ∧
      Read (input (v := n)) t out (fun X => C.eval (input X)) := by
  have valid (j : Fin (n+2)) : j.val < s.size := (Build.read_input input_length s _ j.isLt).1
  obtain ⟨t,out,extended,budget,nots,read⟩ := attach s Fin.val valid C mono
  refine ⟨t,out,extended,budget,nots,read.1,fun X => ?_⟩
  rw [read.2 X]
  change C.eval (List.ofFn fun j : Fin (n+2) => wireValue s X j.val) = C.eval (input X)
  apply congrArg C.eval
  apply List.ext_getElem
  · rw [List.length_ofFn, input_length]
  · intro j hj hk
    rw [List.getElem_ofFn]
    exact ((Build.read_input input_length s j (by simpa only [input_length] using hk)).2 X).trans
      (List.getD_eq_getElem _ _ hk)

private theorem build_taps {I : Type} (indices : List I) (f : I → (Fin n → Bool) → Bool)
    (cost : I → ℕ) (each : ∀ i ∈ indices, MonotoneDecides (cost i) (fun X => f i X = true)) :
    ∃ s : Stock n, s.cost ≤ (indices.map cost).sum ∧ s.nots = 0 ∧
      Sort1196.Taps (sortKit n) s (indices.map f) := by
  induction indices with
  | nil => exact ⟨Build.empty _,by simp [Build.cost,Build.empty],rfl,.nil⟩
  | cons i rest ih =>
    obtain ⟨s,cap,zero,taps⟩ := ih (fun j mem => each j (List.mem_cons_of_mem _ mem))
    obtain ⟨C,fit,mono,value⟩ := each i List.mem_cons_self
    obtain ⟨t,out,extended,budget,count,read⟩ := attach_input s C mono
    have bounded := fit.2.2.2
    refine ⟨t,by simp only [List.map_cons,List.sum_cons]; omega,count.trans zero,
      .cons (f i) ⟨out, f i, read.1, fun X => (read.2 X).trans ?_⟩ rfl
        (Sort1196.Taps.lift (sortKit n) extended taps)⟩
    specialize value X
    cases eval : C.eval (input X) <;> cases bit : f i X <;> simp_all

private theorem build_family {N : ℕ} (f : Fin N → (Fin n → Bool) → Bool) (cost : Fin N → ℕ)
    (each : ∀ i, MonotoneDecides (cost i) (fun X => f i X = true)) :
    ∃ s : Stock n, s.cost ≤ (∑ i, cost i) ∧ s.nots = 0 ∧
      Sort1196.Taps (sortKit n) s (List.ofFn f) := by
  simpa only [List.map_ofFn,Function.comp_def,id_eq,List.sum_ofFn] using
    build_taps (List.ofFn (id : Fin N → Fin N)) f cost (fun i _ => each i)

private theorem mono_of_stock (s : Stock n) (out : ℕ) (zero : s.nots = 0) :
    Monotone2 (⟨s.gates,out⟩ : BooleanCircuit) := by
  let C : BooleanCircuit := ⟨s.gates,out⟩
  have basis : FanInTwo C := s.fan
  intro g present
  obtain ⟨op,arity⟩ := basis g present
  refine ⟨?_,arity⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
  rcases op with a | o | negative
  · exact Or.inl a
  · exact Or.inr o
  · have empty := List.length_eq_zero_iff.mp zero
    have absent := List.filter_eq_nil_iff.mp empty g present
    simp [negative] at absent

private theorem decides_of_read {s : Stock n} {a out : ℕ} {f : (Fin n → Bool) → Bool}
    (read : Read input s out f) (budget : s.cost ≤ a) (zero : s.nots = 0) :
    MonotoneDecides a (fun X => f X = true) := by
  exact ⟨⟨s.gates,out⟩, ⟨s.fan,s.back,read.1,budget⟩,mono_of_stock s out zero,fun X => by
    change wireValue s X out = true ↔ f X = true
    rw [show wireValue s X out = f X from read.2 X]⟩

private theorem decide_congr {a : ℕ} {f : (Fin n → Bool) → Bool} {p : (Fin n → Bool) → Prop}
    (d : MonotoneDecides a (fun X => f X = true)) (h : ∀ X, f X = true ↔ p X) :
    MonotoneDecides a p := by
  obtain ⟨C,fit,mono,value⟩ := d
  exact ⟨C,fit,mono,fun X => (value X).trans (h X)⟩

private theorem family_reads {N : ℕ} {s : Stock n} {f : Fin N → (Fin n → Bool) → Bool}
    (taps : Sort1196.Taps (sortKit n) s (List.ofFn f)) :
    ∃ wire : Fin N → ℕ, ∀ i, Read input s (wire i) (f i) := by
  classical
  have each (i : Fin N) : ∃ p, Read input s p (f i) := by
    have bound : i.val < (List.ofFn f).length := by simp
    obtain ⟨p,hp⟩ := Sort1196.Taps.at (sortKit n) taps i.val bound
    change Read input s p ((List.ofFn f).getD i.val (fun _ => false)) at hp
    exact ⟨p,by simpa only [List.getD_eq_getElem _ _ bound,List.getElem_ofFn] using hp⟩
  exact ⟨fun i => (each i).choose,fun i => (each i).choose_spec⟩

/-- All tests run on a single circuit with the standard raw and constant inputs. -/
theorem monotone_decides_shared {N a : ℕ} (f : Fin N → (Fin n → Bool) → Bool)
    (fits : ∀ i, MonotoneDecides a (fun X => f i X = true)) :
    ∃ (D : BooleanCircuit) (tap : Fin N → ℕ), Admissible n (N*a) D ∧ Monotone2 D ∧
      (∀ i, tap i < n+2+D.size) ∧
      ∀ X i, (D.wires (input X)).getD (tap i) false = f i X := by
  obtain ⟨s,cap,zero,taps⟩ := build_family f (fun _ => a) fits
  obtain ⟨tap,read⟩ := family_reads taps
  refine ⟨s.circ,tap,⟨s.fan,s.back,?_ ,by
    change s.cost ≤ N*a
    simpa using cap⟩,
    mono_of_stock s 0 zero, fun i => (read i).1,fun X i => (read i).2 X⟩
  change 0 < n+2+s.cost
  omega

/-- Evaluate a monotone circuit on projected inputs and shared computed tests.
Each test is computed once. Out-of-range reads use the raw false wire. -/
theorem monotone_decides_substitute_budget {N m : ℕ} (f : Fin N → (Fin n → Bool) → Bool)
    (cost : Fin N → ℕ) (fits : ∀ i, MonotoneDecides (cost i) (fun X => f i X = true))
    (source : Fin m → Bool ⊕ (Fin n ⊕ Fin N)) (C : BooleanCircuit) (mono : Monotone2 C) :
    MonotoneDecides ((∑ i, cost i)+C.size) (fun X =>
      C.eval (List.ofFn fun j => (source j).elim id (Sum.elim X (fun i => f i X))) = true) := by
  classical
  obtain ⟨s,cap,zero,taps⟩ := build_family f cost fits
  obtain ⟨wire,read⟩ := family_reads taps
  let port (j : Fin m) : ℕ := (source j).elim (fun b => n+b.toNat) (Sum.elim Fin.val wire)
  have reads (j : Fin m) : Read input s (port j)
      (fun X => (source j).elim id (Sum.elim X (fun i => f i X))) := by
    dsimp only [port]
    rcases source j with b | i | i
    · exact read_constant s b
    · exact read_variable s i
    · exact read i
  obtain ⟨t,out,_,budget,count,value⟩ := attach s port (fun j => (reads j).1) C mono
  apply decide_congr (decides_of_read value (budget.trans (Nat.add_le_add_right cap _)) (count.trans zero))
  intro X
  have same : (fun j => wireValue s X (port j)) =
      fun j => (source j).elim id (Sum.elim X (fun i => f i X)) := funext (fun j => (reads j).2 X)
  rw [same]

theorem monotone_decides_substitute {N a m : ℕ} (f : Fin N → (Fin n → Bool) → Bool)
    (fits : ∀ i, MonotoneDecides a (fun X => f i X = true))
    (source : Fin m → Bool ⊕ (Fin n ⊕ Fin N)) (C : BooleanCircuit) (mono : Monotone2 C) :
    MonotoneDecides (N*a+C.size) (fun X =>
      C.eval (List.ofFn fun j => (source j).elim id (Sum.elim X (fun i => f i X))) = true) := by
  simpa using monotone_decides_substitute_budget f (fun _ => a) fits source C mono

/-- Sort the shared test outputs with AND/OR comparators and read the kth rank. -/
theorem monotone_decides_count_ge {N a : ℕ} (f : Fin N → (Fin n → Bool) → Bool)
    (fits : ∀ i, MonotoneDecides a (fun X => f i X = true)) (k : ℕ) :
    MonotoneDecides (N*a+N*(N-1)) (fun X => k ≤ (Finset.univ.filter fun i => f i X = true).card) := by
  let bound := N*a+N*(N-1)
  let empty : Stock n := Build.empty _
  by_cases zeroK : k = 0
  · exact decide_congr (a := bound) (decides_of_read (read_constant empty true) (by simp [empty,Build.cost,Build.empty]) rfl)
      (fun X => by simp [zeroK])
  by_cases small : k ≤ N
  swap
  · apply decide_congr (decides_of_read (read_constant empty false)
      (by simp [empty,Build.cost,Build.empty]) rfl)
    intro X
    have count : (Finset.univ.filter fun i => f i X = true).card ≤ N := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun i => f i X = true)
    simp [show ¬k ≤ (Finset.univ.filter fun i => f i X = true).card from fun h => small (h.trans count)]
  obtain ⟨s,cap,zero,taps⟩ := build_family f (fun _ => a) fits
  obtain ⟨t,_,sorted,size,none,_⟩ := Sort1196.build_sort (sortKit n) s (List.ofFn f) taps
  obtain ⟨tap,read⟩ := Sort1196.threshold_taps (sortKit n) n sorted
  have within : k-1 < (List.ofFn f).length := by simp only [List.length_ofFn]; omega
  have budget : t.cost ≤ bound := by
    change t.cost ≤ s.cost + (List.ofFn f).length*((List.ofFn f).length-1) at size
    simp only [List.length_ofFn] at size
    exact size.trans (Nat.add_le_add_right (by simpa using cap) _)
  apply decide_congr (decides_of_read (read (k-1) within) budget (none.trans zero))
  intro X
  simp only [decide_eq_true_eq, Sort1196.weight, List.map_ofFn, Function.comp_def,List.count_ofFn]
  omega

end PEqualNP.ResolutionCover.MinPlus

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_1196
open PEqualNP.Outside.L_lib_1196.DervishBuild1196 (Build)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196.Build (Read Ext)
open PEqualNP.MetaComplexity (Monotone2)
open scoped BigOperators

variable {n : ℕ}

theorem shared_read_variable (s : Build (n+2)) (i : Fin n) :
    Read input s i.val (fun X => X i) := read_variable s i

theorem shared_read_constant (s : Build (n+2)) (b : Bool) :
    Read (input (v:=n)) s (n+b.toNat) (fun _ => b) := read_constant s b

/-- Append a monotone circuit to live wires of a shared circuit. Any
negations in the initial circuit are kept and no new ones are used. -/
theorem attach_monotone {m : ℕ} (s : Build (n+2)) (ports : Fin m → ℕ)
    (valid : ∀ j, ports j < s.size) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (mono : Monotone2 C) :
    ∃ (t : Build (n+2)) (out : ℕ), Ext s t ∧ t.cost ≤ s.cost+C.size ∧ t.nots = s.nots ∧
      Read (input (v:=n)) t out (fun X =>
        C.eval (List.ofFn fun j => (s.circ.wires (input X)).getD (ports j) false)) :=
  attach s ports valid C mono

/-- Build shared indexed wires for a finite family of monotone predicates. -/
theorem build_monotone_bits {N : ℕ} (f : Fin N → (Fin n → Bool) → Bool) (cost : Fin N → ℕ)
    (fits : ∀ i, MonotoneDecides (cost i) (fun X => f i X = true)) :
    ∃ (s : Build (n+2)) (tap : Fin N → ℕ), s.cost ≤ (∑ i, cost i) ∧ s.nots = 0 ∧
      ∀ i, Read input s (tap i) (f i) := by
  obtain ⟨s,budget,none,wires⟩ := build_family f cost fits
  obtain ⟨tap,values⟩ := family_reads wires
  exact ⟨s,tap,budget,none,values⟩

/-- One monotone sorting network exposes all thresholds of the input weight. -/
theorem build_hamming_thresholds (n : ℕ) :
    ∃ (s : Build (n+2)) (tap : ℕ → ℕ), s.cost ≤ n*(n-1) ∧ s.nots = 0 ∧
      ∀ j, j < n → Read (input (v:=n)) s (tap j)
        (fun X => decide (j+1 ≤ (Finset.univ.filter fun i => X i = true).card)) := by
  let s := Build.empty (n+2)
  let fs := List.ofFn (fun (i : Fin n) (X : Fin n → Bool) => X i)
  have length : fs.length = n := List.length_ofFn
  have taps : Sort1196.Taps (sortKit n) s fs := by
    apply DervishWire1196.taps_of_indexed
    intro j hj
    have live : j < n := length ▸ hj
    refine ⟨j,?_⟩
    change Read input s j (fs.getD j (fun _ => false))
    rw [List.getD_eq_getElem _ _ hj]
    have same : fs[j] = fun (X : Fin n → Bool) => X ⟨j,live⟩ := by
      simp [fs]
    rw [same]
    exact read_variable s ⟨j,live⟩
  obtain ⟨t,_,sorted,size,none,_⟩ := Sort1196.build_sort (sortKit n) s fs taps
  obtain ⟨tap,read⟩ := Sort1196.threshold_taps (sortKit n) n sorted
  change t.cost ≤ s.cost+fs.length*(fs.length-1) at size
  change t.nots = s.nots at none
  rw [length] at size
  refine ⟨t,tap,by simpa [s,Build.cost,Build.empty] using size,none.trans rfl,?_⟩
  intro j within
  have value := read j (length.symm ▸ within)
  change Read input t (tap j) _ at value
  convert value using 1
  funext X
  simp only [fs,Sort1196.weight,List.map_ofFn,Function.comp_def,List.count_ofFn, Nat.succ_le_iff]

end PEqualNP.ResolutionCover.MinPlus
