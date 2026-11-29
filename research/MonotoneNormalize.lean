import CrownRun

/-! Remove constants and repeated operands while retaining the functions of the AND gates
that remain in the circuit. The optional condition on those functions is pointwise, so it
can be used on any chosen set of inputs. -/

namespace MonotoneNormalize

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
  PEqualNP.EdgeOwnership PEqualNP.MetaComplexity.NestedCover CrownRun

variable {n : ℕ}

private def binary (op : GateOp) (a b : BF n) : BF n := fun x => op.eval [a x, b x]

private theorem binaryAnd (a b : BF n) : binary .and a b = (fun x => a x && b x) := by
  funext x; simp [binary, GateOp.eval]

private theorem binaryOr (a b : BF n) : binary .or a b = (fun x => a x || b x) := by
  funext x; simp [binary, GateOp.eval]

private theorem binaryReady (op : GateOp) (hop : op = .and ∨ op = .or) (S : BF n → Prop)
    (a b : BF n) (ha : Ready S a) (hb : Ready S b) :
    Ready S (binary op a b) ∨ (S a ∧ S b ∧ a ≠ b) := by
  rcases hop with rfl | rfl
  · rw [binaryAnd]
    rcases ha with rfl | rfl | ha
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl hb
    · rcases hb with rfl | rfl | hb
      · exact Or.inl (Or.inl (funext fun _ => Bool.and_false _))
      · exact Or.inl (Or.inr (Or.inr (by simpa [oneF] using ha)))
      · by_cases h : a = b
        · subst b; exact Or.inl (Or.inr (Or.inr (by simpa using ha)))
        · exact Or.inr ⟨ha, hb, h⟩
  · rw [binaryOr]
    rcases ha with rfl | rfl | ha
    · exact Or.inl hb
    · exact Or.inl (Or.inr (Or.inl rfl))
    · rcases hb with rfl | rfl | hb
      · exact Or.inl (Or.inr (Or.inr (by simpa [zF] using ha)))
      · exact Or.inl (Or.inr (Or.inl (funext fun _ => Bool.or_true _)))
      · by_cases h : a = b
        · subst b; exact Or.inl (Or.inr (Or.inr (by simpa using ha)))
        · exact Or.inr ⟨ha, hb, h⟩

private theorem gateReady (g : Gate) (W : List (BF n)) (S : BF n → Prop)
    (op : g.op = .and ∨ g.op = .or) (arity : g.inputs.length ≤ 2)
    (available : ∀ w ∈ W, Ready S w) :
    Ready S (gv g W) ∨ ∃ a b : BF n, S a ∧ S b ∧ a ≠ b ∧ gv g W = binary g.op a b := by
  have get (i : ℕ) : Ready S (W.getD i zF) :=
    (getD_mem W i).elim (available _) Or.inl
  rcases g with ⟨o, ins⟩
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨l, rest⟩⟩⟩
  · rcases op with rfl | rfl
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inl rfl)
  · rcases op with rfl | rfl <;> apply Or.inl <;>
      convert get i using 1 <;> funext x <;> simp [gv, GateOp.eval]
  · rcases binaryReady o op S _ _ (get i) (get j) with hr | ⟨ha, hb, hab⟩
    · exact Or.inl hr
    · exact Or.inr ⟨_, _, ha, hb, hab, rfl⟩
  · simp at arity

private theorem oldValue (gs : List Gate) (W : List (BF n)) {i : ℕ} (hi : i < W.length) :
    (wiresF gs W).getD i zF = W.getD i zF := by
  induction gs generalizing W with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresF, ih _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      List.getD_append _ _ _ _ hi]

private theorem firstGateValue (g : Gate) (gs : List Gate) (W : List (BF n)) :
    (wiresF (g :: gs) W).getD W.length zF = gv g W := by
  rw [wiresF, oldValue _ _ (by simp), List.getD_append_right _ _ _ _ (by rfl)]
  simp

private def fallback : Gate := ⟨.or, []⟩

private def AndTrace (Q : BF n → Prop) : List (BF n) → List Gate → Prop
  | _, [] => True
  | W, g :: gs => (g.op = .and → Q (gv g W)) ∧ AndTrace Q (W ++ [gv g W]) gs

private theorem traceIff (Q : BF n → Prop) (W : List (BF n)) (gs : List Gate) :
    AndTrace Q W gs ↔ ∀ j < gs.length, (gs.getD j fallback).op = .and →
      Q ((wiresF gs W).getD (W.length + j) zF) := by
  induction gs generalizing W with
  | nil => simp [AndTrace]
  | cons g gs ih =>
    rw [AndTrace, ih]
    have next (j : ℕ) : (wiresF (g :: gs) W).getD (W.length + (j + 1)) zF =
        (wiresF gs (W ++ [gv g W])).getD ((W ++ [gv g W]).length + j) zF := by
      have offset : W.length + (j + 1) = (W ++ [gv g W]).length + j := by simp; omega
      rw [wiresF, offset]
    constructor
    · rintro ⟨head, tail⟩ (j | j) hj op
      · rw [Nat.add_zero, firstGateValue]
        exact head op
      · rw [next]
        exact tail j (by simpa using hj) op
    · intro h
      constructor
      · intro op
        simpa only [Nat.add_zero, firstGateValue] using h 0 (by simp) op
      · intro j hj op
        rw [← next]
        exact h (j + 1) (by simpa using hj) op

private def Strict (base : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, let g := gs.getD j fallback
    (g.op = .and ∨ g.op = .or) ∧ ∃ a b : ℕ, g.inputs = [a, b] ∧ a < base + j ∧ b < base + j ∧ a ≠ b

private theorem strictCons {base : ℕ} {g : Gate} {gs : List Gate}
    (op : g.op = .and ∨ g.op = .or) {a b : ℕ} (ins : g.inputs = [a, b])
    (ha : a < base) (hb : b < base) (hab : a ≠ b) (tail : Strict (base + 1) gs) : Strict base (g :: gs) := by
  rintro (j | j) h
  · exact ⟨op, a, b, ins, by simpa using ha, by simpa using hb, hab⟩
  · have hbnd : base + (j + 1) = base + 1 + j := by omega
    simpa only [List.getD_cons_succ, hbnd] using tail j (by simpa using h)

private theorem readyInclusion {W W' : List (BF n)}
    (h : ∀ f ∈ W, f ∈ W') {f : BF n} (hf : Ready (· ∈ W) f) : Ready (· ∈ W') f :=
  hf.imp id (fun x => x.imp id (h f))

private theorem normalizedList (Q : BF n → Prop) (W V : List (BF n)) (gs : List Gate)
    (basis : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (available : ∀ w ∈ W, Ready (· ∈ V) w) (sound : AndTrace Q W gs) :
    ∃ ds : List Gate, ds.length ≤ gs.length ∧ Strict V.length ds ∧ AndTrace Q V ds ∧
      ∀ w ∈ wiresF gs W, Ready (· ∈ wiresF ds V) w := by
  induction gs generalizing W V with
  | nil => exact ⟨[], le_rfl, by simp [Strict], trivial, available⟩
  | cons g gs ih =>
    obtain ⟨op, arity⟩ := basis g (by simp)
    have tail g' hg := basis g' (List.mem_cons_of_mem _ hg)
    obtain ⟨headSound, tailSound⟩ := sound
    rcases gateReady g W (· ∈ V) op arity available with free | ⟨a, b, ha, hb, different, value⟩
    · obtain ⟨ds, len, shape, cert, covers⟩ := ih (W ++ [gv g W]) V tail (by
        intro w hw
        rcases List.mem_append.mp hw with left | right
        · exact available w left
        · obtain rfl := List.mem_singleton.mp right
          exact free) tailSound
      exact ⟨ds, by simp; omega, shape, cert, covers⟩
    · obtain ⟨i, hi, eqi⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j, hj, eqj⟩ := List.mem_iff_getElem.mp hb
      have hi' : V.getD i zF = a := by simpa [List.getD_eq_getElem?_getD, hi] using eqi
      have hj' : V.getD j zF = b := by simpa [List.getD_eq_getElem?_getD, hj] using eqj
      have ij : i ≠ j := by
        intro h
        subst j
        exact different (hi'.symm.trans hj')
      let gate : Gate := ⟨g.op, [i, j]⟩
      have same : gv gate V = gv g W := by
        rw [value]
        funext x
        change g.op.eval [(V.getD i zF) x, (V.getD j zF) x] = g.op.eval [a x, b x]
        rw [hi', hj']
      obtain ⟨ds, len, shape, cert, covers⟩ := ih (W ++ [gv g W]) (V ++ [gv gate V]) tail (by
        intro w hw
        rcases List.mem_append.mp hw with left | right
        · exact readyInclusion (fun _ hv => List.mem_append_left _ hv) (available w left)
        · obtain rfl := List.mem_singleton.mp right
          exact Or.inr (Or.inr (by rw [← same]; simp))) tailSound
      refine ⟨gate :: ds, by simpa using len, strictCons op rfl hi hj ij ?_, ?_, covers⟩
      · simpa using shape
      · exact ⟨fun h => by rw [same]; exact headSound h, cert⟩

private theorem circuitValue (C : Circuit) (i : ℕ) (x : Fin n → Bool) :
    (C.wires (List.ofFn x)).getD i false =
      ((wiresF C.gates (List.ofFn var)).getD i zF) x := by
  rw [← getD_map_x, ← wires_eq, List.map_ofFn]
  rfl

def AndProperty (n : ℕ) (C : Circuit) (Q : BF n → Prop) : Prop :=
  ∀ j, (gateAt C j).op = .and → Q (fun x : Fin n → Bool => (C.wires (List.ofFn x)).getD (n + j) false)

theorem existsStrict {C : Circuit} (mono : Monotone2 C)
    (positive : ∃ x : Fin n → Bool, C.eval (List.ofFn x) = true)
    (negative : ∃ x : Fin n → Bool, C.eval (List.ofFn x) = false)
    (Q : BF n → Prop) (given : AndProperty n C Q) :
    ∃ D : Circuit, D.size ≤ C.size ∧ IsAO2 n D ∧ (∀ g ∈ D.gates, g.inputs.Nodup) ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧ AndProperty n D Q := by
  let W : List (BF n) := List.ofFn var
  have hw : W.length = n := List.length_ofFn
  have basis : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
    simpa [Monotone2] using mono
  have sound : AndTrace Q W C.gates := by
    apply (traceIff ..).mpr
    intro j _ hj
    have eq : (fun x : Fin n → Bool => (C.wires (List.ofFn x)).getD (n + j) false) =
        (wiresF C.gates W).getD (W.length + j) zF := by
      funext x
      rw [hw]
      exact circuitValue C (n + j) x
    rw [← eq]
    exact given j hj
  obtain ⟨ds, bound, strict, retained, covers⟩ := normalizedList Q W W C.gates basis
    (fun w h => Or.inr (Or.inr h)) sound
  let result := (wiresF C.gates W).getD C.output zF
  have resultValue (x : Fin n → Bool) : C.eval (List.ofFn x) = result x := circuitValue C C.output x
  have present : result ∈ wiresF ds W := by
    have h := (getD_mem (wiresF C.gates W) C.output).elim (covers _) Or.inl
    change Ready (· ∈ wiresF ds W) result at h
    rcases h with hz | ht | hs
    · obtain ⟨x, hx⟩ := positive
      have e := resultValue x
      rw [hx, hz] at e
      cases e
    · obtain ⟨x, hx⟩ := negative
      have e := resultValue x
      rw [hx, ht] at e
      cases e
    · exact hs
  obtain ⟨out, outValid, outValue⟩ := List.mem_iff_getElem.mp present
  have outEq : (wiresF ds W).getD out zF = result := by
    simpa [List.getD_eq_getElem?_getD, outValid] using outValue
  let D : Circuit := ⟨ds, out⟩
  have gates : ∀ g ∈ D.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 ∧ g.inputs.Nodup := by
    intro g hg
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hg
    have h := strict j hj
    have get : ds.getD j fallback = g := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact eq
    change ((ds.getD j fallback).op = .and ∨ (ds.getD j fallback).op = .or) ∧
      (∃ a b : ℕ, (ds.getD j fallback).inputs = [a, b] ∧ a < W.length + j ∧ b < W.length + j ∧ a ≠ b) at h
    rw [get] at h
    obtain ⟨op, a, b, ins, _, _, distinct⟩ := h
    exact ⟨op, by simp [ins], by simp [ins, distinct]⟩
  refine ⟨D, bound, ⟨fun g hg => (gates g hg).1, ?_, fun g hg => (gates g hg).2.1⟩,
    fun g hg => (gates g hg).2.2, ?_, ?_⟩
  · intro j hj wire usage
    obtain ⟨_, a, b, ins, ha, hb, _⟩ := strict j hj
    change wire ∈ (ds.getD j fallback).inputs at usage
    rw [ins] at usage
    rw [hw] at ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at usage
    rcases usage with rfl | rfl <;> assumption
  · intro x
    have h := circuitValue D out x
    change D.eval (List.ofFn x) = ((wiresF ds W).getD out zF) x at h
    rw [outEq] at h
    exact h.trans (resultValue x).symm
  · intro j op
    have hj : j < ds.length := by
      by_contra! tooLarge
      change (ds.getD j fallback).op = .and at op
      rw [List.getD_eq_default _ _ tooLarge] at op
      cases op
    have gateSound := (traceIff ..).mp retained j hj op
    have eq : (fun x : Fin n → Bool => (D.wires (List.ofFn x)).getD (n + j) false) =
        (wiresF ds W).getD (W.length + j) zF := by
      funext x
      rw [hw]
      exact circuitValue D (n + j) x
    rwa [eq]

end MonotoneNormalize
