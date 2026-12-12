import ThreeStateSeparator

namespace ThreeStateSeparator

theorem threeStateSeparatorEquiv (rows : List (List Bool × List Bool))
    (f : Fin rows.length → Bool)
    (disjoint : ∀ b ∈ rows, b.1.any id = true → b.2.any id = false) :
    let block : (List Bool × List Bool) → List (Fin 3 → Fin 3) := fun b =>
      b.1.map (fun hit => if hit then (fun q => if q = 0 then 1 else q) else id) ++
      b.2.map (fun hit => if hit then (fun q => if q = 1 then 2 else q) else id) ++
      [fun q => if q = 2 then 2 else 0]
    let steps := rows.flatMap block
    (∃ C : ℕ → Fin 3 → Bool,
      C 0 0 = true ∧ C steps.length 2 = false ∧
      (∀ (i : Fin steps.length) q, C i.val q ≤ C (i.val + 1) (steps[i.val] q)) ∧
      (∀ x : Fin rows.length,
        C (((rows.take x.val).flatMap block).length + rows[x.val].1.length) 1 = f x)) ↔
    (∀ x : Fin rows.length,
      (rows[x.val].1.any id = true → f x = true) ∧
      (rows[x.val].2.any id = true → f x = false)) := by
  intro letters steps
  let inputs := List.finRange rows.length
  let row (x : Fin rows.length) := rows[x.val]
  let b (x : Fin rows.length) : Block := ⟨(row x).1, (row x).2, 0, 0⟩
  have replay : inputs.map row = rows := List.map_get_finRange rows
  have word_eq (xs : List (Fin rows.length)) : word (xs.map b) = (xs.map row).flatMap letters := by
    simp [word, List.flatMap_map, letters, b, Block.word, Block.body, Block.pre, Block.rest, scan]
    rfl
  have whole : word (inputs.map b) = steps := by rw [word_eq, replay]
  have safe : ∀ x ∈ inputs, (b x).Disjoint :=
    fun x _ => disjoint (row x) (List.getElem_mem x.isLt)
  have equiv := clock_iff_separator inputs b safe f
  have probe_eq (pre post : List (Fin rows.length)) (x : Fin rows.length)
      (split : inputs = pre ++ x :: post) :
      probe (pre.map b) (b x) = ((rows.take x.val).flatMap letters).length + (row x).1.length := by
    have within : pre.length < inputs.length := by simp [split]
    have found : inputs[pre.length]? = some x := by simp [split]
    have len : pre.length = x.val := by
      rw [List.getElem?_eq_getElem within] at found
      simpa [inputs] using congrArg Fin.val (Option.some.inj found)
    have combined : pre.map row ++ row x :: post.map row = rows := by
      simpa [split] using replay
    have left : pre.map row = rows.take x.val := by
      have lenMap : (pre.map row).length = pre.length := by simp
      calc
        pre.map row = (pre.map row ++ row x :: post.map row).take (pre.map row).length :=
          List.take_left.symm
        _ = (pre.map row ++ row x :: post.map row).take x.val :=
          congrArg (fun i => (pre.map row ++ row x :: post.map row).take i) (lenMap.trans len)
        _ = rows.take x.val := congrArg (List.take x.val) combined
    rw [probe, List.length_append, word_eq, left]
    simp [b, Block.pre, scan]
  constructor
  · rintro ⟨c, start, finish, step, reads⟩
    have cut : Coherent steps c := ⟨start, finish, step⟩
    have inputCut : Coherent (word (inputs.map b)) c := by rw [whole]; exact cut
    have atProbe (pre : List (Fin rows.length)) (x : Fin rows.length)
        (post : List (Fin rows.length)) (split : inputs = pre ++ x :: post) :
        c (probe (pre.map b) (b x)) 1 = f x := by
      rw [probe_eq pre post x split]
      exact reads x
    exact fun x => equiv.mp ⟨c, inputCut, atProbe⟩ x (List.mem_finRange x)
  · intro separates
    obtain ⟨c, cut, atProbe⟩ := equiv.mpr (fun x _ => separates x)
    have cut' : Coherent steps c := by rw [← whole]; exact cut
    refine ⟨c, cut'.start, cut'.finish, cut'.step, fun x => ?_⟩
    have mem : x ∈ inputs := List.mem_finRange x
    obtain ⟨pre, post, split⟩ := List.append_of_mem mem
    simpa only [probe_eq pre post x split] using atProbe pre x post split

end ThreeStateSeparator
