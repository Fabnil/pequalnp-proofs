import Mathlib

namespace PEqualNP.Research.CubicGuardedTrace

abbrev Marked := Int × Bool

def bit (b : Bool) : Int := if b then 1 else 0

def code (x : Marked) : Int := 2 * x.1 + bit x.2

def displacement (down : Bool) : Int := if down then -1 else 1

def signedStep (down : Bool) (x : Marked) : Marked :=
  ⟨if x.2 == !down then x.1 + displacement down else x.1, !x.2⟩

theorem code_signedStep (down : Bool) (x : Marked) :
    code (signedStep down x) = code x + displacement down := by
  rcases x with ⟨n, f⟩
  cases down <;> cases f <;> simp [code, signedStep, displacement, bit] <;> omega

/-- `v` is the writer packet's low bit. The consuming packet's direction is `!v`. -/
def writer (d h gamma c v bad : Bool) (target : Int) (x : Marked) : Marked :=
  let down := !v
  let carry := bad ^^ gamma ^^ (c && !h)
  let enable := !(gamma && !h) && !(down ^^ (h && !gamma) ^^ d) &&
    (x.2 == (d ^^ h)) && (!gamma || decide (x.1 = target))
  if enable && carry then signedStep down x else x

def fourSlots (d h gamma bad : Bool) (target : Int) (x : Marked) : Marked :=
  writer d h gamma true true bad target
    (writer d h gamma true false bad target
      (writer d h gamma false true bad target
        (writer d h gamma false false bad target x)))

theorem init_exact (d bad : Bool) (target : Int) (x : Marked) :
    fourSlots d false false bad target x = ⟨x.1, !d⟩ := by
  rcases x with ⟨n, f⟩
  cases f <;> cases d <;> cases bad <;> rfl

theorem idle_exact (d bad : Bool) (target : Int) (x : Marked) :
    fourSlots d false true bad target x = x := by
  rfl

theorem validation_exact (d bad : Bool) (target : Int) (x : Marked) :
    fourSlots d true false bad target x = if bad then ⟨x.1, d⟩ else x := by
  rcases x with ⟨n, f⟩
  cases f <;> cases d <;> cases bad <;> rfl

theorem execution_exact (d bad : Bool) (target : Int) (x : Marked) :
    fourSlots d true true bad target x =
      if bad = false ∧ x.2 = !d ∧ x.1 = target then
        ⟨target + displacement d, d⟩
      else x := by
  rcases x with ⟨n, f⟩
  by_cases h : n = target
  · subst n
    cases d <;> cases f <;> cases bad <;> simp [fourSlots, writer, signedStep, displacement]
  · cases d <;> cases f <;> cases bad <;> simp [fourSlots, writer, h]

def validate (d : Bool) (target : Int) (errors : List Bool) (x : Marked) : Marked :=
  errors.foldl (fun y bad => fourSlots d true false bad target y) x

theorem validate_exact (d : Bool) (target : Int) (errors : List Bool) (x : Marked) :
    validate d target errors x = if errors.any id then ⟨x.1, d⟩ else x := by
  induction errors generalizing x with
  | nil => rfl
  | cons bad rest ih =>
    change validate d target rest (fourSlots d true false bad target x) = _
    rw [ih, validation_exact]
    cases bad <;> cases hr : rest.any id <;> simp [List.any_cons, hr]

def execute (d : Bool) (target : Int) (errors : List Bool) (x : Marked) : Marked :=
  errors.foldl (fun y bad => fourSlots d true true bad target y) x

theorem execute_disarmed (d : Bool) (target : Int) (errors : List Bool) (n : Int) :
    execute d target errors ⟨n, d⟩ = ⟨n, d⟩ := by
  induction errors with
  | nil => rfl
  | cons bad rest ih =>
    change execute d target rest (fourSlots d true true bad target ⟨n, d⟩) = _
    rw [execution_exact]
    cases d <;> simpa using ih

theorem execute_unmatched (d : Bool) (target : Int) (errors : List Bool)
    (x : Marked) (h : x.1 ≠ target) : execute d target errors x = x := by
  induction errors with
  | nil => rfl
  | cons bad rest ih =>
    change execute d target rest (fourSlots d true true bad target x) = _
    rw [execution_exact]
    simpa [h] using ih

/-- One candidate starts by rearming and then scans the same challenge list twice. -/
def candidate (d : Bool) (target : Int) (errors : List Bool) (x : Marked) : Marked :=
  let armed := fourSlots d false false false target x
  execute d target errors (validate d target errors armed)

theorem candidate_exact (d : Bool) (target : Int) (errors : List Bool) (x : Marked)
    (nonempty : errors ≠ []) :
    (candidate d target errors x).1 =
      if errors.any id = false ∧ x.1 = target then
        x.1 + displacement d
      else x.1 := by
  unfold candidate
  rw [init_exact]
  dsimp only
  rw [validate_exact]
  by_cases bad : errors.any id = true
  · simp [bad, execute_disarmed]
  · have good : errors.any id = false := Bool.eq_false_iff.mpr bad
    simp [good]
    by_cases matchTarget : x.1 = target
    · cases errors with
      | nil => contradiction
      | cons first rest =>
        have firstOk : first = false := by
          cases first <;> simp_all [List.any_cons]
        subst first
        rw [matchTarget]
        change (execute d target rest (fourSlots d true true false target ⟨target, !d⟩)).1 = _
        rw [execution_exact]
        simp [execute_disarmed]
    · rw [execute_unmatched d target errors ⟨x.1, !d⟩ matchTarget]
      simp [matchTarget]

def semanticStep (d : Bool) (proposal : Int × List Bool) (n : Int) : Int :=
  if proposal.2.any id = false ∧ n = proposal.1 then n + displacement d else n

theorem proposals_exact (d : Bool) (proposals : List (Int × List Bool)) (x : Marked)
    (h : ∀ proposal ∈ proposals, proposal.2 ≠ []) :
    (proposals.foldl (fun y proposal => candidate d proposal.1 proposal.2 y) x).1 =
      proposals.foldl (fun n proposal => semanticStep d proposal n) x.1 := by
  induction proposals generalizing x with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    rw [candidate_exact _ _ _ _ (h p List.mem_cons_self)]
    rfl

theorem preliminary_mover_sign (packetIndex : Nat) :
    (packetIndex + 1) % 2 = 1 - packetIndex % 2 := by omega

#print axioms code_signedStep
#print axioms init_exact
#print axioms idle_exact
#print axioms validation_exact
#print axioms execution_exact
#print axioms validate_exact
#print axioms execute_disarmed
#print axioms execute_unmatched
#print axioms candidate_exact
#print axioms proposals_exact
#print axioms preliminary_mover_sign

end PEqualNP.Research.CubicGuardedTrace
