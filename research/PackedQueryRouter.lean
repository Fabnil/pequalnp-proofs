import Std

namespace PEqualNP.Research.PackedQueryRouter

def router (state : Nat) : Nat :=
  if state < 3 then 0 else 4

def lift (scan : Nat → Nat) (state : Nat) : Nat :=
  if state = 4 then 4 else scan state

def reflected (scan : Nat → Nat) (state : Nat) : Nat :=
  3 - scan (3 - state)

def inputBlock (scan : Nat → Nat) (state : Nat) : Nat :=
  router (lift (reflected scan) (lift scan state))

theorem block_routes (scan : Nat → Nat) (success : Bool)
    (fixTop : scan 3 = 3) (fromStart : scan 0 = if success then 3 else 0) :
    inputBlock scan 0 = 0 ∧
      inputBlock scan 4 = 4 ∧
      router (lift (reflected scan) 3) = if success then 0 else 4 := by
  cases success <;> simp [inputBlock, lift, reflected, router, fixTop, fromStart]

theorem router_ordered {a b : Nat} (h : a ≤ b) :
    router a ≤ router b := by
  unfold router
  split <;> split <;> omega

#print axioms block_routes
#print axioms router_ordered

end PEqualNP.Research.PackedQueryRouter
