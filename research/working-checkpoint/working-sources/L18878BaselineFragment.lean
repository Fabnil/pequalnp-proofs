open PEqualNP.CircuitLowerBounds

def starWitness : Circuit := ⟨[
    ⟨.or, [6, 7]⟩,
    ⟨.or, [17, 8]⟩,
    ⟨.or, [18, 12]⟩,
    ⟨.and, [0, 19]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [21, 10]⟩,
    ⟨.or, [22, 14]⟩,
    ⟨.and, [1, 23]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [25, 11]⟩,
    ⟨.or, [26, 15]⟩,
    ⟨.and, [2, 27]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [29, 12]⟩,
    ⟨.or, [30, 16]⟩,
    ⟨.and, [3, 31]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [33, 13]⟩,
    ⟨.or, [34, 14]⟩,
    ⟨.and, [4, 35]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [37, 15]⟩,
    ⟨.or, [38, 16]⟩,
    ⟨.and, [5, 39]⟩,
    ⟨.or, [20, 24]⟩,
    ⟨.or, [41, 28]⟩,
    ⟨.or, [42, 32]⟩,
    ⟨.or, [43, 36]⟩,
    ⟨.or, [44, 40]⟩], 45⟩

def starValue (mask : BitVec 17) : Bool :=
  starWitness.eval (List.ofFn fun i : Fin 17 => mask.getLsbD i.val)

theorem starWitness_checked : starWitness.size = 29 ∧
    positivePairs.all starValue = true ∧ (negatives.all fun m => !starValue m) = true := by
  decide +kernel

end PEqualNP.L18878Tests
