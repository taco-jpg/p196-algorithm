import Init

-- Small compiler-error reproduction; not a P196 theorem or accepted gate.
example {α : Type} (xs : List α) :
    (bif Nat.blt 5 19 && Nat.beq 11 10 then [] else xs) = xs := by
  simp [Nat.blt, Nat.ble, Nat.beq]

example {α : Type} (xs : List α) :
    (bif Nat.blt 5 19 then xs else []) = xs := by
  simp [Nat.blt, Nat.ble, Nat.beq]
