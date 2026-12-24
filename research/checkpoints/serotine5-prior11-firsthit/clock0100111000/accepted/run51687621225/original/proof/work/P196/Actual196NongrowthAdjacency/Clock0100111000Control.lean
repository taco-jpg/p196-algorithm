import P196.Foundations.LychrelDigitSums

/-!
One fixed ordinary initial-width12 control. The same eleven canonical rows
have carry clock0100111000, the stated row1--6 prefixes/cuts, and first
palindrome10. The exact row1 coefficient2 is14.
All finite tables concern this new history only. Native compilation,
same-object replay and imported type/axiom audit remain pending.
No actual196 membership or all-width conclusion is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.Clock0100111000Control
open DecimalDigits Lychrel196
set_option autoImplicit false

def digit (n i : Nat) : Nat := n / 10 ^ i % 10

def width : Nat → Nat
  | 0 => 12
  | 1 => 12
  | 2 => 13
  | 3 => 13
  | 4 => 13
  | 5 => 14
  | 6 => 15
  | 7 => 16
  | 8 => 16
  | 9 => 16
  | 10 => 16
  | _ => 16

def clock : Nat → Nat
  | 1 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0

def coefficient (n t i : Nat) : Nat :=
  columnSum (digit (orbit n t)) (width t) i

def cut (n t k : Nat) : Nat :=
  carry (columnSum (digit (orbit n t)) (width t)) (width t - k)

def Feasible (n : Nat) : Prop :=
  0 < n ∧
  (∀ t, t ≤ 10 → Canonical (orbit n t) (digit (orbit n t)) (width t)) ∧
  (∀ t, t < 10 → carry (columnSum (digit (orbit n t)) (width t)) (width t) = clock t) ∧
  coefficient n 1 0 = 13 ∧
  (coefficient n 1 1 = 5 ∨ coefficient n 1 1 = 14) ∧
  (coefficient n 1 2 = 5 ∨ coefficient n 1 2 = 14) ∧
  (coefficient n 1 3 = 3 ∨ coefficient n 1 3 = 12) ∧
  coefficient n 2 0 = 4 ∧
  coefficient n 2 1 = 9 ∧
  coefficient n 2 2 = 10 ∧
  coefficient n 2 3 = 8 ∧
  coefficient n 3 0 = 9 ∧
  coefficient n 3 1 = 9 ∧
  coefficient n 3 2 = 0 ∧
  coefficient n 3 3 = 17 ∧
  coefficient n 4 0 = 18 ∧
  coefficient n 4 1 = 18 ∧
  coefficient n 4 2 = 1 ∧
  coefficient n 4 3 = 15 ∧
  coefficient n 6 0 = 10 ∧
  coefficient n 6 1 = 8 ∧
  coefficient n 6 2 = 10 ∧
  coefficient n 6 3 = 8 ∧
  coefficient n 5 3 = 7 ∧
  cut n 3 2 = 0 ∧
  cut n 3 3 = 1 ∧
  cut n 3 4 = 1 ∧
  cut n 4 3 = 1 ∧
  cut n 5 3 = 0 ∧
  Palindrome (orbit n 10) ∧
  (∀ t, t < 10 → ¬ Palindrome (orbit n t))

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def witness : Nat := 297209409934

def traceValue : Nat → Nat
  | 0 => 297209409934
  | 1 => 737114312726
  | 2 => 1364327724463
  | 3 => 5008604959094
  | 4 => 9918199027099
  | 5 => 19825408945298
  | 6 => 109080389398189
  | 7 => 1090974372479090
  | 8 => 2000717107269991
  | 9 => 4000344124439993
  | 10 => 7999688338869997
  | _ => 0

private theorem trace_table : ∀ t : Fin 11,
    orbit witness t.val = traceValue t.val := by decide

private theorem canonical_table : ∀ t : Fin 11,
    0 < width t.val ∧
      0 < digit (traceValue t.val) (width t.val - 1) ∧
      value (digit (traceValue t.val)) (width t.val) = traceValue t.val := by
  decide

private theorem carry_table : ∀ t : Fin 10,
    carry (columnSum (digit (traceValue t.val)) (width t.val)) (width t.val) =
      clock t.val := by decide

private theorem palindrome_table :
    Palindrome (traceValue 10) ∧
      ∀ t : Fin 10, ¬ Palindrome (traceValue t.val) := by decide

private theorem target_table :
    columnSum (digit (traceValue 1)) (width 1) 0 = 13 ∧
    columnSum (digit (traceValue 1)) (width 1) 1 = 5 ∧
    columnSum (digit (traceValue 1)) (width 1) 2 = 14 ∧
    columnSum (digit (traceValue 1)) (width 1) 3 = 3 ∧
    columnSum (digit (traceValue 2)) (width 2) 0 = 4 ∧
    columnSum (digit (traceValue 2)) (width 2) 1 = 9 ∧
    columnSum (digit (traceValue 2)) (width 2) 2 = 10 ∧
    columnSum (digit (traceValue 2)) (width 2) 3 = 8 ∧
    columnSum (digit (traceValue 3)) (width 3) 0 = 9 ∧
    columnSum (digit (traceValue 3)) (width 3) 1 = 9 ∧
    columnSum (digit (traceValue 3)) (width 3) 2 = 0 ∧
    columnSum (digit (traceValue 3)) (width 3) 3 = 17 ∧
    columnSum (digit (traceValue 4)) (width 4) 0 = 18 ∧
    columnSum (digit (traceValue 4)) (width 4) 1 = 18 ∧
    columnSum (digit (traceValue 4)) (width 4) 2 = 1 ∧
    columnSum (digit (traceValue 4)) (width 4) 3 = 15 ∧
    columnSum (digit (traceValue 6)) (width 6) 0 = 10 ∧
    columnSum (digit (traceValue 6)) (width 6) 1 = 8 ∧
    columnSum (digit (traceValue 6)) (width 6) 2 = 10 ∧
    columnSum (digit (traceValue 6)) (width 6) 3 = 8 ∧
    columnSum (digit (traceValue 5)) (width 5) 3 = 7 ∧
    carry (columnSum (digit (traceValue 3)) (width 3)) (width 3 - 2) = 0 ∧
    carry (columnSum (digit (traceValue 3)) (width 3)) (width 3 - 3) = 1 ∧
    carry (columnSum (digit (traceValue 3)) (width 3)) (width 3 - 4) = 1 ∧
    carry (columnSum (digit (traceValue 4)) (width 4)) (width 4 - 3) = 1 ∧
    carry (columnSum (digit (traceValue 5)) (width 5)) (width 5 - 3) = 0 := by decide

private theorem trace (t : Nat) (ht : t ≤ 10) :
    orbit witness t = traceValue t :=
  trace_table ⟨t, by omega⟩

private theorem canonical (t : Nat) (ht : t ≤ 10) :
    Canonical (orbit witness t) (digit (orbit witness t)) (width t) := by
  rw [trace t ht]
  have h := canonical_table ⟨t, by omega⟩
  refine ⟨h.1, ?_, h.2.1, h.2.2⟩
  intro i _
  have hm := Nat.mod_lt (traceValue t / 10 ^ i) (by decide : 0 < 10)
  change traceValue t / 10 ^ i % 10 ≤ 9
  omega

private theorem actual_carry (t : Nat) (ht : t < 10) :
    carry (columnSum (digit (orbit witness t)) (width t)) (width t) = clock t := by
  rw [trace t (by omega)]
  exact carry_table ⟨t, ht⟩

private theorem actual_branch :
    coefficient witness 1 0 = 13 ∧
    coefficient witness 1 1 = 5 ∧
    coefficient witness 1 2 = 14 ∧
    coefficient witness 1 3 = 3 ∧
    coefficient witness 2 0 = 4 ∧
    coefficient witness 2 1 = 9 ∧
    coefficient witness 2 2 = 10 ∧
    coefficient witness 2 3 = 8 ∧
    coefficient witness 3 0 = 9 ∧
    coefficient witness 3 1 = 9 ∧
    coefficient witness 3 2 = 0 ∧
    coefficient witness 3 3 = 17 ∧
    coefficient witness 4 0 = 18 ∧
    coefficient witness 4 1 = 18 ∧
    coefficient witness 4 2 = 1 ∧
    coefficient witness 4 3 = 15 ∧
    coefficient witness 6 0 = 10 ∧
    coefficient witness 6 1 = 8 ∧
    coefficient witness 6 2 = 10 ∧
    coefficient witness 6 3 = 8 ∧
    coefficient witness 5 3 = 7 ∧
    cut witness 3 2 = 0 ∧
    cut witness 3 3 = 1 ∧
    cut witness 3 4 = 1 ∧
    cut witness 4 3 = 1 ∧
    cut witness 5 3 = 0 := by
  simpa only [coefficient, cut,
    trace 1 (by decide), trace 2 (by decide), trace 3 (by decide),
    trace 4 (by decide), trace 5 (by decide), trace 6 (by decide)]
    using target_table

private theorem branch :
    coefficient witness 1 0 = 13 ∧
    (coefficient witness 1 1 = 5 ∨ coefficient witness 1 1 = 14) ∧
    (coefficient witness 1 2 = 5 ∨ coefficient witness 1 2 = 14) ∧
    (coefficient witness 1 3 = 3 ∨ coefficient witness 1 3 = 12) ∧
    coefficient witness 2 0 = 4 ∧
    coefficient witness 2 1 = 9 ∧
    coefficient witness 2 2 = 10 ∧
    coefficient witness 2 3 = 8 ∧
    coefficient witness 3 0 = 9 ∧
    coefficient witness 3 1 = 9 ∧
    coefficient witness 3 2 = 0 ∧
    coefficient witness 3 3 = 17 ∧
    coefficient witness 4 0 = 18 ∧
    coefficient witness 4 1 = 18 ∧
    coefficient witness 4 2 = 1 ∧
    coefficient witness 4 3 = 15 ∧
    coefficient witness 6 0 = 10 ∧
    coefficient witness 6 1 = 8 ∧
    coefficient witness 6 2 = 10 ∧
    coefficient witness 6 3 = 8 ∧
    coefficient witness 5 3 = 7 ∧
    cut witness 3 2 = 0 ∧
    cut witness 3 3 = 1 ∧
    cut witness 3 4 = 1 ∧
    cut witness 4 3 = 1 ∧
    cut witness 5 3 = 0 := by
  rcases actual_branch with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  exact ⟨h0, Or.inl h1, Or.inr h2, Or.inl h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩

private theorem first_hit :
    Palindrome (orbit witness 10) ∧
      ∀ t, t < 10 → ¬ Palindrome (orbit witness t) := by
  constructor
  · rw [trace 10 (by decide)]
    exact palindrome_table.1
  · intro t ht
    rw [trace t (by omega)]
    exact palindrome_table.2 ⟨t, ht⟩

/-- All eleven literal orbit values and every prescribed same-history clause. -/
theorem ordinary_control :
    (∀ t, t ≤ 10 → orbit witness t = traceValue t) ∧ Feasible witness := by
  constructor
  · exact trace
  · rcases branch with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
    exact ⟨by decide, canonical, actual_carry,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, first_hit.1, first_hit.2⟩

/-- The allowed row1 branch actually takes14 at zero-based coefficient2. -/
theorem row_one_third_coefficient_eq_fourteen :
    columnSum (digit (orbit witness 1)) 12 2 = 14 := by
  change coefficient witness 1 2 = 14
  exact actual_branch.2.2.1

#print axioms ordinary_control
#print axioms row_one_third_coefficient_eq_fourteen

end P196.Actual196NongrowthAdjacency.Clock0100111000Control
