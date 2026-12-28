import P196.Direct196Nongrowth.Foundation

/-!
SOURCE_ONLY_UNCOMPILED.
This is one explicit NON196 numeric witness for the surviving local
seven-midpoint profile. All decimal values, digits, folded rows and carry
claims below are closed data checked by ordinary kernel decide proofs.
No native_decide, new axiom, original196 occurrence or universal family
assertion is supplied. The source still requires actual Lean compilation.
The first palindrome is at step8 of this different starting value.
-/
namespace P196.Direct196Nongrowth.SevenMidpointLocalWitness

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def trace (k : Nat) : Nat :=
  ([964999999999999800000000000001,1065000000000008799999999999470,1814999999999986800000000005071,3520000000000073699999999999252,6050000000000037399999999999505,11109999999999974700000000000011,22110000000000722699999999990122,44220000000000345399999999991244,88439999999999699699999999993488] : List Nat).getD k 0

def width (k : Nat) : Nat :=
  ([30,31,31,31,31,32,32,32,32] : List Nat).getD k 0

def digits (k i : Nat) : Nat :=
  (([
  [1,0,0,0,0,0,0,0,0,0,0,0,0,0,8,9,9,9,9,9,9,9,9,9,9,9,9,4,6,9],
  [0,7,4,9,9,9,9,9,9,9,9,9,9,9,7,8,0,0,0,0,0,0,0,0,0,0,0,5,6,0,1],
  [1,7,0,5,0,0,0,0,0,0,0,0,0,0,8,6,8,9,9,9,9,9,9,9,9,9,9,4,1,8,1],
  [2,5,2,9,9,9,9,9,9,9,9,9,9,9,6,3,7,0,0,0,0,0,0,0,0,0,0,0,2,5,3],
  [5,0,5,9,9,9,9,9,9,9,9,9,9,9,3,7,3,0,0,0,0,0,0,0,0,0,0,0,5,0,6],
  [1,1,0,0,0,0,0,0,0,0,0,0,0,0,7,4,7,9,9,9,9,9,9,9,9,9,9,9,0,1,1,1],
  [2,2,1,0,9,9,9,9,9,9,9,9,9,9,6,2,2,7,0,0,0,0,0,0,0,0,0,0,1,1,2,2],
  [4,4,2,1,9,9,9,9,9,9,9,9,9,9,3,5,4,3,0,0,0,0,0,0,0,0,0,0,2,2,4,4],
  [8,8,4,3,9,9,9,9,9,9,9,9,9,9,6,9,9,6,9,9,9,9,9,9,9,9,9,9,3,4,8,8]
] : List (List Nat)).getD k []).getD i 0

def columns (k i : Nat) : Nat :=
  (([
  [10,6,4,9,9,9,9,9,9,9,9,9,9,9,17,17,9,9,9,9,9,9,9,9,9,9,9,4,6,10],
  [1,7,10,14,9,9,9,9,9,9,9,9,9,9,7,16,7,9,9,9,9,9,9,9,9,9,9,14,10,7,1],
  [2,15,1,9,9,9,9,9,9,9,9,9,9,9,16,12,16,9,9,9,9,9,9,9,9,9,9,9,1,15,2],
  [5,10,4,9,9,9,9,9,9,9,9,9,9,9,13,6,13,9,9,9,9,9,9,9,9,9,9,9,4,10,5],
  [11,0,10,9,9,9,9,9,9,9,9,9,9,9,6,14,6,9,9,9,9,9,9,9,9,9,9,9,10,0,11],
  [2,2,1,0,9,9,9,9,9,9,9,9,9,9,16,11,11,16,9,9,9,9,9,9,9,9,9,9,0,1,2,2],
  [4,4,2,1,9,9,9,9,9,9,9,9,9,9,13,4,4,13,9,9,9,9,9,9,9,9,9,9,1,2,4,4],
  [8,8,4,3,9,9,9,9,9,9,9,9,9,9,6,9,9,6,9,9,9,9,9,9,9,9,9,9,3,4,8,8],
  [16,16,8,6,18,18,18,18,18,18,18,18,18,18,12,18,18,12,18,18,18,18,18,18,18,18,18,18,6,8,16,16]
] : List (List Nat)).getD k []).getD i 0

def terminal (k : Nat) : Nat :=
  ([1,0,0,0,1,0,0,0,1] : List Nat).getD k 0

theorem seven_midpoint_local_rows :
    (∀ k : Fin 9, Canonical (trace k) (digits k) (width k)) ∧
    (∀ k : Fin 9, ∀ i : Fin (width k),
      columnSum (digits k) (width k) i=columns k i) ∧
    (∀ k : Fin 9, carry (columns k) (width k)=terminal k) ∧
    (∀ i : Fin (width 7), columns 7 i≤9) ∧
    (∀ k : Fin 7, ∃ i : Fin (width k), 10≤columns k i) ∧
    columns 0 14=17 ∧ columns 0 15=17 ∧
    columns 1 14=7 ∧ width 1=31 ∧
    columns 4 0=11 ∧ columns 4 1=0 ∧ columns 4 2=10 ∧
    columns 5 14=16 ∧ columns 5 15=11 ∧ columns 5 16=11 ∧
    columns 6 14=13 ∧ columns 6 15=4 ∧ columns 6 16=4 := by
  have hPositive : ∀ k : Fin 9, 0<width k := by decide
  have hDigits : ∀ k : Fin 9, ∀ i : Fin (width k), digits k i≤9 := by decide
  have hLead : ∀ k : Fin 9, 0<digits k (width k-1) := by decide
  have hValue : ∀ k : Fin 9, value (digits k) (width k)=trace k := by decide
  have hCanonical : ∀ k : Fin 9, Canonical (trace k) (digits k) (width k) := by
    intro k
    refine ⟨hPositive k,?_,hLead k,hValue k⟩
    intro i hi
    exact hDigits k ⟨i,hi⟩
  exact ⟨hCanonical,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩

theorem seven_midpoint_local_orbit :
    (∀ k : Fin 8, step (trace k)=trace (k.val+1)) ∧
    (∀ k : Fin 9, orbit (trace 0) k=trace k) ∧
    (∀ k : Fin 8, ¬ Palindrome (trace k)) ∧
    Palindrome (trace 8) ∧ trace 0≠196 := by
  have hStep : ∀ k : Fin 8, step (trace k)=trace (k.val+1) := by decide
  have hOrbit : ∀ k : Nat, k≤8 → orbit (trace 0) k=trace k := by
    intro k
    induction k with
    | zero =>
        intro _hk
        rfl
    | succ k ih =>
        intro hk
        change step (orbit (trace 0) k)=trace (k+1)
        rw [ih (by omega)]
        exact hStep ⟨k,by omega⟩
  refine ⟨hStep,?_,by decide,by decide,by decide⟩
  intro k
  exact hOrbit k (Nat.le_of_lt_succ k.isLt)

#print axioms seven_midpoint_local_rows
#print axioms seven_midpoint_local_orbit
end P196.Direct196Nongrowth.SevenMidpointLocalWitness
