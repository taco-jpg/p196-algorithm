import P196.Direct196Nongrowth.HighSeventeenZeroActualGuard

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Direct196Nongrowth

example
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    let ff := columnSum f W
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    12≤W ∧
    carry ff W=1 ∧ carry a (W+1)=1 ∧ carry e (W+2)=1 ∧
    Admissible (W+1) a ∧ Admissible (W+2) e ∧ Admissible (W+3) d ∧
    a 8=8 ∧ e 8=15 ∧ a 9=0 ∧ e 9=8 ∧
    carry ff 10=0 ∧ carry a 10=0 ∧ carry e 10=0 := by
  intro hF7 hF8 hF9
  exact P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_high_seventeen_double_zero_initial_growth t W f ht hf hRoom hPrefix hF7 hF8 hF9

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_high_seventeen_double_zero_initial_growth

example
    (t W : Nat) (f v : Nat → Nat)
    (ht : 3≤t) (hf : Canonical (orbit 196 (t-3)) f W)
    (hSame : iterPairs (columnSum f W) W 7=(W+4,v))
    (hvZero : carry v (W+4)=0)
    (hvOneZero : carry (nextColumns v (W+4)) (W+4)=0)
    (hvTwoZero : carry (nextColumns (nextColumns v (W+4)) (W+4)) (W+4)=0)
    (hPal : Palindrome (orbit 196 (t+7))) :
    ∀ i, i<W+4 →
      _root_.Direct196Nongrowth.DoubleLowGuard (v i)
        (carry v i+carry v (W+4-1-i))
        (carry (nextColumns v (W+4)) i+
          carry (nextColumns v (W+4)) (W+4-1-i)) :=
  P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_seven_step_guards_public t W f v ht hf hSame hvZero hvOneZero hvTwoZero hPal

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_seven_step_guards_public
