import P196.Direct196Nongrowth.FutureSixLowSeventh

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example :
    P196.Direct196Nongrowth.FutureSixLowSeventh.futureCases.all P196.Direct196Nongrowth.FutureSixLowSeventh.checkCase = true :=
  P196.Direct196Nongrowth.FutureSixLowSeventh.checked_future_cases

example
    (n t : Nat) (p allowed : List Nat)
    (hcase : (p,allowed) ∈ ([([1,7,15,10,9,8],[3,4,5,6,7,8,9,14,15,16,17,18]),([1,7,15,10,9,9],[0,1,4,6,8,9]),([1,7,15,11,4,5],[0,1,2,3,4,5,6,7,9,12,13,14,15,16,17,18]),([1,7,15,11,4,6],[2,3,4,5,6,7,8,9,14,15,16,17,18]),([1,7,15,11,4,7],[0,1])] : List (List Nat × List Nat)))
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 7 ≤ W i)
    (hp : [columnSum (d 0) (W 0) 0,columnSum (d 0) (W 0) 1,
      columnSum (d 0) (W 0) 2,columnSum (d 0) (W 0) 3,
      columnSum (d 0) (W 0) 4,columnSum (d 0) (W 0) 5] = p)
    (hlow : ∀ i : Nat, i < 7 → columnSum (d 6) (W 6) i ≤ 9) :
    columnSum (d 0) (W 0) 6 ∈ allowed :=
  P196.Direct196Nongrowth.FutureSixLowSeventh.numeric_future_seventh_allowed n t p allowed hcase d W hc hw hp hlow

#print axioms P196.Direct196Nongrowth.FutureSixLowSeventh.checked_future_cases
#print axioms P196.Direct196Nongrowth.FutureSixLowSeventh.numeric_future_seventh_allowed
