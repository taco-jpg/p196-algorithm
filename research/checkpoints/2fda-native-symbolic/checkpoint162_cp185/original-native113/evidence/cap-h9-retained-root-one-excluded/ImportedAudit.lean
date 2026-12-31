import P196.Actual196C2BOneHNineRetainedOneExcluded

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneHNineRetainedLowAncestry
open Actual196C2BOneHNineZeroReturnNinthCoupling
open Actual196C2BOneHNineRetainedOneTenthScalar
open Actual196C2BOneHNineRetainedOneExcluded

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t T K L M s k : Nat) (rd : Nat → Nat)
    (H U Q P F A E D S : Nat → Nat)
    (history : RetainedLowRootHistory t T 1 rd)
    (frame : HNineOuterNinthRestriction T K L M s k
      (columnSum rd T) H U Q P F A E D S)
    (hp7 : DecimalDigits.carry P (L-7)=1)
    (hf7 : DecimalDigits.carry F (L-7)=0)
    (ha7 : DecimalDigits.carry A (M-7)=0) : False :=
  Actual196C2BOneHNineRetainedOneExcluded.retained_low_one_frame_impossible t T K L M s k rd H U Q P F A E D S history frame hp7 hf7 ha7

#print Actual196C2BOneHNineRetainedOneExcluded.retained_low_one_frame_impossible
#print axioms Actual196C2BOneHNineRetainedOneExcluded.retained_low_one_frame_impossible

example
    (t T K L M s k x : Nat) (rd : Nat → Nat)
    (H U Q P F A E D S : Nat → Nat)
    (hd : Canonical (orbit 196 t) rd T)
    (hp : wordPrefix (columnSum rd T) 9=[9,14,11,5,4,5,9,11,x])
    (hx : 1≤x ∧ x≤2)
    (frame : HNineOuterNinthRestriction T K L M s k
      (columnSum rd T) H U Q P F A E D S)
    (hp7 : DecimalDigits.carry P (L-7)=1)
    (hf7 : DecimalDigits.carry F (L-7)=0)
    (ha7 : DecimalDigits.carry A (M-7)=0) : x=2 :=
  Actual196C2BOneHNineRetainedOneExcluded.actual_retained_low_root_two t T K L M s k x rd H U Q P F A E D S hd hp hx frame hp7 hf7 ha7

#print Actual196C2BOneHNineRetainedOneExcluded.actual_retained_low_root_two
#print axioms Actual196C2BOneHNineRetainedOneExcluded.actual_retained_low_root_two

#check @Actual196C2BOneHNineRetainedOneExcluded.retained_low_one_frame_impossible
#check @Actual196C2BOneHNineRetainedOneExcluded.actual_retained_low_root_two
