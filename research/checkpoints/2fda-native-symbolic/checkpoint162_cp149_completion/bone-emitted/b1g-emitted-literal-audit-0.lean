import P196.Actual196C2BOneEmittedBridge

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BZeroEmittedNine
open Actual196C2BOneEmittedBridge

set_option autoImplicit false

example : ∀ (K V J : Nat) (hK : 9≤K) (hKV : K+1=V) (hVJ : V+1=J)
    (w z y b v u : Nat → Nat)
    (hw : Admissible K w) (hz : Admissible V z)
    (hy : Admissible V y) (hb : Admissible V b)
    (hv : Admissible V v) (hu : Admissible J u)
    (hw4 : w 4=12) (hw5 : w 5=8)
    (hwc5 : DecimalDigits.carry w 5=1)
    (hzp : wordPrefix z 5=[1,5,9,12,10])
    (hyp : wordPrefix y 4=[2,11,9,5])
    (hbp : wordPrefix b 4=[5,2,9,11])
    (hvp : wordPrefix v 4=[10,5,9,2])
    (hup : wordPrefix u 4=[1,6,14,11])
    (huUpper : u 4≤8)
    (hwg : DecimalDigits.carry w K=1)
    (hzn : DecimalDigits.carry z V=0)
    (hyn : DecimalDigits.carry y V=0)
    (hbn : DecimalDigits.carry b V=0)
    (hvg : DecimalDigits.carry v V=1)
    (hwz : ∀ i, i<V → nextColumns w K i=z i)
    (hzy : ∀ i, i<V → nextColumns z V i=y i)
    (hyb : ∀ i, i<V → nextColumns y V i=b i)
    (hbv : ∀ i, i<V → nextColumns b V i=v i)
    (hvu : ∀ i, i<J → nextColumns v V i=u i),
    EmittedNineFrame K V J w z y b v u :=
  @Actual196C2BOneEmittedBridge.emitted_nine_from_same_fifth_maps

#print axioms Actual196C2BOneEmittedBridge.emitted_nine_from_same_fifth_maps
