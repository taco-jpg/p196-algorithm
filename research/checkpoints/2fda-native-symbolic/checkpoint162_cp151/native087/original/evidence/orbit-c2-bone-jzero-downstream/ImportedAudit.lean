import P196.Actual196C2BOneJZeroDownstream

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

open Actual196C2BOneJZeroDownstream

example : (∀ (K V J : Nat) (_hK : 9≤K) (_hKV : K+1=V) (_hVJ : V+1=J)
    (w z y b v u q : Nat → Nat)
    (_hw : Admissible K w) (_hz : Admissible V z)
    (_hy : Admissible V y) (_hb : Admissible V b)
    (_hv : Admissible V v) (_hu : Admissible J u)
    (_hwp : wordPrefix w 5=[10,4,14,16,11])
    (_hwsixth : w 5=7 ∨ w 5=8)
    (_hzp : wordPrefix z 5=[1,5,9,12,9])
    (_hyp : wordPrefix y 4=[2,11,9,5])
    (_hbp : wordPrefix b 4=[5,2,9,11])
    (_hvp : wordPrefix v 4=[10,5,9,2])
    (_hup : wordPrefix u 4=[1,6,14,11])
    (_hzr4 : DecimalDigits.carry z (V-4)=1)
    (_hqUpper : q 4≤9)
    (_hwg : DecimalDigits.carry w K=1)
    (_hzn : DecimalDigits.carry z V=0)
    (_hyn : DecimalDigits.carry y V=0)
    (_hbn : DecimalDigits.carry b V=0)
    (_hvg : DecimalDigits.carry v V=1)
    (_hun : DecimalDigits.carry u J=0)
    (_hwz : ∀ i, i<V → nextColumns w K i=z i)
    (_hzy : ∀ i, i<V → nextColumns z V i=y i)
    (_hyb : ∀ i, i<V → nextColumns y V i=b i)
    (_hbv : ∀ i, i<V → nextColumns b V i=v i)
    (_hvu : ∀ i, i<J → nextColumns v V i=u i)
    (_huq : ∀ i, i<J → nextColumns u J i=q i),
    BOneJZeroDownstreamFrame K V J w z y b v u q) :=
  Actual196C2BOneJZeroDownstream.bone_jzero_downstream_from_same_maps

#check Actual196C2BOneJZeroDownstream.bone_jzero_downstream_from_same_maps
#print axioms Actual196C2BOneJZeroDownstream.bone_jzero_downstream_from_same_maps


#check @Actual196C2BOneJZeroDownstream.bone_jzero_downstream_from_same_maps
