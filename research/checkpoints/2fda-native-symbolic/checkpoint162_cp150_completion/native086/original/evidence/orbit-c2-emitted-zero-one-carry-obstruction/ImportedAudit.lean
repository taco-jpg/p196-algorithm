import P196.Actual196C2EmittedZeroOneCarryObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196OneGrowthFirstHitWord
open Actual196C2BZeroEmittedNine Actual196C2BZeroEmittedWindow
open Actual196C2BZeroEmittedWindowScalar Actual196C2BZeroZeroOneScalar
open Actual196C2EmittedZeroOneCarryObstruction

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (K V J L : Nat) (_hK : 8≤K)
    (_hKV : K+1=V) (_hVJ : V+1=J) (_hJL : J+1=L)
    (w z y bd v u q r h a f e p : Nat → Nat)
    (_frame : EmittedNineFrame K V J w z y bd v u)
    (_word : EmittedNineWordFrame L J p e f a h r q u)
    (_hw : Admissible K w)
    (_hz : Admissible V z) (_hy : Admissible V y)
    (_hbd : Admissible V bd) (_hv : Admissible V v)
    (_hu : Admissible J u) (_hq : Admissible J q)
    (_hr : Admissible J r) (_hh : Admissible J h)
    (_ha : Admissible L a) (_hf : Admissible L f)
    (_he : Admissible L e) (_hp : Admissible L p)
    (_hw5 : w 5=8) (_hwc6 : DecimalDigits.carry w 6=0)
    (_hw6bound : w 6≤12)
    (_hqp : wordPrefix q 4=[2,13,9,3])
    (_hrp : wordPrefix r 4=[5,6,9,7])
    (_hhp : wordPrefix h 4=[10,12,18,15])
    (_hap : wordPrefix a 4=[1,4,12,15])
    (_hfp : wordPrefix f 3=[2,9,5])
    (_hep : wordPrefix e 3=[4,18,11])
    (_hpp : wordPrefix p 3=[9,17,3])
    (_hwg : DecimalDigits.carry w K=1)
    (_hzn : DecimalDigits.carry z V=0)
    (_hyn : DecimalDigits.carry y V=0)
    (_hbdn : DecimalDigits.carry bd V=0)
    (_hvg : DecimalDigits.carry v V=1)
    (_hun : DecimalDigits.carry u J=0)
    (_hqn : DecimalDigits.carry q J=0)
    (_hrn : DecimalDigits.carry r J=0)
    (_hhg : DecimalDigits.carry h J=1)
    (_han : DecimalDigits.carry a L=0)
    (_hfn : DecimalDigits.carry f L=0)
    (_hen : DecimalDigits.carry e L=0)
    (_hpg : DecimalDigits.carry p L=1)
    (_hwz : ∀ i, i<V → nextColumns w K i=z i)
    (_hzy : ∀ i, i<V → nextColumns z V i=y i)
    (_hybd : ∀ i, i<V → nextColumns y V i=bd i)
    (_hbdv : ∀ i, i<V → nextColumns bd V i=v i)
    (_hvu : ∀ i, i<J → nextColumns v V i=u i)
    (_huq : ∀ i, i<J → nextColumns u J i=q i)
    (_hqr : ∀ i, i<J → nextColumns q J i=r i)
    (_hrh : ∀ i, i<J → nextColumns r J i=h i)
    (_hha : ∀ i, i<L → nextColumns h J i=a i)
    (_haf : ∀ i, i<L → nextColumns a L i=f i)
    (_hfe : ∀ i, i<L → nextColumns f L i=e i)
    (_hepmap : ∀ i, i<L → nextColumns e L i=p i)
    (_hword : LowGrowthWord (nextColumns p L) (L+1))
    (_hzero : u 5=0),
    False :=
  @Actual196C2EmittedZeroOneCarryObstruction.emitted_zero_one_impossible

#print axioms Actual196C2EmittedZeroOneCarryObstruction.emitted_zero_one_impossible

#check @Actual196C2EmittedZeroOneCarryObstruction.emitted_zero_one_impossible
