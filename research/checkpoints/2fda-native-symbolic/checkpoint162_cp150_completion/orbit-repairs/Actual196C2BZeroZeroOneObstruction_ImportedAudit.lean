import P196.Actual196C2BZeroZeroOneObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196OneGrowthFirstHitWord
open Actual196C2BZeroEmittedNine Actual196C2BZeroEmittedWindow
open Actual196C2BZeroEmittedWindowScalar Actual196C2BZeroZeroOneScalar
open Actual196C2BZeroZeroOneObstruction

set_option autoImplicit false

example : ∀ (K V J L : Nat) (hK : 8≤K)
    (hKV : K+1=V) (hVJ : V+1=J) (hJL : J+1=L)
    (w z y bd v u q r h a f e p : Nat → Nat)
    (frame : EmittedNineFrame K V J w z y bd v u)
    (word : EmittedNineWordFrame L J p e f a h r q u)
    (hw : Admissible K w)
    (hz : Admissible V z) (hy : Admissible V y)
    (hbd : Admissible V bd) (hv : Admissible V v)
    (hu : Admissible J u) (hq : Admissible J q)
    (hr : Admissible J r) (hh : Admissible J h)
    (ha : Admissible L a) (hf : Admissible L f)
    (he : Admissible L e) (hp : Admissible L p)
    (hwp : wordPrefix w 6=[10,4,5,7,12,8]) (hw6bound : w 6≤12)
    (hqp : wordPrefix q 4=[2,13,9,3])
    (hrp : wordPrefix r 4=[5,6,9,7])
    (hhp : wordPrefix h 4=[10,12,18,15])
    (hap : wordPrefix a 4=[1,4,12,15])
    (hfp : wordPrefix f 3=[2,9,5])
    (hep : wordPrefix e 3=[4,18,11])
    (hpp : wordPrefix p 3=[9,17,3])
    (hwg : DecimalDigits.carry w K=1)
    (hzn : DecimalDigits.carry z V=0)
    (hyn : DecimalDigits.carry y V=0)
    (hbdn : DecimalDigits.carry bd V=0)
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hrn : DecimalDigits.carry r J=0)
    (hhg : DecimalDigits.carry h J=1)
    (han : DecimalDigits.carry a L=0)
    (hfn : DecimalDigits.carry f L=0)
    (hen : DecimalDigits.carry e L=0)
    (hpg : DecimalDigits.carry p L=1)
    (hwz : ∀ i, i<V → nextColumns w K i=z i)
    (hzy : ∀ i, i<V → nextColumns z V i=y i)
    (hybd : ∀ i, i<V → nextColumns y V i=bd i)
    (hbdv : ∀ i, i<V → nextColumns bd V i=v i)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hrh : ∀ i, i<J → nextColumns r J i=h i)
    (hha : ∀ i, i<L → nextColumns h J i=a i)
    (haf : ∀ i, i<L → nextColumns a L i=f i)
    (hfe : ∀ i, i<L → nextColumns f L i=e i)
    (hepmap : ∀ i, i<L → nextColumns e L i=p i)
    (hword : LowGrowthWord (nextColumns p L) (L+1))
    (hzero : u 5=0),
    False :=
  @Actual196C2BZeroZeroOneObstruction.emitted_zero_one_impossible

#print axioms Actual196C2BZeroZeroOneObstruction.emitted_zero_one_impossible
