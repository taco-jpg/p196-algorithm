import P196.Actual196C2BZeroComplementaryPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BZeroEmittedNine Actual196C2BZeroEmittedWindow
open Actual196C2BZeroEmittedWindowScalar
open Actual196C2BZeroComplementaryPorts

set_option autoImplicit false

example : ∀ (K V J L : Nat) (hV : 7≤V) (hJ : 7≤J)
    (hVJ : V+1=J) (hJL : J+1=L)
    (w z y bd v u q r h a f e p : Nat → Nat)
    (frame : EmittedNineFrame K V J w z y bd v u)
    (word : EmittedNineWordFrame L J p e f a h r q u)
    (hv : Admissible V v) (hu : Admissible J u)
    (hq : Admissible J q) (hr : Admissible J r)
    (hh : Admissible J h) (ha : Admissible L a) (hf : Admissible L f)
    (hqp : wordPrefix q 4=[2,13,9,3])
    (hrp : wordPrefix r 4=[5,6,9,7])
    (hhp : wordPrefix h 4=[10,12,18,15])
    (hap : wordPrefix a 4=[1,4,12,15])
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hrn : DecimalDigits.carry r J=0)
    (hhg : DecimalDigits.carry h J=1)
    (han : DecimalDigits.carry a L=0)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hrh : ∀ i, i<J → nextColumns r J i=h i)
    (hha : ∀ i, i<L → nextColumns h J i=a i)
    (haf : ∀ i, i<L → nextColumns a L i=f i)
    (hone : u 5=1) (hupper : DecimalDigits.carry u (J-6)=1),
    False :=
  @Actual196C2BZeroComplementaryPorts.emitted_one_one_impossible

#print axioms Actual196C2BZeroComplementaryPorts.emitted_one_one_impossible

example : ∀ (K V J L : Nat) (hV : 7≤V) (hJ : 7≤J)
    (hVJ : V+1=J) (hJL : J+1=L)
    (w z y bd v u q r h a f e p : Nat → Nat)
    (frame : EmittedNineFrame K V J w z y bd v u)
    (word : EmittedNineWordFrame L J p e f a h r q u)
    (hv : Admissible V v) (hu : Admissible J u)
    (hq : Admissible J q) (hr : Admissible J r)
    (hh : Admissible J h) (ha : Admissible L a) (hf : Admissible L f)
    (hqp : wordPrefix q 4=[2,13,9,3])
    (hrp : wordPrefix r 4=[5,6,9,7])
    (hhp : wordPrefix h 4=[10,12,18,15])
    (hap : wordPrefix a 4=[1,4,12,15])
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hrn : DecimalDigits.carry r J=0)
    (hhg : DecimalDigits.carry h J=1)
    (han : DecimalDigits.carry a L=0)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hrh : ∀ i, i<J → nextColumns r J i=h i)
    (hha : ∀ i, i<L → nextColumns h J i=a i)
    (haf : ∀ i, i<L → nextColumns a L i=f i),
    EmittedComplementaryPortCases (u 5) (DecimalDigits.carry u (J-6))
      (DecimalDigits.carry q (J-6)) (DecimalDigits.carry r (J-6)) :=
  @Actual196C2BZeroComplementaryPorts.emitted_four_port_cases

#print axioms Actual196C2BZeroComplementaryPorts.emitted_four_port_cases
