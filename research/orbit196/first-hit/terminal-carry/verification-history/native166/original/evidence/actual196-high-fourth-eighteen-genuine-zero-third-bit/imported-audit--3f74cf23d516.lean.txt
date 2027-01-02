import P196.Actual196HighFourthEighteenGenuineZeroThirdBit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


example
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : 15≤U)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,9,11,U]) : False :=
  @Actual196HighFourthEighteenGenuineZeroThirdBit.actual_two_nine_eleven_upper_fourth_impossible t L U d hL hU hd hp

example
    (t L b : Nat) (d : Nat → Nat) (hL : 6≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,9,3,11+4*b]) :
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
          wordPrefix (columnSum e K) 4=[2,14,11,5+2*b]) ∨
       (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
          wordPrefix (columnSum e K) 4=[14,13,9,1+4*b])) :=
  @Actual196HighFourthEighteenGenuineZeroThirdBit.actual_five_nine_three_bit_predecessor t L b d hL hb hd hp

example
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[14,18,0,18,4+9*p,8+9*r]) :
    8≤t ∧ ∃ (e f q : Nat → Nat) (K v : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      K+1=L ∧ nextWidth (columnSum q K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum q K) K j=columnSum f L j) ∧
      DecimalDigits.carry (columnSum q K) K=1 ∧
      wordPrefix (columnSum e L) 6=[7,9,0,9,2+4*p,4+10*p+4*r] ∧
      wordPrefix (columnSum f L) 6=[3,9,10,4,1+2*p,2+5*p+2*r] ∧
      6≤K ∧ v<2 ∧ wordPrefix (columnSum q K) 6=
        [12,6,13,9,10+2*p,1+3*p+2*r+9*v] ∧
      ∃ (w x y : Nat → Nat) (F n : Nat),
        Canonical (orbit 196 ((((t-1)-1)-1)-1)) w K ∧
        Canonical (orbit 196 (((((t-1)-1)-1)-1)-1)) x K ∧
        Canonical (orbit 196 ((((((t-1)-1)-1)-1)-1)-1)) y K ∧
        nextWidth (columnSum w K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum w K) K j=columnSum q K j) ∧
        DecimalDigits.carry (columnSum w K) K=0 ∧
        nextWidth (columnSum x K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum x K) K j=columnSum w K j) ∧
        DecimalDigits.carry (columnSum x K) K=0 ∧
        nextWidth (columnSum y K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum y K) K j=columnSum x K j) ∧
        DecimalDigits.carry (columnSum y K) K=0 ∧
        F≤7 ∧ n<2 ∧ 2*F+n=3*p+2*r+9*v ∧
        wordPrefix (columnSum w K) 6=[6,3,6,9,15+p,F] ∧
        wordPrefix (columnSum x K) 6=[3,1,13,9,7,10*p+F/2] ∧
        wordPrefix (columnSum y K) 6=[1,10,16,9,3,5*p+v] ∧
        ∃ (u z : Nat → Nat) (J a b c : Nat),
          Canonical (orbit 196 (((((((t-1)-1)-1)-1)-1)-1)-1)) u J ∧
          Canonical (orbit 196 ((((((((t-1)-1)-1)-1)-1)-1)-1)-1)) z J ∧
          J+1=K ∧ 6≤J ∧
          nextWidth (columnSum u J) J=K ∧
          (∀ j, j<K → nextColumns (columnSum u J) J j=columnSum y K j) ∧
          DecimalDigits.carry (columnSum u J) J=1 ∧
          nextWidth (columnSum z J) J=J ∧
          (∀ j, j<J → nextColumns (columnSum z J) J j=columnSum u J j) ∧
          DecimalDigits.carry (columnSum z J) J=0 ∧
          a<2 ∧ b<2 ∧ c<2 ∧
          wordPrefix (columnSum u J) 5=[10,18,7+9*a,2+9*b,1+9*c] ∧
          wordPrefix (columnSum z J) 4=[5,9,3+5*a,1+10*(1-a)+4*b] ∧
          (a=0 → ∃ (o : Nat → Nat) (O : Nat),
            Canonical (orbit 196 (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1)) o O ∧ 5≤O ∧
            nextWidth (columnSum o O) O=J ∧
            (∀ j, j<J → nextColumns (columnSum o O) O j=columnSum z J j) ∧
            ((DecimalDigits.carry (columnSum o O) O=0 ∧ O=J ∧
                wordPrefix (columnSum o O) 4=[2,14,11,5+2*b]) ∨
             (DecimalDigits.carry (columnSum o O) O=1 ∧ O+1=J ∧
                wordPrefix (columnSum o O) 4=[14,13,9,1+4*b]))) :=
  @Actual196HighFourthEighteenGenuineZeroThirdBit.actual_fourteen_eighteen_genuine_zero_third_bit_predecessor t L p r d hL hpbit hrbit hd hp

#print axioms Actual196HighFourthEighteenGenuineZeroThirdBit.actual_two_nine_eleven_upper_fourth_impossible
#print axioms Actual196HighFourthEighteenGenuineZeroThirdBit.actual_five_nine_three_bit_predecessor
#print axioms Actual196HighFourthEighteenGenuineZeroThirdBit.actual_fourteen_eighteen_genuine_zero_third_bit_predecessor

#check @Actual196HighFourthEighteenGenuineZeroThirdBit.actual_two_nine_eleven_upper_fourth_impossible
#check @Actual196HighFourthEighteenGenuineZeroThirdBit.actual_five_nine_three_bit_predecessor
#check @Actual196HighFourthEighteenGenuineZeroThirdBit.actual_fourteen_eighteen_genuine_zero_third_bit_predecessor
