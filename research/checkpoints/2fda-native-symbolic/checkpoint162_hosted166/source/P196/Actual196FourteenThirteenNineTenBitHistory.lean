import P196.Actual196FourteenThirteenNineSmallFourthHistory
import P196.Actual196EightFourNineTenBitHistory

/-!
Retain the complete original small-fourth history and strengthen only
its C=9 callback, on the SAME g and N already supplied by that callback.
The three nongrowing steps, growing step, and conditional source18 history
remain attached to the original actual witness. C=14, the original
nongrowing incoming arm, and a=1 remain unchanged.
-/
namespace Actual196FourteenThirteenNineTenBitHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenThirteenNineSmallFourthHistory
open Actual196EightFourNineTenBitHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FourteenThirteenNineTenBitHistory
    (t L b : Nat) (d : Nat → Nat) : Prop :=
  2≤t ∧ 8≤L ∧ ∃ (e f : Nat → Nat) (K M C : Nat),
    Canonical (orbit 196 (t-1)) e K ∧
    Canonical (orbit 196 ((t-1)-1)) f M ∧
    K=L ∧ M+1=K ∧ 7≤M ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    nextWidth (columnSum f M) M=K ∧
    (∀ j, j<K → nextColumns (columnSum f M) M j=columnSum e K j) ∧
    DecimalDigits.carry (columnSum f M) M=1 ∧
    wordPrefix (columnSum e K) 4=[7,6,C,10+2*b] ∧
    NoOverflow [14,13,9,1+4*b] (wordPrefix (columnSum e K) 4) 0 0 ∧
    OverflowTail [6,C,10+2*b] (segment (columnSum f M) 1 3) 16 1 1 ∧
    ((C=9 ∧ wordPrefix (columnSum f M) 4=[16,9,9,2*b] ∧
        ∃ n, n<2 ∧ SevenColumn.carry (2*b) n=0) ∨
     (C=14 ∧ ∃ c n, c<2 ∧ n<2 ∧
        wordPrefix (columnSum f M) 4=[16,9,4,6+2*b+9*c] ∧
        SevenColumn.carry (6+2*b+9*c) n=c)) ∧
    (C=9 → ∃ (g : Nat → Nat) (N : Nat),
      SameNongrowingFourStep ((t-1)-1) M f g N
        [16,9,9,2*b] [8,4,9,10+b] ∧
      EightFourNineTenBitHistory (((t-1)-1)-1) N b g)

theorem fourteen_thirteen_nine_ten_bit_refine
    (t L b : Nat) (d : Nat → Nat) (hb : b<2)
    (history : FourteenThirteenNineSmallFourthHistory t L b d) :
    FourteenThirteenNineTenBitHistory t L b d := by
  obtain ⟨ht,hL,e,f,K,M,C,he,hf,hKL,hMK,hM,hw0,hm0,hn0,hw1,hm1,hg1,
    hep,hno,hov,hcases,hsmall⟩ := history
  refine ⟨ht,hL,e,f,K,M,C,he,hf,hKL,hMK,hM,hw0,hm0,hn0,hw1,hm1,hg1,
    hep,hno,hov,hcases,?_⟩
  intro hC9
  obtain ⟨g,N,hstep⟩ := hsmall hC9
  have hNM : N=M := hstep.2.1
  have hgp : wordPrefix (columnSum g N) 4=[8,4,9,10+b] :=
    hstep.2.2.2.2.2.2.1
  refine ⟨g,N,hstep,?_⟩
  exact actual_eight_four_nine_ten_bit_history
    (((t-1)-1)-1) N b g (by omega) hb hstep.1 hgp

theorem fourteen_thirteen_nine_ten_bit_preserves
    (t L b : Nat) (d : Nat → Nat)
    (history : FourteenThirteenNineTenBitHistory t L b d) :
    FourteenThirteenNineSmallFourthHistory t L b d := by
  obtain ⟨ht,hL,e,f,K,M,C,he,hf,hKL,hMK,hM,hw0,hm0,hn0,hw1,hm1,hg1,
    hep,hno,hov,hcases,hnew⟩ := history
  refine ⟨ht,hL,e,f,K,M,C,he,hf,hKL,hMK,hM,hw0,hm0,hn0,hw1,hm1,hg1,
    hep,hno,hov,hcases,?_⟩
  intro hC9
  obtain ⟨g,N,hstep,_hdeeper⟩ := hnew hC9
  exact ⟨g,N,hstep⟩

theorem actual_fourteen_eighteen_genuine_zero_third_ten_bit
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
                wordPrefix (columnSum o O) 4=[14,13,9,1+4*b])) ∧
            (DecimalDigits.carry (columnSum o O) O=1 →
              FourteenThirteenNineTenBitHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o)) := by
  obtain ⟨ht,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
      hep,hfp,hK6,hv,hqp,w,x,y,F,n,hw,hx,hy,hww,hmw,hnw,hwx,hmx,hnx,hwy,hmy,hny,
      hF,hn,hpar,hwp,hxp,hyp,u,z,J,a,b,c,hu,hz,hJK,hJ6,hwu,hmu,hgu,hwz,hmz,hnz,
      ha,hb,hc,hup,hzp,hprior⟩ :=
    actual_fourteen_eighteen_genuine_zero_third_small_fourth
      t L p r d hL hpbit hrbit hd hp
  refine ⟨ht,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
      hep,hfp,hK6,hv,hqp,w,x,y,F,n,hw,hx,hy,hww,hmw,hnw,hwx,hmx,hnx,hwy,hmy,hny,
      hF,hn,hpar,hwp,hxp,hyp,u,z,J,a,b,c,hu,hz,hJK,hJ6,hwu,hmu,hgu,hwz,hmz,hnz,
      ha,hb,hc,hup,hzp,?_⟩
  intro ha0
  obtain ⟨o,O,ho,hO,hwo,hmo,hmodes,hgrowth⟩ := hprior ha0
  refine ⟨o,O,ho,hO,hwo,hmo,hmodes,?_⟩
  intro hgo
  exact fourteen_thirteen_nine_ten_bit_refine
    (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o hb (hgrowth hgo)

end Actual196FourteenThirteenNineTenBitHistory

#print axioms Actual196FourteenThirteenNineTenBitHistory.fourteen_thirteen_nine_ten_bit_refine
#print axioms Actual196FourteenThirteenNineTenBitHistory.fourteen_thirteen_nine_ten_bit_preserves
#print axioms Actual196FourteenThirteenNineTenBitHistory.actual_fourteen_eighteen_genuine_zero_third_ten_bit
