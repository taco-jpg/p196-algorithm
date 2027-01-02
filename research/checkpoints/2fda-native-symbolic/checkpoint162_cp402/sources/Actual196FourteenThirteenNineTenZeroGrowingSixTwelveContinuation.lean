import Lean
import P196.Actual196SixTwelveFourteenNineGrowingContinuation
import P196.Actual196FourteenThirteenNineTenZeroGrowingSixTwelveHistory

/-!
Retain every complete original history and its SAME actual witnesses.
Only the two incoming histories at the selected [6,12,14,9] ancestor
are strengthened by the new growing continuation. Both original modes,
both z branches, C=14, a=1 and all other callbacks remain intact.
-/
namespace Actual196FourteenThirteenNineTenZeroGrowingSixTwelveContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196EightFourNineTenBitHistory
open Actual196FourteenThirteenNineTenBitHistory
open Actual196FourteenThirteenNineTenZeroHistory
open Actual196TenNineOneTwoGrowingHistory
open Actual196FourteenThirteenNineTenZeroGrowingHistory
open Actual196NineNineElevenNineBitHistory
open Actual196FourteenThirteenNineTenZeroGrowingPortsHistory
open Actual196FourteenThirteenNineTenZeroGrowingTerminalHistory
open Actual196TwoFourteenPZeroAOne
open Actual196FourNineFifteenNineHistory

open Actual196ThirteenFiveNineNineEarlierHistory
open Actual196FourteenThirteenNineTenZeroGrowingIncomingHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196FourteenThirteenNineTenZeroGrowingEarlierHistory
open Actual196SixTwelveFourteenNineHistory

open Actual196FourteenThirteenNineTenZeroGrowingSixTwelveHistory
open Actual196SixTwelveFourteenNineGrowingContinuation

def ThirteenFiveNineNineSixTwelveContinuationHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ThirteenFiveNineNineSixTwelveHistory t L d ∧
  (0<t ∧ 5≤L ∧ ∃ (e : Nat → Nat) (K : Nat),
    5≤K ∧ t-1<t ∧
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum d L) 4=[13,5,9,9] ∧
    wordPrefix (columnSum e K) 4=[6,12,14,9] ∧
    NoOverflow [13,5,9,9] (wordPrefix (columnSum e K) 4) 0 0 ∧
    SixTwelveFourteenNineHistory (t-1) K e ∧
    SixTwelveFourteenNineGrowingContinuation (t-1) K e)

private theorem thirteen_five_nine_nine_six_twelve_continuation_refine
    (t L : Nat) (d : Nat → Nat)
    (history : ThirteenFiveNineNineSixTwelveHistory t L d) :
    ThirteenFiveNineNineSixTwelveContinuationHistory t L d := by
  refine ⟨history,?_⟩
  obtain ⟨ht,hL,e,K,hK,hage,he,hKL,hw,hm,ho,hp,hs,hno,hsix⟩ := history
  exact ⟨ht,hL,e,K,hK,hage,he,hKL,hw,hm,ho,hp,hs,hno,hsix,
    actual_six_twelve_fourteen_nine_growing_continuation (t-1) K e hK he hs⟩

def FourNineFifteenNineSixTwelveContinuationHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  FourNineFifteenNineSixTwelveHistory t L d ∧
  (6≤L ∧ ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[2,4,17,14] ∧
      NoOverflow [4,9,15,9] (wordPrefix (columnSum e K) 4) 0 0 ∧
      ∃ (f : Nat → Nat) (H : Nat),
        SameNongrowingFourStep (t-1) K e f H [2,4,17,14] [1,2,8,17] ∧
        6≤H ∧ OneTwoEightSeventeenEarlierHistory ((t-1)-1) H f) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[13,5,9,9] ∧
      OverflowTail [9,15,9] (segment (columnSum e K) 1 3) 13 1 1 ∧
      ThirteenFiveNineNineEarlierHistory (t-1) K e ∧
      ThirteenFiveNineNineSixTwelveHistory (t-1) K e ∧
      ThirteenFiveNineNineSixTwelveContinuationHistory (t-1) K e)))

private theorem four_nine_fifteen_nine_six_twelve_continuation_refine
    (t L : Nat) (d : Nat → Nat)
    (history : FourNineFifteenNineSixTwelveHistory t L d) :
    FourNineFifteenNineSixTwelveContinuationHistory t L d := by
  refine ⟨history,?_⟩
  obtain ⟨hL,e,K,he,hK,hw,hm,hcases⟩ := history
  rcases hcases with hng | hg
  · exact ⟨hL,e,K,he,hK,hw,hm,Or.inl hng⟩
  · obtain ⟨ho,hKL,hp,htail,hprior,hsix⟩ := hg
    exact ⟨hL,e,K,he,hK,hw,hm,Or.inr
      ⟨ho,hKL,hp,htail,hprior,hsix,
        thirteen_five_nine_nine_six_twelve_continuation_refine (t-1) K e hsix⟩⟩

def NineNineElevenNineSixTwelveContinuationHistory
    (t L z : Nat) (d : Nat → Nat) : Prop :=
  NineNineElevenNineSixTwelveHistory t L z d ∧
  (z<2 ∧ 4≤t ∧ 5≤L ∧ ∃ (e : Nat → Nat) (K w : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 5≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧ w<2 ∧ w≤z ∧
    NineNineElevenNongrowingPorts (columnSum e K) K z (1-z) ∧
    wordPrefix (columnSum e K) 4=[4,9+5*z,15,9-5*w] ∧
    DecimalDigits.carry (columnSum e K) 4=1-w ∧
    9*z=SevenColumn.lowDigit (columnSum e K 3) 1+
      SevenColumn.lowDigit (columnSum e K 3) (1-z) ∧ w=0 ∧
    (z=0 → FourNineFifteenNineHistory (t-1) K e) ∧
    (z=0 → FourNineFifteenNineEarlierHistory (t-1) K e) ∧
    (z=0 → FourNineFifteenNineSixTwelveHistory (t-1) K e) ∧
    (z=0 → FourNineFifteenNineSixTwelveContinuationHistory (t-1) K e))

private theorem nine_nine_eleven_nine_six_twelve_continuation_refine
    (t L z : Nat) (d : Nat → Nat)
    (history : NineNineElevenNineSixTwelveHistory t L z d) :
    NineNineElevenNineSixTwelveContinuationHistory t L z d := by
  refine ⟨history,?_⟩
  obtain ⟨hz,ht,hL,e,K,w,he,hKL,hK,hage,hw,hm,ho,hwb,hwz,hports,hp,hcarry,hem,hw0,hprior,hearlier,hsix⟩ := history
  refine ⟨hz,ht,hL,e,K,w,he,hKL,hK,hage,hw,hm,ho,hwb,hwz,hports,hp,hcarry,hem,hw0,hprior,hearlier,hsix,?_⟩
  intro hz0
  exact four_nine_fifteen_nine_six_twelve_continuation_refine (t-1) K e (hsix hz0)

def TenNineOneTwoGrowingSixTwelveContinuationHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  TenNineOneTwoGrowingSixTwelveHistory t L d ∧
  (0<t ∧ 8≤L ∧ ∃ (e : Nat → Nat) (K z n : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧ z<2 ∧ n<2 ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[9,9,11,9*z] ∧
    OverflowTail [9,1,2] (segment (columnSum e K) 1 3) 9 0 1 ∧
    SevenColumn.carry (9*z) 1=z ∧ SevenColumn.carry (9*z) n=z ∧
    NineNineElevenNineBitHistory (t-1) K z e ∧
    NineNineElevenNineTerminalHistory (t-1) K z e ∧
    NineNineElevenNineIncomingHistory (t-1) K z e ∧
    NineNineElevenNineEarlierHistory (t-1) K z e ∧
    NineNineElevenNineSixTwelveHistory (t-1) K z e ∧
    NineNineElevenNineSixTwelveContinuationHistory (t-1) K z e)

private theorem ten_nine_one_two_growing_six_twelve_continuation_refine
    (t L : Nat) (d : Nat → Nat)
    (history : TenNineOneTwoGrowingSixTwelveHistory t L d) :
    TenNineOneTwoGrowingSixTwelveContinuationHistory t L d := by
  refine ⟨history,?_⟩
  obtain ⟨ht,hL,e,K,z,n,he,hKL,hK,hz,hn,hw,hm,ho,hp,htail,hlow,hterminal,hbit,hprevious,hincoming,hearlier,hsix⟩ := history
  exact ⟨ht,hL,e,K,z,n,he,hKL,hK,hz,hn,hw,hm,ho,hp,htail,hlow,hterminal,hbit,hprevious,hincoming,hearlier,hsix,
    nine_nine_eleven_nine_six_twelve_continuation_refine (t-1) K z e hsix⟩

def EightFourNineTenZeroGrowingSixTwelveContinuationHistory
    (t L b : Nat) (d : Nat → Nat) : Prop :=
  EightFourNineTenZeroGrowingSixTwelveHistory t L b d ∧
  (4≤t ∧ 8≤L ∧ ∃ (e f g q : Nat → Nat) (E F G K r n : Nat),
    SameNongrowingFourStep t L d e E [8,4,9,10+b] [4,2,4,15] ∧
    SameNongrowingFourStep (t-1) E e f F [4,2,4,15] [2,1,2,7] ∧
    SameNongrowingFourStep ((t-1)-1) F f g G [2,1,2,7] [1,0,11,3] ∧
    Canonical (orbit 196 ((((t-1)-1)-1)-1)) q K ∧
    K+1=G ∧ 7≤K ∧ r<2 ∧ n<2 ∧
    nextWidth (columnSum q K) K=G ∧
    (∀ j, j<G → nextColumns (columnSum q K) K j=columnSum g G j) ∧
    DecimalDigits.carry (columnSum q K) K=1 ∧
    wordPrefix (columnSum q K) 4=[10,9,1,2+9*r] ∧
    OverflowTail [0,11,3] (segment (columnSum q K) 1 3) 10 1 1 ∧
    SevenColumn.carry (2+9*r) 0=r ∧
    SevenColumn.carry (2+9*r) n=r ∧
    (r=1 → TenNineOneElevenGrowingHistory ((((t-1)-1)-1)-1) K q) ∧
    r=0 ∧
    TenNineOneTwoGrowingHistory ((((t-1)-1)-1)-1) K q ∧
    TenNineOneTwoGrowingPortsHistory ((((t-1)-1)-1)-1) K q ∧
    TenNineOneTwoGrowingTerminalHistory ((((t-1)-1)-1)-1) K q ∧
    TenNineOneTwoGrowingIncomingHistory ((((t-1)-1)-1)-1) K q ∧
    TenNineOneTwoGrowingEarlierHistory ((((t-1)-1)-1)-1) K q ∧
    TenNineOneTwoGrowingSixTwelveHistory ((((t-1)-1)-1)-1) K q ∧
    TenNineOneTwoGrowingSixTwelveContinuationHistory ((((t-1)-1)-1)-1) K q)

private theorem eight_four_nine_ten_zero_growing_six_twelve_continuation_refine
    (t L b : Nat) (d : Nat → Nat)
    (history : EightFourNineTenZeroGrowingSixTwelveHistory t L b d) :
    EightFourNineTenZeroGrowingSixTwelveContinuationHistory t L b d := by
  refine ⟨history,?_⟩
  obtain ⟨ht,hL,e,f,g,q,E,F,G,K,r,n,hstep0,hstep1,hstep2,
    hq,hKG,hK7,hr,hn,hwq,hmq,hoq,hqp,htail,hlow,hterminal,hfuture,hr0,hgrowing,hports,hprevious,hincoming,hearlier,hsix⟩ := history
  exact ⟨ht,hL,e,f,g,q,E,F,G,K,r,n,hstep0,hstep1,hstep2,
    hq,hKG,hK7,hr,hn,hwq,hmq,hoq,hqp,htail,hlow,hterminal,hfuture,hr0,hgrowing,hports,hprevious,hincoming,hearlier,hsix,
    ten_nine_one_two_growing_six_twelve_continuation_refine ((((t-1)-1)-1)-1) K q hsix⟩

def FourteenThirteenNineTenZeroGrowingSixTwelveContinuationHistory
    (t L b : Nat) (d : Nat → Nat) : Prop :=
  FourteenThirteenNineTenZeroGrowingSixTwelveHistory t L b d ∧
  (2≤t ∧ 8≤L ∧ ∃ (e f : Nat → Nat) (K M C : Nat),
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
      EightFourNineTenZeroGrowingHistory (((t-1)-1)-1) N b g ∧
      EightFourNineTenZeroGrowingPortsHistory (((t-1)-1)-1) N b g ∧
      EightFourNineTenZeroGrowingTerminalHistory (((t-1)-1)-1) N b g ∧
      EightFourNineTenZeroGrowingIncomingHistory (((t-1)-1)-1) N b g ∧
      EightFourNineTenZeroGrowingEarlierHistory (((t-1)-1)-1) N b g ∧
      EightFourNineTenZeroGrowingSixTwelveHistory (((t-1)-1)-1) N b g ∧
      EightFourNineTenZeroGrowingSixTwelveContinuationHistory (((t-1)-1)-1) N b g))

theorem fourteen_thirteen_nine_ten_zero_growing_six_twelve_continuation_refine
    (t L b : Nat) (d : Nat → Nat)
    (history : FourteenThirteenNineTenZeroGrowingSixTwelveHistory t L b d) :
    FourteenThirteenNineTenZeroGrowingSixTwelveContinuationHistory t L b d := by
  refine ⟨history,?_⟩
  obtain ⟨ht,hL,e,f,K,M,C,he,hf,hKL,hMK,hM,hw0,hm0,hn0,hw1,hm1,hg1,
    hep,hno,hov,hcases,hprior⟩ := history
  refine ⟨ht,hL,e,f,K,M,C,he,hf,hKL,hMK,hM,hw0,hm0,hn0,hw1,hm1,hg1,
    hep,hno,hov,hcases,?_⟩
  intro hC9
  obtain ⟨g,N,hstep,hdeeper,hports,hterminal,hincoming,hearlier,hsix⟩ := hprior hC9
  exact ⟨g,N,hstep,hdeeper,hports,hterminal,hincoming,hearlier,hsix,
    eight_four_nine_ten_zero_growing_six_twelve_continuation_refine (((t-1)-1)-1) N b g hsix⟩

theorem fourteen_thirteen_nine_ten_zero_growing_six_twelve_continuation_preserves
    (t L b : Nat) (d : Nat → Nat)
    (history : FourteenThirteenNineTenZeroGrowingSixTwelveContinuationHistory t L b d) :
    FourteenThirteenNineTenZeroGrowingSixTwelveHistory t L b d :=
  history.1

theorem actual_fourteen_eighteen_genuine_zero_third_ten_zero_growing_six_twelve_continuation
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[14,18,0,18,4+9*p,8+9*r]) :
    (8≤t ∧ ∃ (e f q : Nat → Nat) (K v : Nat),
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
              FourteenThirteenNineTenZeroGrowingHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingPortsHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingTerminalHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingIncomingHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingEarlierHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingSixTwelveHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o))) ∧
    (8≤t ∧ ∃ (e f q : Nat → Nat) (K v : Nat),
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
              FourteenThirteenNineTenZeroGrowingHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingPortsHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingTerminalHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingIncomingHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingEarlierHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingSixTwelveHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o ∧
              FourteenThirteenNineTenZeroGrowingSixTwelveContinuationHistory
                (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o))) := by
  have old :=
    Actual196FourteenThirteenNineTenZeroGrowingSixTwelveHistory.actual_fourteen_eighteen_genuine_zero_third_ten_zero_growing_six_twelve
      t L p r d hL hpbit hrbit hd hp
  refine ⟨old,?_⟩
  obtain ⟨ht,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
      hep,hfp,hK6,hv,hqp,w,x,y,F,n,hw,hx,hy,hww,hmw,hnw,hwx,hmx,hnx,hwy,hmy,hny,
      hF,hn,hpar,hwp,hxp,hyp,u,z,J,a,b,c,hu,hz,hJK,hJ6,hwu,hmu,hgu,hwz,hmz,hnz,
      ha,hb,hc,hup,hzp,hprior⟩ := old
  refine ⟨ht,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
      hep,hfp,hK6,hv,hqp,w,x,y,F,n,hw,hx,hy,hww,hmw,hnw,hwx,hmx,hnx,hwy,hmy,hny,
      hF,hn,hpar,hwp,hxp,hyp,u,z,J,a,b,c,hu,hz,hJK,hJ6,hwu,hmu,hgu,hwz,hmz,hnz,
      ha,hb,hc,hup,hzp,?_⟩
  intro ha0
  obtain ⟨o,O,ho,hO,hwo,hmo,hmodes,hgrowth⟩ := hprior ha0
  refine ⟨o,O,ho,hO,hwo,hmo,hmodes,?_⟩
  intro hgo
  obtain ⟨hbase,hports,hterminal,hincoming,hearlier,hsix⟩ := hgrowth hgo
  exact ⟨hbase,hports,hterminal,hincoming,hearlier,hsix,
    fourteen_thirteen_nine_ten_zero_growing_six_twelve_continuation_refine
      (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1) O b o hsix⟩

#print axioms fourteen_thirteen_nine_ten_zero_growing_six_twelve_continuation_refine
#print axioms fourteen_thirteen_nine_ten_zero_growing_six_twelve_continuation_preserves
#print axioms actual_fourteen_eighteen_genuine_zero_third_ten_zero_growing_six_twelve_continuation

end Actual196FourteenThirteenNineTenZeroGrowingSixTwelveContinuation
