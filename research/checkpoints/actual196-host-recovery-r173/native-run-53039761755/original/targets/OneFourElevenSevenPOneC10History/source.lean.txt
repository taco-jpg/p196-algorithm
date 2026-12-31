import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyHighFirstRestriction
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilySevenThreeObstruction
import P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory

/-!
C10 is the SAME Native88 terminal [10,14,6,17,9,7+n].
The accepted high-second mode and SevenThree positive-fourth obstruction
are reused. No inverse table is computed in this module.
The new fourth-eight balance selects the nongrowing source fifth fourteen,
then retains every bit of its genuine growing predecessor.
This is a source-only candidate pending its own compiler, kernel and audit gates.
-/
namespace P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneC10History

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Direct196Overflow Actual196TwoFourteenOuterDescent
open Actual196TwoFourteenOuterOneZero
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroSixthSelection
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneSixthEightHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def C10LowSix (q : Nat → Nat) : List Nat :=
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
   DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5,
   DecimalDigits.carry q 6]

def C10HighSix (q : Nat → Nat) (W : Nat) : List Nat :=
  [DecimalDigits.carry q W,DecimalDigits.carry q (W-1),
   DecimalDigits.carry q (W-2),DecimalDigits.carry q (W-3),
   DecimalDigits.carry q (W-4),DecimalDigits.carry q (W-5),
   DecimalDigits.carry q (W-6)]

private theorem image_six (q : Nat → Nat) (K W : Nat) (d : Nat → Nat)
    (room : 6≤W)
    (cols : ∀ i, i<W → nextColumns q K i=columnSum d W i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d W) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
     columnSum d W 3,columnSum d W 4,columnSum d W 5]
  rw [cols 0 (by omega),cols 1 (by omega),cols 2 (by omega),
    cols 3 (by omega),cols 4 (by omega),cols 5 (by omega)]

private theorem first_four (q : Nat → Nat) (a b c d e f : Nat)
    (word : wordPrefix q 6=[a,b,c,d,e,f]) :
    wordPrefix q 4=[a,b,c,d] := by
  exact congrArg (List.take 4) word

private theorem six_values (q : Nat → Nat) (a b c d e f : Nat)
    (word : wordPrefix q 6=[a,b,c,d,e,f]) :
    q 0=a ∧ q 1=b ∧ q 2=c ∧ q 3=d ∧ q 4=e ∧ q 5=f := by
  exact ⟨congrArg (fun xs : List Nat => xs.getD 0 0) word,
    congrArg (fun xs : List Nat => xs.getD 1 0) word,
    congrArg (fun xs : List Nat => xs.getD 2 0) word,
    congrArg (fun xs : List Nat => xs.getD 3 0) word,
    congrArg (fun xs : List Nat => xs.getD 4 0) word,
    congrArg (fun xs : List Nat => xs.getD 5 0) word⟩

private theorem reverse_at (q : Nat → Nat) (K i : Nat)
    (ad : Admissible K q) (inside : i<K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1)))=
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i inside ad.2.2.2.1).2
  have index : K-1-i=K-(i+1) := by omega
  simpa only [index,SevenColumn.carry] using h.symm

private theorem ng_four (s : List Nat)
    (h : NoOverflow [10,14,6,17] s 0 0) : s=[5,7,3,8] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨h0,hr0,hl0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have a0eq : a0=5 := by simpa using h0
  have z0eq : z0=0 := by simpa using hr0
  rw [hl0,z0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hr1,hl1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have a1eq : a1=7 := by simpa using h1
  have z1eq : z1=0 := by simpa using hr1
  rw [hl1,z1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨h2,hr2,hl2⟩ := nongrowing_inverse_unique 6 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have a2eq : a2=3 := by simpa using h2
  have z2eq : z2=0 := by simpa using hr2
  rw [hl2,z2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨h3,_hr3,_hl3⟩ := nongrowing_inverse_unique 17 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have a3eq : a3=8 := by simpa using h3
  cases tail3
  rw [hs0,hs1,hs2,hs3,a0eq,a1eq,a2eq,a3eq]

private theorem ng_fifth_scalar (V u : Nat) (_hV : V≤18) (hu : u≤1)
    (reverse : 1=(V+u)/10)
    (emission : 9=V%10+(V+u)%10) :
    (V=9 ∨ V=14) ∧ u=1 := by
  have choices : u=0 ∨ u=1 := by omega
  rcases choices with rfl | rfl <;> constructor <;> omega

private theorem ng_sixth_scalar (V u c n : Nat)
    (_hV : V≤18) (hu : u≤1) (hc : c<2) (hn : n<2)
    (reverse : 1=(V+u)/10)
    (emission : 7+n=(V+c)%10+(V+u)%10) :
    V=13+n*(1-c) := by
  have choicesC : c=0 ∨ c=1 := by omega
  have choicesN : n=0 ∨ n=1 := by omega
  rcases choicesC with rfl | rfl <;>
    rcases choicesN with rfl | rfl <;> omega

private theorem ng_six_shape (q : Nat → Nat) (K n : Nat)
    (ad : Admissible K q) (room : 6≤K) (hn : n<2)
    (mode : DecimalDigits.carry q K=0)
    (word : wordPrefix (nextColumns q K) 6=[10,14,6,17,9,7+n]) :
    ∃ c, c<2 ∧ wordPrefix q 6=[5,7,3,8,9+5*c,13+n*(1-c)] := by
  have word4 := first_four (nextColumns q K) 10 14 6 17 9 (7+n) word
  have source4 := ng_four _ (nongrowing_prefix q K 4 [10,14,6,17] ad
    (by omega) mode word4)
  have q0 := congrArg (fun xs : List Nat => xs.getD 0 0) source4
  have q1 := congrArg (fun xs : List Nat => xs.getD 1 0) source4
  have q2 := congrArg (fun xs : List Nat => xs.getD 2 0) source4
  have q3 := congrArg (fun xs : List Nat => xs.getD 3 0) source4
  change q 0=5 at q0
  change q 1=7 at q1
  change q 2=3 at q2
  change q 3=8 at q3
  obtain ⟨_e0,_e1,_e2,e3,e4,e5⟩ :=
    six_values (nextColumns q K) 10 14 6 17 9 (7+n) word
  have low3 : DecimalDigits.carry q 3=0 := by
    simp only [DecimalDigits.carry,q0,q1,q2] <;> decide
  have low4 : DecimalDigits.carry q 4=0 := by
    change (q 3+DecimalDigits.carry q 3)/10=0
    rw [q3,low3] <;> decide
  have bit4 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have image3 := folded_emission_no_overflow q K 3 (by omega) ad.2.2.2.1 mode
  have index3 : K-1-3=K-4 := by omega
  rw [e3,q3,low3,index3] at image3
  have high4 : DecimalDigits.carry q (K-4)=1 := by omega
  have reverse4 := reverse_at q K 4 ad (by omega)
  rw [high4] at reverse4
  have index4 : K-1-4=K-5 := by omega
  have image4 := folded_emission_no_overflow q K 4 (by omega) ad.2.2.2.1 mode
  rw [e4,low4,index4,Nat.add_zero] at image4
  have bit5 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  obtain ⟨fifthCases,high5⟩ := ng_fifth_scalar (q 4)
    (DecimalDigits.carry q (K-5)) (ad.2.2.1 4 (by omega)) bit5
    (by simpa only [SevenColumn.carry] using reverse4.symm) image4
  have chosen : ∃ c, c<2 ∧ q 4=9+5*c := by
    rcases fifthCases with h | h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
  obtain ⟨c,hc,q4⟩ := chosen
  have low5 : DecimalDigits.carry q 5=c := by
    change (q 4+DecimalDigits.carry q 4)/10=c
    rw [q4,low4]
    omega
  have reverse5 := reverse_at q K 5 ad (by omega)
  rw [high5] at reverse5
  have index5 : K-1-5=K-6 := by omega
  have image5 := folded_emission_no_overflow q K 5 (by omega) ad.2.2.2.1 mode
  rw [e5,low5,index5] at image5
  have bit6 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
  have q5 := ng_sixth_scalar (q 5) (DecimalDigits.carry q (K-6)) c n
    (ad.2.2.1 5 (by omega)) bit6 hc hn
    (by simpa only [SevenColumn.carry] using reverse5.symm) image5
  refine ⟨c,hc,?_⟩
  change [q 0,q 1,q 2,q 3,q 4,q 5]=_
  rw [q0,q1,q2,q3,q4,q5]

private theorem small_delay (s v : Nat) (hs : s<2) (hv : v<2) :
    SevenColumn.lowDigit (2+9*s) v≤3 := by
  have choicesS : s=0 ∨ s=1 := by omega
  have choicesV : v=0 ∨ v=1 := by omega
  rcases choicesS with rfl | rfl <;>
    rcases choicesV with rfl | rfl <;> decide

private theorem growing_six_shape (q : Nat → Nat) (K c n : Nat)
    (ad : Admissible K q) (room : 6≤K) (hc : c<2) (_hn : n<2)
    (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[5,7,3,8,9+5*c,13+n*(1-c)]) :
    c=1 ∧ ∃ a b r s v w,
      a<2 ∧ b<2 ∧ r<2 ∧ s<2 ∧ v<2 ∧ w<2 ∧
      wordPrefix q 6=[14,2+9*a,1+9*b,7+9*r,7+9*s,6+9*v] ∧
      C10LowSix q=[0,1,a,b,r,s,v] ∧
      C10HighSix q K=[1,a,b,r,s,v,w] := by
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let r := DecimalDigits.carry q (K-3)
  let s := DecimalDigits.carry q (K-4)
  let v := DecimalDigits.carry q (K-5)
  let w := DecimalDigits.carry q (K-6)
  have ha : a<2 := by have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega); omega
  have hb : b<2 := by have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-2) (by omega); omega
  have hr : r<2 := by have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega); omega
  have hs : s<2 := by have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega); omega
  have hv : v<2 := by have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega); omega
  have hw : w<2 := by have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega); omega
  have word4 := first_four (nextColumns q K) 5 7 3 8 (9+5*c) (13+n*(1-c)) word
  obtain ⟨q0,_tail4⟩ := growing_four_frame 5 7 3 8 (by decide) (by decide)
    q K ad (by omega) mode word4
  change q 0=14 at q0
  obtain ⟨_e0,e1,e2,e3,e4,e5⟩ :=
    six_values (nextColumns q K) 5 7 3 8 (9+5*c) (13+n*(1-c)) word
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0] <;> decide
  have reverse0 := reverse_at q K 0 ad (by omega)
  simp only [Nat.sub_zero] at reverse0
  change SevenColumn.carry (q 0) a=DecimalDigits.carry q K at reverse0
  rw [q0,mode] at reverse0
  have reverse1 := reverse_at q K 1 ad (by omega)
  change SevenColumn.carry (q 1) b=a at reverse1
  have reverse2 := reverse_at q K 2 ad (by omega)
  change SevenColumn.carry (q 2) r=b at reverse2
  have reverse3 := reverse_at q K 3 ad (by omega)
  change SevenColumn.carry (q 3) s=r at reverse3
  have reverse4 := reverse_at q K 4 ad (by omega)
  change SevenColumn.carry (q 4) v=s at reverse4
  have reverse5 := reverse_at q K 5 ad (by omega)
  change SevenColumn.carry (q 5) w=v at reverse5
  have delay0 := folded_delay_update q K 0 (by omega) ad.2.2.2.1
  simp only [Nat.sub_zero] at delay0
  have image1 := folded_emission_overflow q K 1 (by omega) mode
  rw [e1,low1,delay0,q0] at image1
  change 7=SevenColumn.lowDigit (q 1) 1+SevenColumn.lowDigit 14 a at image1
  obtain ⟨q1,low2'⟩ := growing_source_balance 5 2 1 (q 1) a b
    (by decide) (by decide) (by decide)
    (by have h := ad.2.2.1 1 (by omega); omega) ha hb reverse0 image1 reverse1
  have low2 : DecimalDigits.carry q 2=a := by
    change SevenColumn.carry (q 1) (DecimalDigits.carry q 1)=a
    rw [low1]
    exact low2'
  rw [q1] at reverse1
  have index1 : K-1-1=K-2 := by omega
  have delay1 := folded_delay_update q K 1 (by omega) ad.2.2.2.1
  rw [index1] at delay1
  have image2 := folded_emission_overflow q K 2 (by omega) mode
  rw [e2,low2,delay1,q1] at image2
  change 3=SevenColumn.lowDigit (q 2) a+SevenColumn.lowDigit (2+9*a) b at image2
  obtain ⟨q2,low3'⟩ := growing_source_balance 2 1 a (q 2) b r
    (by decide) (by decide) ha
    (by have h := ad.2.2.1 2 (by omega); omega) hb hr reverse1 image2 reverse2
  have low3 : DecimalDigits.carry q 3=b := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2)=b
    rw [low2]
    exact low3'
  rw [q2] at reverse2
  have index2 : K-1-2=K-3 := by omega
  have delay2 := folded_delay_update q K 2 (by omega) ad.2.2.2.1
  rw [index2] at delay2
  have image3 := folded_emission_overflow q K 3 (by omega) mode
  rw [e3,low3,delay2,q2] at image3
  change 8=SevenColumn.lowDigit (q 3) b+SevenColumn.lowDigit (1+9*b) r at image3
  obtain ⟨q3,low4'⟩ := growing_source_balance 1 7 b (q 3) r s
    (by decide) (by decide) hb
    (by have h := ad.2.2.1 3 (by omega); omega) hr hs reverse2 image3 reverse3
  have low4 : DecimalDigits.carry q 4=r := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=r
    rw [low3]
    exact low4'
  rw [q3] at reverse3
  have index3 : K-1-3=K-4 := by omega
  have delay3 := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  rw [index3] at delay3
  have image4 := folded_emission_overflow q K 4 (by omega) mode
  rw [e4,low4,delay3,q3] at image4
  change 9+5*c=SevenColumn.lowDigit (q 4) r+SevenColumn.lowDigit (7+9*r) s at image4
  have image4' : 7+(2+5*c)=
      SevenColumn.lowDigit (q 4) r+SevenColumn.lowDigit (7+9*r) s := by omega
  obtain ⟨q4,low5'⟩ := growing_source_balance 7 (2+5*c) r (q 4) s v
    (by omega) (by omega) hr
    (by have h := ad.2.2.1 4 (by omega); omega) hs hv reverse3 image4' reverse4
  have low5 : DecimalDigits.carry q 5=s := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=s
    rw [low4]
    exact low5'
  rw [q4] at reverse4
  have index4 : K-1-4=K-5 := by omega
  have delay4 := folded_delay_update q K 4 (by omega) ad.2.2.2.1
  rw [index4] at delay4
  have image5 := folded_emission_overflow q K 5 (by omega) mode
  rw [e5,low5,delay4,q4] at image5
  change 13+n*(1-c)=SevenColumn.lowDigit (q 5) s+
    SevenColumn.lowDigit (2+5*c+9*s) v at image5
  have cOne : c=1 := by
    apply Classical.byContradiction
    intro contrary
    have cZero : c=0 := by omega
    rw [cZero] at image5
    have small := small_delay s v hs hv
    have digitBound := Nat.mod_lt (q 5+s) (by decide : 0<10)
    simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,Nat.mul_one] at image5
    change 13+n=(q 5+s)%10+SevenColumn.lowDigit (2+9*s) v at image5
    omega
  have q4Fixed : q 4=7+9*s := by simpa only [cOne,Nat.reduceMul,Nat.reduceAdd] using q4
  have reverse4Fixed : SevenColumn.carry (7+9*s) v=s := by
    simpa only [cOne,Nat.reduceMul,Nat.reduceAdd] using reverse4
  have image5Fixed : 13=SevenColumn.lowDigit (q 5) s+
      SevenColumn.lowDigit (7+9*s) v := by
    simpa only [cOne,Nat.sub_self,Nat.mul_zero,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] using image5
  obtain ⟨q5,low6'⟩ := growing_source_balance 7 6 s (q 5) v w
    (by decide) (by decide) hs
    (by have h := ad.2.2.1 5 (by omega); omega) hv hw
    reverse4Fixed image5Fixed reverse5
  have low6 : DecimalDigits.carry q 6=v := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=v
    rw [low5]
    exact low6'
  refine ⟨cOne,a,b,r,s,v,w,ha,hb,hr,hs,hv,hw,?_,?_,?_⟩
  · change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [q0,q1,q2,q3,q4Fixed,q5]
  · change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,
      DecimalDigits.carry q 5,DecimalDigits.carry q 6]=_
    rw [low1,low2,low3,low4,low5,low6]
  · change [DecimalDigits.carry q K,a,b,r,s,v,w]=_
    rw [mode]

private theorem ng_selected_ports (q : Nat → Nat) (K n : Nat)
    (ad : Admissible K q) (room : 6≤K) (hn : n<2)
    (mode : DecimalDigits.carry q K=0)
    (source : wordPrefix q 6=[5,7,3,8,14,13])
    (word : wordPrefix (nextColumns q K) 6=[10,14,6,17,9,7+n]) :
    C10LowSix q=[0,0,0,0,0,1,1] ∧
      C10HighSix q K=[0,0,0,0,1,1,n] := by
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := six_values q 5 7 3 8 14 13 source
  have low1 : DecimalDigits.carry q 1=0 := by
    simp only [DecimalDigits.carry,q0] <;> decide
  have low2 : DecimalDigits.carry q 2=0 := by
    change (q 1+DecimalDigits.carry q 1)/10=0
    rw [q1,low1] <;> decide
  have low3 : DecimalDigits.carry q 3=0 := by
    change (q 2+DecimalDigits.carry q 2)/10=0
    rw [q2,low2] <;> decide
  have low4 : DecimalDigits.carry q 4=0 := by
    change (q 3+DecimalDigits.carry q 3)/10=0
    rw [q3,low3] <;> decide
  have low5 : DecimalDigits.carry q 5=1 := by
    change (q 4+DecimalDigits.carry q 4)/10=1
    rw [q4,low4] <;> decide
  have low6 : DecimalDigits.carry q 6=1 := by
    change (q 5+DecimalDigits.carry q 5)/10=1
    rw [q5,low5] <;> decide
  have out5 := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change nextColumns q K 5=7+n at out5
  have image5 := folded_emission_no_overflow q K 5 (by omega) ad.2.2.2.1 mode
  have index : K-1-5=K-6 := by omega
  rw [out5,low5,q5,index] at image5
  have bit6 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
  have high6 : DecimalDigits.carry q (K-6)=n := by omega
  have rev5 := reverse_at q K 5 ad (by omega)
  rw [q5,high6] at rev5
  have high5 : DecimalDigits.carry q (K-5)=1 := by
    simp only [SevenColumn.carry] at rev5
    omega
  have rev4 := reverse_at q K 4 ad (by omega)
  rw [q4,high5] at rev4
  have high4 : DecimalDigits.carry q (K-4)=1 := rev4.symm
  have rev3 := reverse_at q K 3 ad (by omega)
  rw [q3,high4] at rev3
  have high3 : DecimalDigits.carry q (K-3)=0 := rev3.symm
  have rev2 := reverse_at q K 2 ad (by omega)
  rw [q2,high3] at rev2
  have high2 : DecimalDigits.carry q (K-2)=0 := rev2.symm
  have rev1 := reverse_at q K 1 ad (by omega)
  rw [q1,high2] at rev1
  have high1 : DecimalDigits.carry q (K-1)=0 := rev1.symm
  constructor
  · change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,
      DecimalDigits.carry q 5,DecimalDigits.carry q 6]=_
    rw [low1,low2,low3,low4,low5,low6]
  · change [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
      DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
      DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),
      DecimalDigits.carry q (K-6)]=_
    rw [mode,high1,high2,high3,high4,high5,high6]

def C10TwoStepHistory (t W : Nat) (d : Nat → Nat) (n : Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ 6≤W ∧ n<2 ∧
  wordPrefix (columnSum d W) 6=[10,14,6,17,9,7+n] ∧ 2≤t ∧
  ∃ e K f J a b r s v w,
    PreviousColumnRow t W d e K 0 ∧ K=W ∧
    wordPrefix (columnSum e K) 6=[5,7,3,8,14,13] ∧
    C10LowSix (columnSum e K)=[0,0,0,0,0,1,1] ∧
    C10HighSix (columnSum e K) K=[0,0,0,0,1,1,n] ∧
    PreviousColumnRow (t-1) K e f J 1 ∧ J+1=K ∧ 6≤J ∧
    a<2 ∧ b<2 ∧ r<2 ∧ s<2 ∧ v<2 ∧ w<2 ∧
    wordPrefix (columnSum f J) 6=
      [14,2+9*a,1+9*b,7+9*r,7+9*s,6+9*v] ∧
    C10LowSix (columnSum f J)=[0,1,a,b,r,s,v] ∧
    C10HighSix (columnSum f J) J=[1,a,b,r,s,v,w]

theorem actual_c10_two_step_history
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,14,6,17,9,7+n]) :
    C10TwoStepHistory t W d n := by
  have ad := canonical_admissible _ _ _ can
  have room7 : 7≤W := by
    apply Classical.byContradiction
    intro small
    have width6 : W=6 := by omega
    obtain ⟨_d0,_d1,d2,d3,_d4,_d5⟩ :=
      six_values (columnSum d W) 10 14 6 17 9 (7+n) word
    have symm := ad.2.2.2.1 2 (by omega)
    have same : columnSum d W 2=columnSum d W 3 := by simpa only [width6] using symm
    omega
  have age := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,widthE,colsE⟩ := ZeroGapASecondActual.previous_columns t W d age can
  have adE := canonical_admissible _ _ _ canE
  have maxE : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have roomE : 6≤K := by omega
  have imageE := (image_six (columnSum e K) K W d (by omega) colsE).trans word
  have imageE4 := first_four (nextColumns (columnSum e K) K)
    10 14 6 17 9 (7+n) imageE
  have modeE := five_family_ten_large_second_nongrowing 14 6 17 (by decide)
    (columnSum e K) K adE (by omega) imageE4
  have equalE : K=W := by simpa only [nextWidth,modeE,if_true] using widthE
  have stepE : PreviousColumnRow t W d e K 0 := ⟨canE,widthE,colsE,modeE⟩
  obtain ⟨c,hc,sourceE⟩ := ng_six_shape (columnSum e K) K n adE roomE hn modeE imageE
  have ageE := actual_width_four_positive (t-1) K e (by omega) canE
  obtain ⟨f,J,canF,widthF,colsF⟩ :=
    ZeroGapASecondActual.previous_columns (t-1) K e ageE canE
  have adF := canonical_admissible _ _ _ canF
  have maxF : nextWidth (columnSum f J) J≤J+1 := by
    unfold nextWidth
    split <;> omega
  have roomF : 6≤J := by omega
  have imageF := (image_six (columnSum f J) J K e (by omega) colsF).trans sourceE
  have imageF4 := first_four (nextColumns (columnSum f J) J)
    5 7 3 8 (9+5*c) (13+n*(1-c)) imageF
  have modeF : DecimalDigits.carry (columnSum f J) J=1 := by
    by_cases zero : DecimalDigits.carry (columnSum f J) J=0
    · have relation := nongrowing_prefix (columnSum f J) J 4 [5,7,3,8]
        adF (by omega) zero imageF4
      obtain ⟨u,positive,sourceF⟩ := five_family_five_seven_three_nongrowing_source
        8 (by decide) _ relation
      exact False.elim (actual_five_family_two_thirteen_eleven_positive_impossible
        ((t-1)-1) J u f positive (by omega) canF sourceF)
    · have bit := DecimalDigits.carry_bounded (columnSum f J) J adF.2.2.1 J (by omega)
      omega
  have equalF : J+1=K := by
    simpa only [nextWidth,modeF,Nat.one_ne_zero,if_false] using widthF
  have stepF : PreviousColumnRow (t-1) K e f J 1 := ⟨canF,widthF,colsF,modeF⟩
  obtain ⟨cOne,a,b,r,s,v,w,ha,hb,hr,hs,hv,hw,sourceF,lowF,highF⟩ :=
    growing_six_shape (columnSum f J) J c n adF roomF hc hn modeF imageF
  have fixedE : wordPrefix (columnSum e K) 6=[5,7,3,8,14,13] := by
    simpa only [cOne,Nat.sub_self,Nat.mul_zero,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd]
      using sourceE
  obtain ⟨lowE,highE⟩ := ng_selected_ports (columnSum e K) K n adE roomE hn modeE fixedE imageE
  exact ⟨can,room,hn,word,by omega,e,K,f,J,a,b,r,s,v,w,
    stepE,equalE,fixedE,lowE,highE,stepF,equalF,roomF,
    ha,hb,hr,hs,hv,hw,sourceF,lowF,highF⟩

#print axioms actual_c10_two_step_history

def C10RefinedPoneEarlierChain (t W : Nat) (d : Nat → Nat) (n : Nat) : Prop :=
  PoneEarlierChain t W d n ∧
  ∃ a A b B c C,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[2,13,3,9,16,14+2*n] ∧
    DecimalDigits.carry (columnSum a A) 5=1 ∧
    DecimalDigits.carry (columnSum a A) (A-5)=1 ∧
    DecimalDigits.carry (columnSum a A) (A-6)=1 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[1,6,11,14,7,17+n] ∧
    DecimalDigits.carry (columnSum b B) 5=0 ∧
    DecimalDigits.carry (columnSum b B) (B-5)=1 ∧
    DecimalDigits.carry (columnSum b B) (B-6)=0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 1 ∧ C+1=B ∧
    ∃ u v, u<2 ∧ v<2 ∧
      wordPrefix (columnSum c C) 6=[10,5+9*u,6+9*v,17,9,7+n] ∧
      DecimalDigits.carry (columnSum c C) 5=1 ∧
      DecimalDigits.carry (columnSum c C) (C-5)=0 ∧
      (u=1 → v=0 → C10TwoStepHistory (((t-1)-1)-1) C c n)

theorem refine_pone_earlier_c10
    (t W : Nat) (d : Nat → Nat) (n : Nat)
    (room : 7≤W) (history : PoneEarlierChain t W d n) :
    C10RefinedPoneEarlierChain t W d n := by
  have originalHistory := history
  obtain ⟨_can,hn,_word,_upper,a,A,b,B,c,C,
    stepA,widthA,wordA,lowA5,highA5,highA6,
    stepB,widthB,wordB,lowB5,highB5,highB6,
    stepC,widthC,u,v,hu,hv,wordC,lowC5,highC5⟩ := history
  have refined : u=1 → v=0 → C10TwoStepHistory (((t-1)-1)-1) C c n := by
    intro uOne vZero
    have fixed : wordPrefix (columnSum c C) 6=[10,14,6,17,9,7+n] := by
      simpa only [uOne,vZero,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd]
        using wordC
    exact actual_c10_two_step_history (((t-1)-1)-1) C n c
      (by omega) hn stepC.1 fixed
  exact ⟨originalHistory,a,A,b,B,c,C,stepA,widthA,wordA,lowA5,highA5,highA6,
    stepB,widthB,wordB,lowB5,highB5,highB6,
    stepC,widthC,u,v,hu,hv,wordC,lowC5,highC5,refined⟩

#print axioms refine_pone_earlier_c10

def C10SelectedSixthEightHistory
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat) : Prop :=
  PoneSelectedSixthEightHistory t W d e K mode ∧
  ∃ p n, p<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[10,3+9*p,17,9,7] ∧
    LowFive (columnSum e K)=[0,1,p,1,1,0] ∧
    HighFive (columnSum e K) K=[1,p,1,0,0,n] ∧
    (K=9 → 0=1 ∧ n=1) ∧ (K=10 → n=0) ∧
    ∃ h J, EarlierIncomingHistory (t-1) K e h J 0 p 0 ∧
      Canonical (orbit 196 (t-2)) h J ∧ 3≤t ∧
      columnSum e K 5=1+9*n ∧
      (p=0 → n=1 ∧ columnSum h J 5=5 ∧
        DecimalDigits.carry (columnSum h J) (J-6)=0) ∧
      (p=1 → C10RefinedPoneEarlierChain (t-2) J h n)

def ActualC10SelectedSixthEightHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  ActualPoneSelectedSixthEightHistory t W d ∧
    ∃ e K, C10SelectedSixthEightHistory t W d e K 1

theorem c10_selected_forget
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat)
    (history : C10SelectedSixthEightHistory t W d e K mode) :
    PoneSelectedSixthEightHistory t W d e K mode := by
  exact history.1

#print axioms c10_selected_forget

theorem refine_supplied_c10
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat)
    (history : PoneSelectedSixthEightHistory t W d e K mode) :
    C10SelectedSixthEightHistory t W d e K mode := by
  obtain ⟨p,n,hp,hn,wordE,lowE,highE,ninth,tenth,
    h,J,earlier,canH,age,sourceSixth,pZero,pOne⟩ := history.2
  have continuation : p=1 → C10RefinedPoneEarlierChain (t-2) J h n := by
    intro one
    have roomH : 9≤J := earlier.2.2.2.1
    exact refine_pone_earlier_c10 (t-2) J h n (by omega) (pOne one)
  exact ⟨history,p,n,hp,hn,wordE,lowE,highE,ninth,tenth,
    h,J,earlier,canH,age,sourceSixth,pZero,continuation⟩

#print axioms refine_supplied_c10

theorem actual_sixth_eight_c10_history
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,11,7,17])
    (sixth : columnSum d W 5=8) :
    ActualC10SelectedSixthEightHistory t W d := by
  have original := actual_sixth_eight_pone_history t W d room can word sixth
  obtain ⟨e,K,history⟩ := original.2
  exact ⟨original,e,K,refine_supplied_c10 t W d e K 1 history⟩

#print axioms actual_sixth_eight_c10_history
end P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneC10History
