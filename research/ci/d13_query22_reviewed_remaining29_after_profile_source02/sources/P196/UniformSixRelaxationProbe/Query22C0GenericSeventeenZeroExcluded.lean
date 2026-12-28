import P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix
import P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroExcluded

/-! The M17 fifteenth-zero obstruction without a selected row-twelve mode.
The numerical blocks are extracted exactly from the existing zero-arm
proofs. Only the retained ancestor changes to the minimal same-array
SeventeenBaseProfile; the existing public late-window contradiction is
applied directly. The physical caller removes only L(12,10)=0. -/
namespace UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0LowModeResidueProfile
open Query22C0LowModeSeventeenZeroSuccessor Query22C0TwelveDepthTwelve
open Query22C0SeventeenZeroPhysical Query22C0SeventeenZeroNineRefinement
open Query22C0SurvivorSeamIntersection Query22C0OneOneSeamProjection
open Query22C0GenericSeventeenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem decimal_band (n q : Nat) (eqn : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eqn] at split
  have rem : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem remainder_one (n : Nat) (lower : 10≤n) (upper : n≤19) :
    n%10+10=n := by
  have quotient : n/10=1 := by omega
  have split := Nat.mod_add_div n 10
  rw [quotient] at split
  omega

private theorem small_high (a b h : Nat) (small : a≤8) (bit : b≤1)
    (eqn : h=(a+b)/10) : h=0 := by
  have band := decimal_band (a+b) h eqn
  omega

private theorem large_high (a b h : Nat) (lower : 10≤a) (upper : a≤18)
    (bit : b≤1) (eqn : h=(a+b)/10) : h=1 := by
  have band := decimal_band (a+b) h eqn
  omega

private theorem next_seventeen_range (j q v : Nat) (bit : j≤1)
    (step : v=(17+j)%10+(q+1)%10) : 7≤v ∧ v≤17 := by
  have first := remainder_one (17+j) (by omega) (by omega)
  have second : (q+1)%10<10 := Nat.mod_lt _ (by decide)
  constructor <;> omega

private theorem zero_fifteenth_split (v t w u e y h : Nat)
    (lower : 7≤v) (small : v+t≤9) (bite : e≤1)
    (step15 : w=(v+t)%10+(v+1)%10)
    (low16 : u=(w+e)/10)
    (step16 : y=(12+u)%10+(w+1)%10)
    (small17 : y+h≤9) :
    (v=7 ∧ t=0 ∧ w=15 ∧ u=1 ∧ y=9 ∧ h=0) ∨
      (v=9 ∧ t=0 ∧ w=9 ∧ u=e ∧ y=2+e) := by
  by_cases nine : v=9
  · have tzero : t=0 := by omega
    have wnine : w=9 := by simpa only [nine,tzero] using step15
    have band := decimal_band (w+e) u low16
    have same : u=e := by omega
    have first : (12+u)%10=2+e := by omega
    have ynext : y=2+e := by
      simpa only [first,wnine,Nat.add_zero] using step16
    exact Or.inr ⟨nine,tzero,wnine,same,ynext⟩
  · have upper : v≤8 := by omega
    have first : (v+t)%10=v+t := Nat.mod_eq_of_lt (by omega)
    have second : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    have wform : w=2*v+t+1 := by rw [first,second] at step15; omega
    have wlower : 15≤w := by omega
    have wupper : w≤18 := by omega
    have band := decimal_band (w+e) u low16
    have uone : u=1 := by omega
    have rem := remainder_one (w+1) (by omega) (by omega)
    have first16 : (12+u)%10=3 := by simpa only [uone]
    have yform : y+6=w := by rw [first16] at step16; omega
    exact Or.inl ⟨by omega,by omega,by omega,uone,by omega,by omega⟩

private theorem seven_outer (j q : Nat) (bit : j≤1) (bound : q≤18)
    (step : 7=(17+j)%10+(q+1)%10) : j=0 ∧ q=9 := by
  have first := remainder_one (17+j) (by omega) (by omega)
  have last : (q+1)%10<10 := Nat.mod_lt _ (by decide)
  constructor <;> omega

private theorem nine_outer (j q : Nat) (bit : j≤1) (bound : q≤18)
    (step : 9=(17+j)%10+(q+1)%10) : UnitResidue j q := by
  have first := remainder_one (17+j) (by omega) (by omega)
  unfold UnitResidue
  by_cases zero : j=0
  · exact Or.inl ⟨zero,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem nine_to_eighteen (g d q j k : Nat) (bit : g≤1)
    (low18 : d=(9+g)/10) (step18 : q=d%10+9)
    (small19 : q+j≤9) (step19 : k=(q+j)%10+q%10) :
    g=0 ∧ d=0 ∧ q=9 ∧ j=0 ∧ k=18 := by
  have band := decimal_band (9+g) d low18
  have dbit : d≤1 := by omega
  have drem : d%10=d := Nat.mod_eq_of_lt (by omega)
  have dzero : d=0 := by rw [drem] at step18; omega
  have gzero : g=0 := by omega
  have qnine : q=9 := by simpa only [dzero] using step18
  have jzero : j=0 := by omega
  have keighteen : k=18 := by simpa only [qnine,jzero] using step19
  exact ⟨gzero,dzero,qnine,jzero,keighteen⟩

private theorem next_from_small (e h z : Nat) (bite : e≤1) (bith : h≤1)
    (step : z=(2+e+h)%10+(2+e+1)%10) :
    z=5+2*e+h ∧ z≤8 := by
  have first : (2+e+h)%10=2+e+h := Nat.mod_eq_of_lt (by omega)
  have second : (2+e+1)%10=2+e+1 := Nat.mod_eq_of_lt (by omega)
  rw [first,second] at step
  constructor <;> omega

private theorem small_to_double (z g d q j k : Nat)
    (small : z≤8) (bit : g≤1) (low18 : d=(z+g)/10)
    (step18 : q=d%10+z%10) (small19 : q+j≤9)
    (step19 : k=(q+j)%10+q%10) :
    d=0 ∧ q=z ∧ k=2*z+j := by
  have band := decimal_band (z+g) d low18
  have dzero : d=0 := by omega
  have remz : z%10=z := Nat.mod_eq_of_lt (by omega)
  have same : q=z := by simpa only [dzero,remz,Nat.zero_mod,Nat.zero_add] using step18
  have first : (q+j)%10=q+j := Nat.mod_eq_of_lt (by omega)
  have second : q%10=q := Nat.mod_eq_of_lt (by omega)
  rw [first,second] at step19
  exact ⟨dzero,same,by omega⟩

private theorem row_twenty_lower (e h z j k b p t a : Nat)
    (bite : e≤1) (bith : h≤1) (bitj : j≤1) (bitb : b≤1) (bitt : t≤1)
    (zform : z=5+2*e+h) (kform : k=2*z+j)
    (low20 : p=(k+t)/10)
    (step20 : a=(10+b+p)%10+(k+1)%10) (lower21 : 9≤a) :
    e=1 ∧ h=1 ∧ z=8 ∧ k=16+j ∧ p=1 ∧ a=8+j+b ∧ 1≤j+b := by
  have klower : 10≤k := by omega
  have kupper : k≤17 := by omega
  have band := decimal_band (k+t) p low20
  have pone : p=1 := by omega
  have first := remainder_one (10+b+p) (by omega) (by omega)
  have second := remainder_one (k+1) (by omega) (by omega)
  have balance : a+8=k+b := by omega
  have final_lower : 16≤k := by omega
  exact ⟨by omega,by omega,by omega,by omega,pone,by omega,by omega⟩

private theorem one_zero_seam {A L H : Nat → Nat → Nat}
    (low : SeventeenBaseProfile A L H) (zero : L 18 8=0) :
    ShiftedOneZeroCases A L ∧ H 17 9=1 ∧ H 18 9=0 := by
  rcases low.seam.2.2 with branch | branch | branch
  · have first : L 18 7=0 := branch.1
    have one := low.first_bit
    omega
  · exact branch.2.2
  · have one : L 18 8=1 := branch.2.1
    omega

private theorem ten_seam_ports {A L : Nat → Nat → Nat}
    (cases : ShiftedOneZeroCases A L) (ten : A 17 9=10) :
    L 17 9=0 ∧ A 18 9=0 ∧ A 19 8=5 := by
  rcases cases with branch | branch | branch
  · exact branch.2
  · have eleven : A 17 9=11 := branch.1
    omega
  · have eleven : A 17 9=11 := branch.1
    omega

private theorem five_seam_ports {A L H : Nat → Nat → Nat}
    (low : SeventeenBaseProfile A L H) (five : A 19 8=5) :
    L 19 8=0 ∧ A 21 7=1 ∧ L 21 7=1 := by
  rcases low.seam.2.1 with branch | branch | branch
  · exact ⟨branch.2.1,branch.2.2.1,branch.2.2.2.1⟩
  · have seven : A 19 8=7 := branch.1
    omega
  · have eight : A 19 8=8 := branch.1
    omega

private theorem seventeen_zero_anchors {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : SeventeenBaseProfile A L H)
    (seventeen : A 14 11=17) (zero : L 15 10=0) :
    SeventeenZeroAnchors A L H := by
  have low := original
  have ports := low.original.original.later.intersection.ports
  have second := low.second_bit
  have coefficient1510 : A 15 10=16 := by
    have step := ports.step14
    rw [seventeen,low.first_bit] at step
    omega
  have coefficient1610 : A 16 10=12 := by
    simpa only [coefficient1510,zero] using ports.step15
  have inlet169 : L 16 9=1 := by
    have bit : L 16 10≤1 := (r.bounds 16 (by decide) 10).2.1
    have band := decimal_band (A 16 10+L 16 10) (L 16 9) ports.low169
    rw [coefficient1610] at band
    omega
  have row4 : A 17 9=2+4*L 18 7+L 16 9+(A 16 10+1)%10 :=
    low.seam.1.1.2.2.1
  have coefficient179 : A 17 9=10 := by
    simpa only [low.first_bit,inlet169,coefficient1610] using row4
  obtain ⟨cases,high179,high189⟩ := one_zero_seam low second
  obtain ⟨inlet179,coefficient189,coefficient198⟩ :=
    ten_seam_ports cases coefficient179
  obtain ⟨inlet198,coefficient217,inlet217⟩ := five_seam_ports low coefficient198
  have high14 : H 14 11=(A 14 11+H 14 10)/10 := extra.high11 14 (by decide)
  have high1411 : H 14 11=1 := by
    simpa only [seventeen,ports.high1410] using high14
  have high15 : H 15 10=(A 15 10+H 15 9)/10 :=
    r.high 15 (by decide) 10 (by decide) (by decide)
  have high1510 : H 15 10=1 := by
    simpa only [coefficient1510,ports.high159] using high15
  have high16 : H 16 10=(A 16 10+H 16 9)/10 :=
    r.high 16 (by decide) 10 (by decide) (by decide)
  have high1610 : H 16 10=1 :=
    large_high (A 16 10) (H 16 9) (H 16 10) (by omega)
      (r.bounds 16 (by decide) 10).1 (r.bounds 16 (by decide) 9).2.2 high16
  have high19 : H 19 8=(A 19 8+H 19 7)/10 :=
    r.high 19 (by decide) 8 (by decide) (by decide)
  have high198 : H 19 8=0 :=
    small_high (A 19 8) (H 19 7) (H 19 8) (by omega)
      (r.bounds 19 (by decide) 7).2.2 high19
  have odd19 : A 20 8=(A 19 8+L 19 8)%10+(A 19 8+H 19 7)%10 :=
    r.odd 19 (by decide) (by decide) 8 (by decide) (by decide)
  have bit197 : H 19 7≤1 := (r.bounds 19 (by decide) 7).2.2
  have second19 : (A 19 8+H 19 7)%10=A 19 8+H 19 7 :=
    Nat.mod_eq_of_lt (by omega)
  have coefficient208 : A 20 8=10+H 19 7 := by
    rw [second19,coefficient198,inlet198] at odd19
    omega
  have high20 : H 20 8=(A 20 8+H 20 7)/10 :=
    r.high 20 (by decide) 8 (by decide) (by decide)
  have high208 : H 20 8=1 :=
    large_high (A 20 8) (H 20 7) (H 20 8) (by omega)
      (r.bounds 20 (by decide) 8).1 (r.bounds 20 (by decide) 7).2.2 high20
  exact ⟨second,coefficient1510,coefficient1610,inlet169,coefficient179,
    inlet179,coefficient189,high179,high189,coefficient198,inlet198,
    coefficient217,inlet217,high1411,high1510,high1610,high198,coefficient208,high208⟩

private structure GenericZeroProfile (A L H : Nat → Nat → Nat) : Prop where
  original : SeventeenBaseProfile A L H
  selected : A 14 11=17
  fifteenth_zero : L 15 10=0
  anchors : SeventeenZeroAnchors A L H
  branches : SevenSuccessorPorts A L ∨ NineSuccessorPorts A L H

private theorem zero_successor_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : SeventeenBaseProfile A L H)
    (seventeen : A 14 11=17) (zero : L 15 10=0) :
    GenericZeroProfile A L H := by
  have anchors := seventeen_zero_anchors r extra original seventeen zero
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  have outer : A 15 11=(17+L 14 11)%10+(A 14 12+1)%10 := by
    simpa only [seventeen,anchors.high1411] using even14
  have range := next_seventeen_range (L 14 11) (A 14 12) (A 15 11)
    (r.bounds 14 (by decide) 11).2.1 outer
  have low15 : L 15 10=(A 15 11+L 15 11)/10 := extra.low10 15 (by decide)
  have small15 : A 15 11+L 15 11≤9 := by
    have band := decimal_band (A 15 11+L 15 11) (L 15 10) low15
    rw [zero] at band
    omega
  have odd15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+H 15 10)%10 :=
    extra.odd11 15 (by decide) (by decide)
  have step15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+1)%10 := by
    simpa only [anchors.high1510] using odd15
  have low16 : L 16 10=(A 16 11+L 16 11)/10 := extra.low10 16 (by decide)
  have even16 : A 17 10=(A 16 10+L 16 10)%10+(A 16 11+H 16 10)%10 :=
    r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
  have step16 : A 17 10=(12+L 16 10)%10+(A 16 11+1)%10 := by
    simpa only [anchors.coefficient1610,anchors.high1610] using even16
  have low17 : L 17 9=(A 17 10+L 17 10)/10 :=
    r.low 17 (by decide) 9 (by decide) (by decide)
  have small17 : A 17 10+L 17 10≤9 := by
    have band := decimal_band (A 17 10+L 17 10) (L 17 9) low17
    rw [anchors.inlet179] at band
    omega
  have split := zero_fifteenth_split (A 15 11) (L 15 11) (A 16 11)
    (L 16 10) (L 16 11) (A 17 10) (L 17 10) range.1 small15
    (r.bounds 16 (by decide) 11).2.1 step15 low16 step16 small17
  have odd17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+H 17 9)%10 :=
    r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
  have step17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+1)%10 := by
    simpa only [anchors.high179] using odd17
  have low18 : L 18 9=(A 18 10+L 18 10)/10 :=
    r.low 18 (by decide) 9 (by decide) (by decide)
  have even18 : A 19 9=(A 18 9+L 18 9)%10+(A 18 10+H 18 9)%10 :=
    r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
  have step18 : A 19 9=(L 18 9)%10+(A 18 10)%10 := by
    simpa only [anchors.coefficient189,anchors.high189,Nat.zero_add,Nat.add_zero]
      using even18
  have low19 : L 19 8=(A 19 9+L 19 9)/10 :=
    r.low 19 (by decide) 8 (by decide) (by decide)
  have small19 : A 19 9+L 19 9≤9 := by
    have band := decimal_band (A 19 9+L 19 9) (L 19 8) low19
    rw [anchors.inlet198] at band
    omega
  have odd19 : A 20 9=(A 19 9+L 19 9)%10+(A 19 9+H 19 8)%10 :=
    r.odd 19 (by decide) (by decide) 9 (by decide) (by decide)
  have step19 : A 20 9=(A 19 9+L 19 9)%10+(A 19 9)%10 := by
    simpa only [anchors.high198,Nat.add_zero] using odd19
  refine ⟨original,seventeen,zero,anchors,?_⟩
  rcases split with seven | nine
  · obtain ⟨vseven,tzero,wfifteen,uone,ynine,hzero⟩ := seven
    have znine : A 18 10=9 := by simpa only [ynine,hzero] using step17
    have low18nine : L 18 9=(9+L 18 10)/10 := by
      simpa only [znine] using low18
    have step18nine : A 19 9=(L 18 9)%10+9 := by
      simpa only [znine] using step18
    obtain ⟨gzero,dzero,qnine,jzero,keighteen⟩ :=
      nine_to_eighteen (L 18 10) (L 18 9) (A 19 9) (L 19 9) (A 20 9)
        (r.bounds 18 (by decide) 10).2.1 low18nine step18nine small19 step19
    have outer7 : 7=(17+L 14 11)%10+(A 14 12+1)%10 := by
      simpa only [vseven] using outer
    obtain ⟨outerzero,outernine⟩ := seven_outer (L 14 11) (A 14 12)
      (r.bounds 14 (by decide) 11).2.1 (r.bounds 14 (by decide) 12).1 outer7
    exact Or.inl ⟨vseven,tzero,wfifteen,uone,ynine,hzero,znine,gzero,
      dzero,qnine,jzero,keighteen,outerzero,outernine⟩
  · obtain ⟨vnine,tzero,wnine,uequal,yform⟩ := nine
    have step17small : A 18 10=(2+L 16 11+L 17 10)%10+(2+L 16 11+1)%10 := by
      simpa only [yform] using step17
    obtain ⟨zform,zsmall⟩ := next_from_small (L 16 11) (L 17 10) (A 18 10)
      (r.bounds 16 (by decide) 11).2.1 (r.bounds 17 (by decide) 10).2.1 step17small
    obtain ⟨dzero,qequals,kform⟩ :=
      small_to_double (A 18 10) (L 18 10) (L 18 9) (A 19 9) (L 19 9) (A 20 9)
        zsmall (r.bounds 18 (by decide) 10).2.1 low18 step18 small19 step19
    have low20 : L 20 8=(A 20 9+L 20 9)/10 :=
      r.low 20 (by decide) 8 (by decide) (by decide)
    have even20 : A 21 8=(A 20 8+L 20 8)%10+(A 20 9+H 20 8)%10 :=
      r.even 20 (by decide) (by decide) 8 (by decide) (by decide)
    have step20 : A 21 8=(10+H 19 7+L 20 8)%10+(A 20 9+1)%10 := by
      simpa only [anchors.coefficient208,anchors.high208] using even20
    have low21 : L 21 7=(A 21 8+L 21 8)/10 :=
      r.low 21 (by decide) 7 (by decide) (by decide)
    have lower21 : 9≤A 21 8 := by
      have bit : L 21 8≤1 := (r.bounds 21 (by decide) 8).2.1
      have band := decimal_band (A 21 8+L 21 8) (L 21 7) low21
      rw [anchors.inlet217] at band
      omega
    obtain ⟨eone,hone,zeight,kexact,pone,aexact,correlated⟩ :=
      row_twenty_lower (L 16 11) (L 17 10) (A 18 10) (L 19 9) (A 20 9)
        (H 19 7) (L 20 8) (L 20 9) (A 21 8)
        (r.bounds 16 (by decide) 11).2.1 (r.bounds 17 (by decide) 10).2.1
        (r.bounds 19 (by decide) 9).2.1 (r.bounds 19 (by decide) 7).2.2
        (r.bounds 20 (by decide) 9).2.1 zform kform low20 step20 lower21
    have uone : L 16 10=1 := by omega
    have ythree : A 17 10=3 := by omega
    have qeight : A 19 9=8 := qequals.trans zeight
    have outer9 : 9=(17+L 14 11)%10+(A 14 12+1)%10 := by
      simpa only [vnine] using outer
    have pairs := nine_outer (L 14 11) (A 14 12)
      (r.bounds 14 (by decide) 11).2.1 (r.bounds 14 (by decide) 12).1 outer9
    exact Or.inr ⟨vnine,tzero,wnine,eone,uone,ythree,hone,zeight,dzero,
      qeight,kexact,pone,aexact,correlated,pairs⟩

private theorem seven_depth_twelve_ports {A L H : Nat → Nat → Nat}
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (p : GenericZeroProfile A L H)
    (seven : SevenSuccessorPorts A L) : SevenDepthTwelvePorts A L H := by
  have c1412 := seven.coefficient1412
  have low14 : L 14 11=(A 14 12+L 14 12)/10 := twelfth.low10 14 (by decide)
  rw [seven.inlet1411,c1412] at low14
  have l1412 : L 14 12=0 := by omega
  have high14 : H 14 12=(A 14 12+H 14 11)/10 := twelfth.high11 14 (by decide)
  have h1412 : H 14 12=1 := by
    simpa only [c1412,p.anchors.high1411] using high14
  have even14 : A 15 12=(A 14 12+L 14 12)%10+(A 14 13+H 14 12)%10 :=
    twelfth.even11 14 (by decide) (by decide)
  have row14 : A 15 12=9+(A 14 13+1)%10 := by
    simpa only [c1412,l1412,h1412] using even14
  have low15 : L 15 11=(A 15 12+L 15 12)/10 := twelfth.low10 15 (by decide)
  rw [seven.inlet1511] at low15
  have c1512 : A 15 12=9 := by omega
  have l1512 : L 15 12=0 := by omega
  have high1511 : H 15 11=(A 15 11+H 15 10)/10 := extra.high11 15 (by decide)
  have h1511 : H 15 11=0 := by
    simpa only [seven.coefficient1511,p.anchors.high1510] using high1511
  have high15 : H 15 12=(A 15 12+H 15 11)/10 := twelfth.high11 15 (by decide)
  have h1512 : H 15 12=0 := by simpa only [c1512,h1511] using high15
  exact ⟨c1412,c1512,l1412,l1512,h1412,h1512⟩

private theorem nine_depth_twelve_ports {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (p : GenericZeroProfile A L H)
    (nine : NineSuccessorPorts A L H) : NineDepthTwelvePorts A L H := by
  have ten_mod_zero : (9+1)%10=0 := by decide
  have high16 : H 16 11=(A 16 11+H 16 10)/10 := extra.high11 16 (by decide)
  have h1611 : H 16 11=1 := by
    simpa only [nine.coefficient1611,p.anchors.high1610] using high16
  have even16 : A 17 11=(A 16 11+L 16 11)%10+(A 16 12+H 16 11)%10 :=
    extra.even11 16 (by decide) (by decide)
  have row16 : A 17 11=(A 16 12+1)%10 := by
    simpa only [nine.coefficient1611,nine.inlet1611,h1611,ten_mod_zero,Nat.zero_add] using even16
  have low17 : L 17 10=(A 17 11+L 17 11)/10 := extra.low10 17 (by decide)
  rw [nine.inlet1710] at low17
  have bit1711 := (r.bounds 17 (by decide) 11).2.1
  have c1711 : A 17 11=9 := by omega
  have l1711 : L 17 11=1 := by omega
  have low1611 : L 16 11=(A 16 12+L 16 12)/10 := twelfth.low10 16 (by decide)
  rw [nine.inlet1611] at low1611
  have bound1612 := (r.bounds 16 (by decide) 12).1
  have bit1612 := (r.bounds 16 (by decide) 12).2.1
  have c1612 : A 16 12=18 := by omega
  have high1710 : H 17 10=(A 17 10+H 17 9)/10 :=
    r.high 17 (by decide) 10 (by decide) (by decide)
  have h1710 : H 17 10=0 := by
    simpa only [nine.coefficient1710,p.anchors.high179] using high1710
  have high17 : H 17 11=(A 17 11+H 17 10)/10 := extra.high11 17 (by decide)
  have h1711 : H 17 11=0 := by simpa only [c1711,h1710] using high17
  have odd17 : A 18 11=(A 17 11+L 17 11)%10+(A 17 11+H 17 10)%10 :=
    extra.odd11 17 (by decide) (by decide)
  have c1811 : A 18 11=9 := by simpa only [c1711,l1711,h1710] using odd17
  have high1810 : H 18 10=(A 18 10+H 18 9)/10 :=
    r.high 18 (by decide) 10 (by decide) (by decide)
  have h1810 : H 18 10=0 := by
    simpa only [nine.coefficient1810,p.anchors.high189] using high1810
  have high18 : H 18 11=(A 18 11+H 18 10)/10 := extra.high11 18 (by decide)
  have h1811 : H 18 11=0 := by simpa only [c1811,h1810] using high18
  have low18 : L 18 10=(A 18 11+L 18 11)/10 := extra.low10 18 (by decide)
  rw [c1811] at low18
  have bit1811 := (r.bounds 18 (by decide) 11).2.1
  have l1811 : L 18 11=L 18 10 := by omega
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have bit1910 := (r.bounds 19 (by decide) 10).2.1
  have even18 : A 19 10=(A 18 10+L 18 10)%10+(A 18 11+H 18 10)%10 :=
    r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
  rw [nine.coefficient1810,c1811,h1810] at even18
  have c1910 : A 19 10=17+L 18 10 := by omega
  have low19 : L 19 9=(A 19 10+L 19 10)/10 :=
    r.low 19 (by decide) 9 (by decide) (by decide)
  have l199 : L 19 9=1 := by omega
  have c209 : A 20 9=17 := by simpa only [l199] using nine.coefficient209
  have c218 : A 21 8=9+H 19 7 := by simpa only [l199] using nine.coefficient218
  have high199 : H 19 9=(A 19 9+H 19 8)/10 :=
    r.high 19 (by decide) 9 (by decide) (by decide)
  have h199 : H 19 9=0 := by
    simpa only [nine.coefficient199,p.anchors.high198] using high199
  have high1910 : H 19 10=(A 19 10+H 19 9)/10 :=
    r.high 19 (by decide) 10 (by decide) (by decide)
  have h1910 : H 19 10=1 := by omega
  have odd19 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+H 19 9)%10 :=
    r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
  rw [c1910,h199] at odd19
  have c2010 : A 20 10=14+2*L 18 10+L 19 10 := by omega
  have bit2010 := (r.bounds 20 (by decide) 10).2.1
  have low20 : L 20 9=(A 20 10+L 20 10)/10 :=
    r.low 20 (by decide) 9 (by decide) (by decide)
  have l209 : L 20 9=1 := by omega
  have high209 : H 20 9=(A 20 9+H 20 8)/10 :=
    r.high 20 (by decide) 9 (by decide) (by decide)
  have h209 : H 20 9=1 := by simpa only [c209,p.anchors.high208] using high209
  have even20 : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
    r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
  rw [c209,l209,c2010,h209] at even20
  have c219 : A 21 9=13+2*L 18 10+L 19 10 := by omega
  have bit219 := (r.bounds 21 (by decide) 9).2.1
  have low21 : L 21 8=(A 21 9+L 21 9)/10 :=
    r.low 21 (by decide) 8 (by decide) (by decide)
  have l218 : L 21 8=1 := by omega
  exact ⟨c1612,h1611,c1711,l1711,h1710,h1711,c1811,l1811,h1810,h1811,
    c1910,l199,h199,h1910,c209,c2010,l209,h209,c218,c219,l218⟩

/-- The array-level obstruction keeps its one physical boundary premise
explicit. It does not assume or construct a low-specific ancestor. -/
theorem seventeen_zero_excluded_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (original : SeventeenBaseProfile A L H) (zero : L 15 10=0)
    (no_seed : ¬(A 14 12=9 ∧ A 15 12=9 ∧ L 14 12=0 ∧
      L 15 12=0 ∧ H 14 12=1 ∧ H 15 12=0)) : False := by
  have p := zero_successor_core r extra original original.selected zero
  rcases p.branches with seven | nine
  · have ports := seven_depth_twelve_ports extra twelfth p seven
    exact no_seed ⟨ports.coefficient1412,ports.coefficient1512,
      ports.inlet1412,ports.inlet1512,ports.high1412,ports.high1512⟩
  · have ports := nine_depth_twelve_ports r extra twelfth p nine
    exact Query22C0SeventeenZeroExcluded.nine_arm_contradiction
      r third p.anchors ports

/-- The original physical caller removes only its selected low-mode premise. -/
theorem first228_seventeen_zero_excluded
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (seventeen : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+14) (c-11))=17)
    (fifteenth : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+15) (c-10))=0) :
    False := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have extra : Query22ShiftedTenthBoundary.Boundary A L H :=
    Query22ShiftedTenthBoundary.fields_eleventh_boundary
      E laws rotation t c (Nat.le_refl _) hc heven
      (by intro u hu hv; have bound := ho u hu hv; omega)
  have twelfth : TwelfthBoundary A L H := fields_twelfth_boundary
    E laws rotation t c (Nat.le_refl _) hc heven ho
  have profiles := observed_one_one_profile r extra values inlets
  have third : Query22ThirdLapPartialProfile.PartialProfile A L :=
    Query22ThirdLapPartialProfile.third_lap_partial_profile r.base values inlets
  have no_seed : ¬(A 14 12=9 ∧ A 15 12=9 ∧ L 14 12=0 ∧
      L 15 12=0 ∧ H 14 12=1 ∧ H 15 12=0) := by
    intro seed
    rcases seed with ⟨a0,a1,l0,l1,h0,h1⟩
    have margin : origin (t+14)+1≤c-12 := by
      have bound := ho (t+14) (by omega) (by omega)
      omega
    apply Query22C0TwelvePhysicalExcluded.first228_no_normalized_nine_pair
      Q hQ rotation (t+14) (c-12) (by omega) margin (by omega)
    · exact a0
    · simpa only [A,Nat.add_assoc] using a1
    · exact l0
    · simpa only [L,Nat.add_assoc] using l1
    · exact h0
    · simpa only [H,Nat.add_assoc] using h1
  rcases profiles.2.original.branches with nine | seven
  · have base := seventeen_base_core r nine profiles.2.original.seam one seventeen
    exact seventeen_zero_excluded_core r extra twelfth third base fifteenth no_seed
  · have first_zero : L 18 7=0 := seven.later.original.2.2.2.2.2.1
    have first_one : L 18 7=1 := one
    omega

/-- The actual fifteenth inlet is selected by the generic zero-arm obstruction. -/
theorem first228_seventeen_fifteenth_one
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (seventeen : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+14) (c-11))=17) :
    normalizeInlet rotation (Fields.inlet (edge228 Q) (t+15) (c-10))=1 := by
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    (edge228 Q) laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have bit := (r.bounds 15 (by decide) 10).2.1
  by_cases zero :
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+15) (c-10))=0
  · exact False.elim (first228_seventeen_zero_excluded Q hQ rotation t c hc heven ho
      values inlets one seventeen zero)
  · omega

#print axioms UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded.seventeen_zero_excluded_core
#print axioms UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded.first228_seventeen_zero_excluded
#print axioms UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded.first228_seventeen_fifteenth_one
end UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded
