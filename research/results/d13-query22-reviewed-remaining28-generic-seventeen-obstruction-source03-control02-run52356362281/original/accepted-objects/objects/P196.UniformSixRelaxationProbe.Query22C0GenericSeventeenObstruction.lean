import P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile
import P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded
import P196.UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion
import P196.UniformSixRelaxationProbe.NinePairAdjacentBoundary
import P196.UniformSixRelaxationProbe.Query22C0NinePlateauNextBound

/-! A generic physical M17 obstruction with both row-twelve modes retained.
The old numerical successor, late-tail, adjacent-edge and corner blocks are
reused through minimal same-array profiles. The public shared post-row20
obstruction needs only A(21,11)<=8, so no depth-fourteen law is introduced. -/
namespace UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0TwelveDepthTwelve
open Query22C0GenericSeventeenPrefix Query22C0GenericSeventeenOneProfile
open Query22C0SeventeenOneLateTailProfile Query22C0OneOneSeamProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure GenericLateProfile (A L H : Nat → Nat → Nat) : Prop where
  original : GenericTwoTailProfile A L H
  third : Query22ThirdLapPartialProfile.PartialProfile A L
  early : ShiftedEarlyProfile A L H
  high216 : H 21 6=1
  coefficient227 : A 22 7=13
  inlet226 : L 22 6=1
  inlet227 : L 22 7=1
  coefficient236 : A 23 6=6
  left_bit : L 26 4=0
  inlet246 : L 24 6=1
  inlet265 : L 26 5=0
  inlet218 : L 21 8=0
  branches : LateSixRows A L ∨ LateSevenRows A L
  nine_tail_correlation : A 19 9=9 → H 19 7+L 20 9+L 28 4=2
  ten_tail_correlation : A 19 9=10 → H 19 7+L 19 9+L 28 4=1
  nine_tail_reduced : A 19 9=9 → L 20 9+L 28 4=1
  ten_tail_reduced : A 19 9=10 → L 19 9=0 ∧ L 28 4=0 ∧ LateSevenRows A L

private theorem generic_late_profile_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (p : GenericTwoTailProfile A L H) (early : ShiftedEarlyProfile A L H) :
    GenericLateProfile A L H := by
  have a217 : A 21 7=6 := p.original.seven.seam.2.2.2.2
  have l217 : L 21 7=0 := p.original.original.anchors.inlet217
  have b197 := (r.bounds 19 (by decide) 7).2.2
  have b209 := (r.bounds 20 (by decide) 9).2.1
  have b199 := (r.bounds 19 (by decide) 9).2.1
  have range218 : 5≤A 21 8 ∧ A 21 8≤8 := by
    rcases p.tails with first | second
    · rcases first with ⟨_,_,_,_,_,_,_,_,_,_,_,last⟩
      constructor <;> omega
    · rcases second with ⟨_,_,_,_,_,_,_,_,_,_,last⟩
      constructor <;> omega
  have shared := late_rows_core r third early a217 l217 range218
  have h216 := shared.high216
  have a227 := shared.coefficient227
  have l226 := shared.inlet226
  have l227 := shared.inlet227
  have a236 := shared.coefficient236
  have left := shared.left_bit
  have l246 := shared.inlet246
  have inlet265 := shared.inlet265
  have inlet218 := shared.inlet218
  have branches := shared.branches
  have nine_correlation : A 19 9=9 → H 19 7+L 20 9+L 28 4=2 := by
    intro is_nine
    rcases p.tails with first | second
    · rcases first with ⟨_,_,_,_,_,_,_,_,_,_,_,eqn⟩
      rcases branches with six | seven
      · have y := six.1
        have q := six.2.2.1
        omega
      · have y := seven.1
        have q := seven.2.2.1
        omega
    · rcases second with ⟨_,_,_,_,_,_,_,is_ten,_,_,_⟩
      omega
  have ten_correlation : A 19 9=10 → H 19 7+L 19 9+L 28 4=1 := by
    intro is_ten
    rcases p.tails with first | second
    · rcases first with ⟨_,_,_,_,_,_,_,is_nine,_,_,_,_⟩
      omega
    · rcases second with ⟨_,_,_,_,_,_,_,_,_,_,eqn⟩
      rcases branches with six | seven
      · have y := six.1
        have q := six.2.2.1
        omega
      · have y := seven.1
        have q := seven.2.2.1
        omega
  have nine_reduced : A 19 9=9 → L 20 9+L 28 4=1 := by
    intro is_nine
    have corr := nine_correlation is_nine
    have high := early.high197
    omega
  have ten_reduced : A 19 9=10 → L 19 9=0 ∧ L 28 4=0 ∧ LateSevenRows A L := by
    intro is_ten
    have corr := ten_correlation is_ten
    have high := early.high197
    have jzero : L 19 9=0 := by omega
    have qzero : L 28 4=0 := by omega
    refine ⟨jzero,qzero,?_⟩
    rcases branches with six | seven
    · have qone := six.2.2.1
      omega
    · exact seven
  exact {
    original := p
    third := third
    early := early
    high216 := h216
    coefficient227 := a227
    inlet226 := l226
    inlet227 := l227
    coefficient236 := a236
    left_bit := left
    inlet246 := l246
    inlet265 := inlet265
    inlet218 := inlet218
    branches := branches
    nine_tail_correlation := nine_correlation
    ten_tail_correlation := ten_correlation
    nine_tail_reduced := nine_reduced
    ten_tail_reduced := ten_reduced }

private def GenericLateProfile.rows {A L H : Nat → Nat → Nat}
    (p : GenericLateProfile A L H) : LateRowsProfile A L H :=
  ⟨p.third,p.early,p.high216,p.coefficient227,p.inlet226,p.inlet227,
    p.coefficient236,p.left_bit,p.inlet246,p.inlet265,p.inlet218,p.branches⟩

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

private theorem first_twelfth_fibres (v t w : Nat)
    (upper : v≤13) (bit : t≤1) (lower : 10≤v+t)
    (step : w=(v+t)%10+(v+1)%10) :
    w≤8 ∧ ((v=9 ∧ t=1 ∧ w=0) ∨ (10≤v ∧ w+19=2*v+t)) := by
  by_cases small : v<10
  · have nine : v=9 := by omega
    have one : t=1 := by omega
    have closed : ((9:Nat)+1)%10=0 := by decide
    rw [nine,one,closed] at step
    have zero : w=0 := by omega
    exact ⟨by omega,Or.inl ⟨nine,one,zero⟩⟩
  · have first := remainder_one (v+t) (by omega) (by omega)
    have second := remainder_one (v+1) (by omega) (by omega)
    have linear : w+19=2*v+t := by omega
    exact ⟨by omega,Or.inr ⟨by omega,linear⟩⟩

private theorem late_output_bound (a b m c d z e : Nat)
    (small : a+b≤9) (upper : m≤18) (bit : d≤1)
    (odd : m=(a+b)%10+a%10) (low : c=(m+d)/10)
    (even : z=(14+c)%10+(m+1)%10) (last : z+e≤9) : a≤6 := by
  have first : (a+b)%10=a+b := Nat.mod_eq_of_lt (by omega)
  have second : a%10=a := Nat.mod_eq_of_lt (by omega)
  rw [first,second] at odd
  by_cases below : m<10
  · omega
  · have band := decimal_band (m+d) c low
    have one : c=1 := by omega
    have rem := remainder_one (m+1) (by omega) (by omega)
    have closed : ((14:Nat)+1)%10=5 := by decide
    rw [one,closed] at even
    omega

private theorem middle_alternatives (z e E x g : Nat)
    (lower : 8≤z) (upper : z≤18) (bit : e≤1)
    (low : E=(z+e)/10) (step : x=7+E+(z+1)%10)
    (small : x+g≤9) :
    (z=9 ∧ E=e ∧ x=7+E) ∨ (z=10 ∧ E=1 ∧ x=9 ∧ g=0) := by
  have band := decimal_band (z+e) E low
  by_cases below : z<10
  · by_cases nine : z=9
    · have closed : ((9:Nat)+1)%10=0 := by decide
      rw [nine,closed] at step
      exact Or.inl ⟨nine,by omega,by omega⟩
    · have eight : z=8 := by omega
      have closed : ((8:Nat)+1)%10=9 := by decide
      rw [eight,closed] at step
      omega
  · have one : E=1 := by omega
    have rem := remainder_one (z+1) (by omega) (by omega)
    exact Or.inr ⟨by omega,one,by omega,by omega⟩

private theorem nine_middle_selection (E x g n k T a : Nat)
    (bitE : E≤1) (bitg : g≤1) (bitk : k≤1)
    (input : x=7+E) (small : x+g≤9)
    (odd : n=(x+g)%10+(x+1)%10) (low : T=(n+k)/10)
    (even : a=T%10+n%10) (upper : a≤6) :
    E=0 ∧ x=7 ∧ g=0 ∧ n=15 ∧ T=1 ∧ a=6 := by
  have first : (x+g)%10=x+g := Nat.mod_eq_of_lt (by omega)
  have second : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
  rw [first,second] at odd
  have linear : n=15+2*E+g := by omega
  have band := decimal_band (n+k) T low
  have one : T=1 := by omega
  have rem := remainder_one n (by omega) (by omega)
  have closed : (1:Nat)%10=1 := by decide
  rw [one,closed] at even
  exact ⟨by omega,by omega,by omega,by omega,one,by omega⟩

private theorem final_twelfth_pair (v t z e n b : Nat)
    (upper : v≤10) (bit : t≤1) (lower : 10≤v+t)
    (odd : z=(v+t)%10+v%10) (small : z+e≤9)
    (even : n=9+(z+1)%10) (last : n+b≤9) :
    v=9 ∧ t=1 ∧ z=9 ∧ e=0 ∧ n=9 ∧ b=0 := by
  by_cases nine : v=9
  · have one : t=1 := by omega
    have zero : ((9:Nat)+1)%10=0 := by decide
    have remnine : (9:Nat)%10=9 := by decide
    rw [nine,one,zero,remnine] at odd
    have zNine : z=9 := by omega
    rw [zNine,zero] at even
    exact ⟨nine,one,zNine,by omega,by omega,by omega⟩
  · have ten : v=10 := by omega
    have rem := remainder_one (v+t) (by omega) (by omega)
    rw [ten] at rem
    have closed : (10:Nat)%10=0 := by decide
    rw [ten,closed] at odd
    have zSmall : z≤1 := by omega
    have successor : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [successor] at even
    omega

private structure GenericTailBProfile (A L H : Nat → Nat → Nat) : Prop where
  original : GenericLateProfile A L H
  selected : A 19 9=10
  coefficient1512 : A 15 12=9
  inlet1512 : L 15 12=1
  coefficient1612 : A 16 12=0
  inlet1611 : L 16 11=0
  coefficient1711 : A 17 11=4
  inlet1711 : L 17 11=1
  coefficient1811 : A 18 11=9
  inlet1810 : L 18 10=0
  inlet1811 : L 18 11=0
  coefficient1910 : A 19 10=7
  inlet1910 : L 19 10=0
  coefficient2010 : A 20 10=15
  inlet209 : L 20 9=1
  coefficient219 : A 21 9=6
  coefficient1712 : A 17 12=9
  inlet1712 : L 17 12=1
  coefficient1812 : A 18 12=9
  inlet1812 : L 18 12=0
  coefficient1911 : A 19 11=9
  inlet1911 : L 19 11=0
  high1811 : H 18 11=1
  high1910 : H 19 10=0
  high1911 : H 19 11=0
  high1812 : H 18 12=1

private theorem tail_b_depth_twelve_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : GenericLateProfile A L H)
    (selected : A 19 9=10) : GenericTailBProfile A L H := by
  have tail : L 15 11=1 ∧ A 16 11=4 ∧ L 16 10=0 ∧
      A 17 10=8 ∧ L 17 10=0 ∧ A 18 10=17 ∧ L 18 9=1 ∧
      A 19 9=10 ∧ A 20 9=L 19 9 ∧ L 20 8=0 ∧
      A 21 8=6+H 19 7+L 19 9 := by
    rcases p.original.tails with first | second
    · have nine := first.2.2.2.2.2.2.2.1
      omega
    · exact second
  rcases tail with ⟨l1511,a1611,_,a1710,l1710,a1810,_,_,a209,_,_⟩
  obtain ⟨l199,_,late⟩ := p.ten_tail_reduced selected
  have a209zero : A 20 9=0 := by omega
  rcases late with ⟨a218,l218,_,a228,_,l237,_,_,_,_⟩
  let anchors := p.original.original.original.anchors

  have high218 := r.high 21 (by decide) 8 (by decide) (by decide)
  have highband218 := decimal_band (A 21 8+H 21 7) (H 21 8) high218
  have bit217 := (r.bounds 21 (by decide) 7).2.2
  have h218 : H 21 8=0 := by omega
  have low218 := r.low 21 (by decide) 8 (by decide) (by decide)
  have band218 := decimal_band (A 21 9+L 21 9) (L 21 8) low218
  have small219 : A 21 9+L 21 9≤9 := by omega
  have odd219 : A 22 9=(A 21 9+L 21 9)%10+A 21 9%10 := by
    simpa only [h218,Nat.add_zero] using
      r.odd 21 (by decide) (by decide) 9 (by decide) (by decide)
  have high228 := r.high 22 (by decide) 8 (by decide) (by decide)
  have highband228 := decimal_band (A 22 8+H 22 7) (H 22 8) high228
  have bit227 := (r.bounds 22 (by decide) 7).2.2
  have h228 : H 22 8=1 := by omega
  have low228 := r.low 22 (by decide) 8 (by decide) (by decide)
  have even228 : A 23 8=(14+L 22 8)%10+(A 22 9+1)%10 := by
    simpa only [a228,h228] using
      r.even 22 (by decide) (by decide) 8 (by decide) (by decide)
  have low237 := r.low 23 (by decide) 7 (by decide) (by decide)
  have band237 := decimal_band (A 23 8+L 23 8) (L 23 7) low237
  have small238 : A 23 8+L 23 8≤9 := by omega
  have bound219 : A 21 9≤6 := late_output_bound
    (A 21 9) (L 21 9) (A 22 9) (L 22 8) (L 22 9) (A 23 8) (L 23 8)
    small219 (r.bounds 22 (by decide) 9).1
    (r.bounds 22 (by decide) 9).2.1 odd219 low228 even228 small238

  have high1412 : H 14 12=(A 14 12+H 14 11)/10 := twelfth.high11 14 (by decide)
  rw [p.original.coefficient1412,anchors.high1411] at high1412
  have h1412 : H 14 12=0 := high1412
  have bit1412 := (r.bounds 14 (by decide) 12).2.1
  have rem1412 : (3+L 14 12)%10=3+L 14 12 := Nat.mod_eq_of_lt (by omega)
  have even1412 : A 15 12=(A 14 12+L 14 12)%10+(A 14 13+H 14 12)%10 :=
    twelfth.even11 14 (by decide) (by decide)
  rw [p.original.coefficient1412,h1412,Nat.add_zero,rem1412] at even1412
  have outer14 : A 14 13%10<10 := Nat.mod_lt _ (by decide)
  have bound1512 : A 15 12≤13 := by omega
  have low1511 : L 15 11=(A 15 12+L 15 12)/10 := twelfth.low10 15 (by decide)
  have band1511 := decimal_band (A 15 12+L 15 12) (L 15 11) low1511
  have lower1512 : 10≤A 15 12+L 15 12 := by omega
  have high1511 := extra.high11 15 (by decide)
  rw [p.original.coefficient1511,anchors.high1510] at high1511
  have h1511 : H 15 11=1 := high1511
  have odd1512 : A 16 12=(A 15 12+L 15 12)%10+(A 15 12+1)%10 := by
    simpa only [h1511] using twelfth.odd11 15 (by decide) (by decide)
  have firstFibres := first_twelfth_fibres (A 15 12) (L 15 12) (A 16 12)
    bound1512 (r.bounds 15 (by decide) 12).2.1 lower1512 odd1512
  have low1611 : L 16 11=(A 16 12+L 16 12)/10 := twelfth.low10 16 (by decide)
  have band1611 := decimal_band (A 16 12+L 16 12) (L 16 11) low1611
  have bit1612 := (r.bounds 16 (by decide) 12).2.1
  have l1611 : L 16 11=0 := by have bound := firstFibres.1; omega
  have high1611 := extra.high11 16 (by decide)
  rw [a1611,anchors.high1610] at high1611
  have h1611 : H 16 11=0 := high1611
  have rem1612 : A 16 12%10=A 16 12 := Nat.mod_eq_of_lt (by have bound := firstFibres.1; omega)
  have fourRem : (4:Nat)%10=4 := by decide
  have even1611 : A 17 11=4+A 16 12 := by
    simpa only [a1611,l1611,h1611,Nat.add_zero,fourRem,rem1612] using
      extra.even11 16 (by decide) (by decide)
  have low1710 := extra.low10 17 (by decide)
  have band1710 := decimal_band (A 17 11+L 17 11) (L 17 10) low1710
  have small1711 : A 17 11+L 17 11≤9 := by omega
  have high1710 := r.high 17 (by decide) 10 (by decide) (by decide)
  rw [a1710,anchors.high179] at high1710
  have h1710 : H 17 10=0 := high1710
  have rem1711low : (A 17 11+L 17 11)%10=A 17 11+L 17 11 :=
    Nat.mod_eq_of_lt (by omega)
  have rem1711 : A 17 11%10=A 17 11 := Nat.mod_eq_of_lt (by omega)
  have odd1711 : A 18 11=2*A 17 11+L 17 11 := by
    have step : A 18 11=(A 17 11+L 17 11)%10+(A 17 11+H 17 10)%10 :=
      extra.odd11 17 (by decide) (by decide)
    simp only [h1710,Nat.add_zero,rem1711low,rem1711] at step
    omega
  have lower1811 : 8≤A 18 11 := by omega
  have low1810 := extra.low10 18 (by decide)
  have high1810 := r.high 18 (by decide) 10 (by decide) (by decide)
  rw [a1810,anchors.high189] at high1810
  have h1810 : H 18 10=1 := high1810
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have rem1810 := remainder_one (17+L 18 10) (by omega) (by omega)
  have rem1810exact : (17+L 18 10)%10=7+L 18 10 := by omega
  have even1810 : A 19 10=7+L 18 10+(A 18 11+1)%10 := by
    simpa only [a1810,h1810,rem1810exact] using
      r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
  have low199 := r.low 19 (by decide) 9 (by decide) (by decide)
  have band199 := decimal_band (A 19 10+L 19 10) (L 19 9) low199
  have small1910 : A 19 10+L 19 10≤9 := by omega
  have alternatives := middle_alternatives
    (A 18 11) (L 18 11) (L 18 10) (A 19 10) (L 19 10)
    lower1811 (r.bounds 18 (by decide) 11).1
    (r.bounds 18 (by decide) 11).2.1 low1810 even1810 small1910
  have high199 := r.high 19 (by decide) 9 (by decide) (by decide)
  rw [selected,anchors.high198] at high199
  have h199 : H 19 9=1 := high199
  have odd1910 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+1)%10 := by
    simpa only [h199] using
      r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
  have low209 := r.low 20 (by decide) 9 (by decide) (by decide)
  have high209 := r.high 20 (by decide) 9 (by decide) (by decide)
  rw [a209zero,anchors.high208] at high209
  have h209 : H 20 9=0 := high209
  have even209 : A 21 9=L 20 9%10+A 20 10%10 := by
    simpa only [a209zero,h209,Nat.zero_add,Nat.add_zero] using
      r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
  have middle : A 18 11=9 ∧ L 18 10=0 ∧ L 18 11=0 ∧
      A 19 10=7 ∧ L 19 10=0 ∧ A 20 10=15 ∧ L 20 9=1 ∧ A 21 9=6 := by
    rcases alternatives with nine | ten
    · obtain ⟨zNine,same,input⟩ := nine
      have selectedMiddle := nine_middle_selection
        (L 18 10) (A 19 10) (L 19 10) (A 20 10) (L 20 10) (L 20 9) (A 21 9)
        bit1810 (r.bounds 19 (by decide) 10).2.1
        (r.bounds 20 (by decide) 10).2.1 input small1910 odd1910 low209 even209 bound219
      exact ⟨zNine,selectedMiddle.1,by omega,selectedMiddle.2.1,
        selectedMiddle.2.2.1,selectedMiddle.2.2.2.1,
        selectedMiddle.2.2.2.2.1,selectedMiddle.2.2.2.2.2⟩
    · obtain ⟨_,_,xNine,gZero⟩ := ten
      have zero : ((9:Nat)+1)%10=0 := by decide
      have remnine : (9:Nat)%10=9 := by decide
      simp only [xNine,gZero,Nat.add_zero,zero,remnine] at odd1910
      have nNine : A 20 10=9 := by omega
      rw [nNine,remnine] at even209
      omega
  rcases middle with ⟨a1811,l1810,l1811,a1910,l1910,a2010,l209,a219⟩
  have bit1711 := (r.bounds 17 (by decide) 11).2.1
  have a1711 : A 17 11=4 := by omega
  have l1711 : L 17 11=1 := by omega
  have a1612 : A 16 12=0 := by omega
  have initial : A 15 12=9 ∧ L 15 12=1 := by
    rcases firstFibres.2 with nine | large
    · exact ⟨nine.1,nine.2.1⟩
    · omega

  have high1612 : H 16 12=(A 16 12+H 16 11)/10 := twelfth.high11 16 (by decide)
  rw [a1612,h1611] at high1612
  have h1612 : H 16 12=0 := high1612
  have remLow1612 : L 16 12%10=L 16 12 := Nat.mod_eq_of_lt (by omega)
  have even1612 : A 17 12=L 16 12+A 16 13%10 := by
    simpa only [a1612,h1612,Nat.zero_add,Nat.add_zero,remLow1612] using
      twelfth.even11 16 (by decide) (by decide)
  have outer16 : A 16 13%10<10 := Nat.mod_lt _ (by decide)
  have bound1712 : A 17 12≤10 := by omega
  have low1711 : L 17 11=(A 17 12+L 17 12)/10 := twelfth.low10 17 (by decide)
  have band1711 := decimal_band (A 17 12+L 17 12) (L 17 11) low1711
  have lower1712 : 10≤A 17 12+L 17 12 := by omega
  have high1711 := extra.high11 17 (by decide)
  rw [a1711,h1710] at high1711
  have h1711 : H 17 11=0 := high1711
  have odd1712 : A 18 12=(A 17 12+L 17 12)%10+A 17 12%10 := by
    simpa only [h1711,Nat.add_zero] using twelfth.odd11 17 (by decide) (by decide)
  have low1811 : L 18 11=(A 18 12+L 18 12)/10 := twelfth.low10 18 (by decide)
  have band1811 := decimal_band (A 18 12+L 18 12) (L 18 11) low1811
  have small1812 : A 18 12+L 18 12≤9 := by omega
  have high1811 := extra.high11 18 (by decide)
  rw [a1811,h1810] at high1811
  have h1811 : H 18 11=1 := high1811
  have remnine : (9:Nat)%10=9 := by decide
  have even1811 : A 19 11=9+(A 18 12+1)%10 := by
    simpa only [a1811,l1811,h1811,Nat.add_zero,remnine] using
      extra.even11 18 (by decide) (by decide)
  have low1910 := extra.low10 19 (by decide)
  have band1910 := decimal_band (A 19 11+L 19 11) (L 19 10) low1910
  have small1911 : A 19 11+L 19 11≤9 := by omega
  have last := final_twelfth_pair (A 17 12) (L 17 12) (A 18 12)
    (L 18 12) (A 19 11) (L 19 11) bound1712
    (r.bounds 17 (by decide) 12).2.1 lower1712 odd1712 small1812 even1811 small1911
  rcases last with ⟨a1712,l1712,a1812,l1812,a1911,l1911⟩
  have high1910 := r.high 19 (by decide) 10 (by decide) (by decide)
  rw [a1910,h199] at high1910
  have h1910 : H 19 10=0 := high1910
  have high1911 := extra.high11 19 (by decide)
  rw [a1911,h1910] at high1911
  have h1911 : H 19 11=0 := high1911
  have high1812 : H 18 12=(A 18 12+H 18 11)/10 := twelfth.high11 18 (by decide)
  rw [a1812,h1811] at high1812
  have h1812 : H 18 12=1 := high1812
  exact ⟨p,selected,initial.1,initial.2,a1612,l1611,a1711,l1711,
    a1811,l1810,l1811,a1910,l1910,a2010,l209,a219,a1712,l1712,
    a1812,l1812,a1911,l1911,h1811,h1910,h1911,h1812⟩

private theorem tail_b_adjacent_ports {A L H : Nat → Nat → Nat}
    (p : GenericTailBProfile A L H) :
    A 18 12=9 ∧ L 18 11=0 ∧ H 18 11=1 ∧ L 19 11=0 ∧ H 19 11=0 := by
  exact ⟨p.coefficient1812,p.inlet1811,p.high1811,p.inlet1911,p.high1911⟩

private structure GenericNineEdge (A L H : Nat → Nat → Nat) : Prop where
  inlet209 : L 20 9=1
  coefficient1910 : A 19 10=9
  inlet1910 : L 19 10=1
  coefficient2010 : A 20 10=9
  inlet2010 : L 20 10=1
  coefficient1711 : A 17 11=11
  inlet1711 : L 17 11=0
  coefficient1811 : A 18 11=2
  inlet1810 : L 18 10=0
  high1611 : H 16 11=0
  high1710 : H 17 10=0
  high1810 : H 18 10=1

private theorem edge_nine_input_two (a b l : Nat)
    (bit : b≤1) (low : l=(a+b)/10)
    (step : 9=(16+l)%10+(a+1)%10)
    (band : a=9 ∨ a≤7) : a=2 := by
  rcases band with nine | small
  · subst a
    have bound : l≤1 := by omega
    have first : (16+l)%10=6+l := by omega
    simp only [first,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at step
    omega
  · have zero : l=0 := by omega
    have second : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    simp only [zero,second,Nat.reduceAdd,Nat.reduceMod] at step
    omega

private theorem nine_tail_adjacent_or_edge {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (p : GenericLateProfile A L H) (nine : A 19 9=9) :
    (A 20 10=9 ∧ L 20 9=0 ∧ H 20 9=1 ∧ L 21 9=0 ∧ H 21 9=0) ∨
    (A 16 12=9 ∧ L 16 11=1 ∧ H 16 11=0 ∧ L 17 11=1 ∧ H 17 11=1) ∨
      GenericNineEdge A L H := by
  have tail : A 16 11=3 ∧ A 17 10=7 ∧ L 17 10=1 ∧ A 18 10=16 ∧
      L 19 9=1 ∧ A 20 9=9 ∧ A 21 8=5+H 19 7+L 20 9 := by
    rcases p.original.tails with first | second
    · rcases first with ⟨_,a16,_,a17,l17,a18,_,_,l19,a20,_,a21⟩
      exact ⟨a16,a17,l17,a18,l19,a20,a21⟩
    · rcases second with ⟨_,_,_,_,_,_,_,ten,_⟩
      omega
  obtain ⟨a1611,a1710,l1710,a1810,l199,a209,a218⟩ := tail
  have old := p.original.original.original.anchors
  have bit197 := (r.bounds 19 (by decide) 7).2.2
  have bit209 := (r.bounds 20 (by decide) 9).2.1
  have bit217 := (r.bounds 21 (by decide) 7).2.2
  have high209 : H 20 9=(A 20 9+H 20 8)/10 :=
    r.high 20 (by decide) 9 (by decide) (by decide)
  have h209 : H 20 9=1 := by
    simpa only [a209,old.high208] using high209
  have high218 : H 21 8=(A 21 8+H 21 7)/10 :=
    r.high 21 (by decide) 8 (by decide) (by decide)
  have h218 : H 21 8=0 := by omega
  have low218 : L 21 8=(A 21 9+L 21 9)/10 :=
    r.low 21 (by decide) 8 (by decide) (by decide)
  rw [p.inlet218] at low218
  have high219 : H 21 9=(A 21 9+H 21 8)/10 :=
    r.high 21 (by decide) 9 (by decide) (by decide)
  rw [h218] at high219
  by_cases zero : L 20 9=0
  · have even209 : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
      r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
    rw [a209,zero,h209] at even209
    have bound2010 := (r.bounds 20 (by decide) 10).1
    have ports : A 20 10=9 ∧ L 21 9=0 ∧ H 21 9=0 := by
      constructor
      · omega
      · constructor <;> omega
    exact Or.inl ⟨ports.1,zero,h209,ports.2.1,ports.2.2⟩
  · have one : L 20 9=1 := by omega
    have bit1910 := (r.bounds 19 (by decide) 10).2.1
    have bit2010 := (r.bounds 20 (by decide) 10).2.1
    have bound1910 := (r.bounds 19 (by decide) 10).1
    have low199 : L 19 9=(A 19 10+L 19 10)/10 :=
      r.low 19 (by decide) 9 (by decide) (by decide)
    rw [l199] at low199
    have high199 : H 19 9=(A 19 9+H 19 8)/10 :=
      r.high 19 (by decide) 9 (by decide) (by decide)
    have h199 : H 19 9=0 := by
      simpa only [nine,old.high198] using high199
    have odd1910 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+H 19 9)%10 :=
      r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
    rw [h199,Nat.add_zero] at odd1910
    have low209 : L 20 9=(A 20 10+L 20 10)/10 :=
      r.low 20 (by decide) 9 (by decide) (by decide)
    rw [one] at low209
    have choice1910 : A 19 10=9 ∨ 14≤A 19 10 := by omega
    have high1611 : H 16 11=(A 16 11+H 16 10)/10 := extra.high11 16 (by decide)
    have h1611 : H 16 11=0 := by
      simpa only [a1611,old.high1610] using high1611
    have bit1611 := (r.bounds 16 (by decide) 11).2.1
    have bound1612 := (r.bounds 16 (by decide) 12).1
    have even1611 : A 17 11=(A 16 11+L 16 11)%10+(A 16 12+H 16 11)%10 :=
      extra.even11 16 (by decide) (by decide)
    rw [a1611,h1611,Nat.add_zero] at even1611
    have upper1711 : A 17 11≤13 := by omega
    have bit1711 := (r.bounds 17 (by decide) 11).2.1
    have low1710 : L 17 10=(A 17 11+L 17 11)/10 := extra.low10 17 (by decide)
    rw [l1710] at low1710
    have high1710 : H 17 10=(A 17 10+H 17 9)/10 :=
      r.high 17 (by decide) 10 (by decide) (by decide)
    have h1710 : H 17 10=0 := by
      simpa only [a1710,old.high179] using high1710
    have odd1711 : A 18 11=(A 17 11+L 17 11)%10+(A 17 11+H 17 10)%10 :=
      extra.odd11 17 (by decide) (by decide)
    rw [h1710,Nat.add_zero] at odd1711
    have band1811 : A 18 11=9 ∨ A 18 11≤7 := by
      by_cases v : A 17 11=9
      · left
        omega
      · right
        omega
    have bit1811 := (r.bounds 18 (by decide) 11).2.1
    have bit1810 := (r.bounds 18 (by decide) 10).2.1
    have low1810 : L 18 10=(A 18 11+L 18 11)/10 := extra.low10 18 (by decide)
    have high1810 : H 18 10=(A 18 10+H 18 9)/10 :=
      r.high 18 (by decide) 10 (by decide) (by decide)
    have h1810 : H 18 10=1 := by
      simpa only [a1810,old.high189] using high1810
    have even1810 : A 19 10=(A 18 10+L 18 10)%10+(A 18 11+H 18 10)%10 :=
      r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
    rw [a1810,h1810] at even1810
    rcases choice1910 with edge | lower1910
    · have a1811 : A 18 11=2 := by
        have step : 9=(16+L 18 10)%10+(A 18 11+1)%10 := by
          simpa only [edge] using even1810
        exact edge_nine_input_two (A 18 11) (L 18 11) (L 18 10)
          bit1811 low1810 step band1811
      have a1711 : A 17 11=11 := by omega
      have l1711 : L 17 11=0 := by omega
      have l1810 : L 18 10=0 := by omega
      have l1910 : L 19 10=1 := by omega
      have a2010 : A 20 10=9 := by omega
      have l2010 : L 20 10=1 := by omega
      exact Or.inr (Or.inr ⟨one,edge,l1910,a2010,l2010,a1711,l1711,
        a1811,l1810,h1611,h1710,h1810⟩)
    ·
      have a1811 : A 18 11=7 := by
        rcases band1811 with nineValue | small <;> omega
      have selected1711 : A 17 11=13 ∧ L 17 11=1 := by
        constructor <;> omega
      have previous : A 16 12=9 ∧ L 16 11=1 := by
        constructor <;> omega
      have high1711 : H 17 11=(A 17 11+H 17 10)/10 := extra.high11 17 (by decide)
      have h1711 : H 17 11=1 := by
        simpa only [selected1711.1,h1710] using high1711
      exact Or.inr (Or.inl ⟨previous.1,previous.2,h1611,selected1711.2,h1711⟩)

private theorem nine_plateau (a l b k : Nat)
    (upper : a≤13) (bit : l≤1) (nextBit : k≤1)
    (low : 10≤a+l) (step : b=(a+l)%10+a%10)
    (nextLow : 10≤b+k) : a=9 ∧ l=1 ∧ b=9 ∧ k=1 := by
  by_cases nine : a=9
  · exact ⟨nine,by omega,by omega,by omega⟩
  · have large : 10≤a := by omega
    have first : (a+l)%10+10=a+l := by omega
    have second : a%10+10=a := by omega
    omega

private structure GenericNineCorner (A L H : Nat → Nat → Nat) : Prop where
  original : GenericLateProfile A L H
  edge : GenericNineEdge A L H
  selected : A 19 9=9
  coefficient1911 : A 19 11=9
  inlet1911 : L 19 11=1
  coefficient2011 : A 20 11=9
  inlet2011 : L 20 11=1
  high1910 : H 19 10=0
  high1911 : H 19 11=0
  high2010 : H 20 10=1
  high2011 : H 20 11=1
  range2012 : 9≤A 20 12 ∧ A 20 12≤17
  upper2111 : A 21 11≤8

/-- Reuse the old M17 nine-plateau prefix and the M15 range block.
Only their required ports are supplied; neither old mode-specific ancestor
nor an outer depth-fourteen law is constructed. -/
private theorem nine_corner_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : GenericLateProfile A L H)
    (edge : GenericNineEdge A L H) (nine : A 19 9=9) :
    GenericNineCorner A L H := by
  have old := p.original.original.original.anchors
  have high1811 : H 18 11=(A 18 11+H 18 10)/10 := extra.high11 18 (by decide)
  have h1811 : H 18 11=0 := by
    simpa only [edge.coefficient1811,edge.high1810] using high1811
  have bit1811 := (r.bounds 18 (by decide) 11).2.1
  have even1811 : A 19 11=(A 18 11+L 18 11)%10+(A 18 12+H 18 11)%10 :=
    extra.even11 18 (by decide) (by decide)
  rw [edge.coefficient1811,h1811,Nat.add_zero] at even1811
  have upper1911 : A 19 11≤12 := by omega
  have bit1911 := (r.bounds 19 (by decide) 11).2.1
  have bit2011 := (r.bounds 20 (by decide) 11).2.1
  have low1910 : L 19 10=(A 19 11+L 19 11)/10 := extra.low10 19 (by decide)
  rw [edge.inlet1910] at low1910
  have high199 : H 19 9=(A 19 9+H 19 8)/10 :=
    r.high 19 (by decide) 9 (by decide) (by decide)
  have h199 : H 19 9=0 := by simpa only [nine,old.high198] using high199
  have high1910 : H 19 10=(A 19 10+H 19 9)/10 :=
    r.high 19 (by decide) 10 (by decide) (by decide)
  have h1910 : H 19 10=0 := by
    simpa only [edge.coefficient1910,h199] using high1910
  have odd1911 : A 20 11=(A 19 11+L 19 11)%10+A 19 11%10 := by
    simpa only [h1910,Nat.add_zero] using extra.odd11 19 (by decide) (by decide)
  have low2010 : L 20 10=(A 20 11+L 20 11)/10 := extra.low10 20 (by decide)
  rw [edge.inlet2010] at low2010
  have pair := nine_plateau (A 19 11) (L 19 11) (A 20 11) (L 20 11)
    (by omega) bit1911 bit2011 (by omega) odd1911 (by omega)
  obtain ⟨a1911,l1911,a2011,l2011⟩ := pair
  have a2010 : A 20 10=9 := edge.coefficient2010
  have h1911 : H 19 11=0 := by
    simpa only [a1911,h1910] using (extra.high11 19 (by decide))
  have a209 : A 20 9=9 := by
    rcases p.original.tails with first | second
    · exact first.2.2.2.2.2.2.2.2.2.1
    · have ten := second.2.2.2.2.2.2.2.1
      omega
  have h209 : H 20 9=1 := by
    simpa only [a209,old.high208] using
      (r.high 20 (by decide) 9 (by decide) (by decide))
  have h2010 : H 20 10=1 := by
    simpa only [a2010,h209] using
      (r.high 20 (by decide) 10 (by decide) (by decide))
  have h2011 : H 20 11=1 := by
    simpa only [a2011,h2010] using (extra.high11 20 (by decide))
  have next := Query22C0NinePlateauNextBound.nine_plateau_next_bound
    r extra twelfth ⟨a1911,l1911,h1911,a2011,l2011,h2011⟩
  have range2012 : 9≤A 20 12 ∧ A 20 12≤17 := ⟨next.1,next.2.1⟩
  have upper2111 : A 21 11≤8 := next.2.2
  exact ⟨p,edge,nine,a1911,l1911,a2011,l2011,h1910,h1911,h2010,h2011,
    range2012,upper2111⟩

/-- The three actual adjacent-port alternatives used by the physical join.
The middle alternative is the complementary normalized rotation. -/
def NoAdjacentPorts (A L H : Nat → Nat → Nat) : Prop :=
  (¬(A 20 10=9 ∧ L 20 9=0 ∧ H 20 9=1 ∧ L 21 9=0 ∧ H 21 9=0)) ∧
  (¬(A 16 12=9 ∧ L 16 11=1 ∧ H 16 11=0 ∧ L 17 11=1 ∧ H 17 11=1)) ∧
  (¬(A 18 12=9 ∧ L 18 11=0 ∧ H 18 11=1 ∧ L 19 11=0 ∧ H 19 11=0))

/-- Both retained fifteenth-one tails are excluded by the exact physical
adjacent-port interface and the existing late-seven obstruction. -/
theorem seventeen_one_excluded_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (early : ShiftedEarlyProfile A L H)
    (base : SeventeenBaseProfile A L H) (one : L 15 10=1)
    (no_adjacent : NoAdjacentPorts A L H) : False := by
  have two := seventeen_two_tail_core r extra twelfth third base one
  have late := generic_late_profile_core r third two early
  have nine : A 19 9=9 := by
    rcases two.tails with first | second
    · exact first.2.2.2.2.2.2.2.1
    · have selected : A 19 9=10 := second.2.2.2.2.2.2.2.1
      have bad := tail_b_depth_twelve_profile r extra twelfth late selected
      exact False.elim (no_adjacent.2.2 (tail_b_adjacent_ports bad))
  rcases nine_tail_adjacent_or_edge r extra late nine with dual | primal | edge
  · exact no_adjacent.1 dual
  · exact no_adjacent.2.1 primal
  · have corner := nine_corner_core r extra twelfth late edge nine
    have right_zero : L 28 4=0 := by
      have correlation := late.nine_tail_reduced nine
      have positive := edge.inlet209
      omega
    have seven : LateSevenRows A L := by
      rcases late.branches with six | seven
      · have positive := six.2.2.1
        omega
      · exact seven
    have a217 : A 21 7=6 := two.original.seven.seam.2.2.2.2
    have a209 : A 20 9=9 := by
      rcases two.tails with first | second
      · exact first.2.2.2.2.2.2.2.2.2.1
      · have ten := second.2.2.2.2.2.2.2.1
        omega
    exact Query22C0LateSevenPost20Exclusion.late_seven_nine_corner_excluded
      r extra late.rows seven a217 a209 two.original.original.anchors.high208
      edge.inlet209 edge.coefficient2010 edge.inlet2010
      corner.coefficient2011 corner.upper2111

private theorem physical_no_adjacent
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    NoAdjacentPorts A L H := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  change NoAdjacentPorts A L H
  refine ⟨?_,?_,?_⟩
  · intro dual
    have margin : origin (t+20)≤c-10 := by
      have bound := ho (t+20) (by omega) (by omega)
      omega
    have nextColumn : c-10+1=c-9 := by
      have bound := ho (t+20) (by omega) (by omega)
      omega
    apply NinePairAdjacentBoundary.first228_no_normalized_adjacent_ports
      Q hQ rotation (t+20) (c-10) (by omega) margin (by omega)
    · exact dual.1
    · simpa only [L,nextColumn] using dual.2.1
    · simpa only [H,nextColumn] using dual.2.2.1
    · simpa only [L,nextColumn,Nat.add_assoc] using dual.2.2.2.1
    · simpa only [H,nextColumn,Nat.add_assoc] using dual.2.2.2.2
  · intro primal
    have margin : origin (t+16)≤c-12 := by
      have bound := ho (t+16) (by omega) (by omega)
      omega
    have nextColumn : c-12+1=c-11 := by
      have bound := ho (t+16) (by omega) (by omega)
      omega
    have a0 : normalizeCoefficient rotation (Fields.column E (t+16) (c-12))=9 := primal.1
    have l0 : normalizeInlet rotation (Fields.inlet E (t+16) (c-12+1))=1 := by
      simpa only [L,nextColumn] using primal.2.1
    have h0 : normalizeInlet rotation (Fields.high E (t+16) (c-12+1))=0 := by
      simpa only [H,nextColumn] using primal.2.2.1
    have l1 : normalizeInlet rotation (Fields.inlet E (t+16+1) (c-12+1))=1 := by
      simpa only [L,nextColumn,Nat.add_assoc] using primal.2.2.2.1
    have h1 : normalizeInlet rotation (Fields.high E (t+16+1) (c-12+1))=1 := by
      simpa only [H,nextColumn,Nat.add_assoc] using primal.2.2.2.2
    have bl0 := Physical.inlet_bound E laws (t+16) (c-12+1) (by omega)
    have bh0 := Physical.high_bound E laws (t+16) (c-12+1) (by omega)
    have bl1 := Physical.inlet_bound E laws (t+16+1) (c-12+1) (by omega)
    have bh1 := Physical.high_bound E laws (t+16+1) (c-12+1) (by omega)
    dsimp only [E] at a0 l0 h0 l1 h1 bl0 bh0 bl1 bh1
    by_cases even : rotation%2=0
    · have odd : (rotation+1)%2≠0 := by omega
      simp only [normalizeCoefficient,normalizeInlet,if_pos even] at a0 l0 h0 l1 h1
      apply NinePairAdjacentBoundary.first228_no_normalized_adjacent_ports
        Q hQ (rotation+1) (t+16) (c-12) (by omega) margin (by omega)
      all_goals
        simp only [normalizeCoefficient,normalizeInlet,if_neg odd]
        omega
    · have nextEven : (rotation+1)%2=0 := by omega
      simp only [normalizeCoefficient,normalizeInlet,if_neg even] at a0 l0 h0 l1 h1
      apply NinePairAdjacentBoundary.first228_no_normalized_adjacent_ports
        Q hQ (rotation+1) (t+16) (c-12) (by omega) margin (by omega)
      all_goals
        simp only [normalizeCoefficient,normalizeInlet,if_pos nextEven]
        omega
  · intro ports
    have margin : origin (t+18)≤c-12 := by
      have bound := ho (t+18) (by omega) (by omega)
      omega
    have nextColumn : c-12+1=c-11 := by
      have bound := ho (t+18) (by omega) (by omega)
      omega
    apply NinePairAdjacentBoundary.first228_no_normalized_adjacent_ports
      Q hQ rotation (t+18) (c-12) (by omega) margin (by omega)
    · exact ports.1
    · simpa only [L,nextColumn] using ports.2.1
    · simpa only [H,nextColumn] using ports.2.2.1
    · simpa only [L,nextColumn,Nat.add_assoc] using ports.2.2.2.1
    · simpa only [H,nextColumn,Nat.add_assoc] using ports.2.2.2.2

/-- The original physical M17 caller with only its row-twelve low
selection removed. The fifteenth carry follows from the separate generic
zero-arm theorem, and both row-twelve modes remain in the shared prefix. -/
theorem first228_one_first_seventeen_excluded
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (seventeen : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+14) (c-11))=17) :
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
  have early : ShiftedEarlyProfile A L H := shifted_early_profile r values inlets
  have fifteenth : L 15 10=1 :=
    Query22C0GenericSeventeenZeroExcluded.first228_seventeen_fifteenth_one
      Q hQ rotation t c hc heven ho values inlets one seventeen
  have no_adjacent : NoAdjacentPorts A L H :=
    physical_no_adjacent Q hQ rotation t c hc heven ho
  rcases profiles.2.original.branches with nine | seven
  · have base := seventeen_base_core r nine profiles.2.original.seam one seventeen
    exact seventeen_one_excluded_core r extra twelfth third early base fifteenth no_adjacent
  · have first_zero : L 18 7=0 := seven.later.original.2.2.2.2.2.1
    have first_one : L 18 7=1 := one
    omega

#print axioms UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction.seventeen_one_excluded_core
#print axioms UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction.first228_one_first_seventeen_excluded
end UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction
