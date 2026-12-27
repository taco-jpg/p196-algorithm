import P196.UniformSixRelaxationProbe.Query22C0NineTailRefinement
import P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary

/-! Shared later-tail propagation on the SAME arrays.
The lower bound 5+b<=A(13,11) also admits the stronger k=0 bound6+b.
The complete shifted12 Ninth profile is retained, including actual c=L(18,8)
and d=L(16,9). No full shift24 or extra depth12 update is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0LaterTailPropagation
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

abbrev ShiftedNinth (A L H : Nat → Nat → Nat) : Prop :=
  Query22NinthDepthBoundaryProfile.NinthBoundaryProfile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)

structure LaterTailPorts (A L H : Nat → Nat → Nat) : Prop where
  lower13 : 5+L 18 7≤A 13 11
  small13 : A 13 11+L 13 11≤9
  high1310 : H 13 10=0
  step13 : A 14 11=2*A 13 11+L 13 11
  lower14 : 10+2*L 18 7≤A 14 11
  low1410 : L 14 10=1
  high1410 : H 14 10=1
  step14 : A 15 10+3=A 14 11+2*L 18 7
  lower15 : 10≤A 15 10+L 15 10
  upper15 : A 15 10+L 15 10≤19
  high159 : H 15 9=0
  step15 : A 16 10=(A 15 10+L 15 10)%10+(A 15 10)%10
  low169 : L 16 9=(A 16 10+L 16 10)/10
  lower_tail : 12≤A 14 11+2*L 18 7
  lower14_absolute : 12≤A 14 11
  lower13_absolute : 6≤A 13 11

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
  simpa only [Nat.mul_one] using split

private theorem small_high (a u h : Nat) (small : a≤8) (bit : u≤1)
    (eqn : h=(a+u)/10) : h=0 := by omega

private theorem large_high (a u h : Nat) (lower : 10≤a) (upper : a≤18)
    (bit : u≤1) (eqn : h=(a+u)/10) : h=1 := by omega

private theorem double_from_small (s e m : Nat) (small : s+e≤9)
    (step : m=(s+e)%10+s%10) : m=2*s+e := by
  have sumSmall : s+e<10 := by omega
  have sSmall : s<10 := by omega
  rw [Nat.mod_eq_of_lt sumSmall,Nat.mod_eq_of_lt sSmall] at step
  omega

private theorem doubled_lower (b s e m : Nat) (lower : 5+b≤s)
    (step : m=2*s+e) : 10+2*b≤m := by omega

private theorem row_fourteen_update (b m y : Nat) (bit : b≤1)
    (lower : 10+2*b≤m) (upper : m≤18)
    (step : y=(15+2*b+1)%10+(m+1)%10) : y+3=m+2*b := by
  have first : (15+2*b+1)%10=6+2*b := by
    clear step
    omega
  have second := remainder_one (m+1) (by omega) (by omega)
  rw [first] at step
  omega

private theorem tail_lower (b m y f : Nat) (bit : f≤1)
    (low : 10≤y+f) (step : y+3=m+2*b) : 12≤m+2*b := by omega

private theorem absolute_lower (b s e m : Nat) (_bitb : b≤1) (bite : e≤1)
    (lower : 10+2*b≤m) (tail : 12≤m+2*b) (step : m=2*s+e) :
    12≤m ∧ 6≤s := by
  have absolute : 12≤m := by
    by_cases zero : b=0
    · omega
    · omega
  exact ⟨absolute,by omega⟩

/-- Shared interface: both later modes may supply this same lower bound.
Every additional depth-eleven law remains in explicit Boundary. -/
theorem later_tail_propagation_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (tail : Query22C0NineTailRefinement.Refinement A L H)
    (lower : 5+L 18 7≤A 13 11) : LaterTailPorts A L H := by
  have bitb := (r.bounds 18 (by decide) 7).2.1
  have high1310 : H 13 10=(A 13 10+H 13 9)/10 :=
    r.high 13 (by decide) 10 (by decide) (by decide)
  have h1310 : H 13 10=0 :=
    small_high (7+L 18 7) 1 (H 13 10) (by omega) (by decide)
      (by simpa only [tail.tenth13,tail.high139] using high1310)
  have low1310 : L 13 10=(A 13 11+L 13 11)/10 :=
    extra.low10 13 (by decide)
  have small13 : A 13 11+L 13 11≤9 :=
    (decimal_band (A 13 11+L 13 11) 0
      (by simpa only [tail.low13] using low1310)).2
  have odd1311 : A 14 11=(A 13 11+L 13 11)%10+(A 13 11+H 13 10)%10 :=
    extra.odd11 13 (by decide) (by decide)
  have mform : A 14 11=2*A 13 11+L 13 11 :=
    double_from_small (A 13 11) (L 13 11) (A 14 11) small13
      (by simpa only [h1310,Nat.add_zero] using odd1311)
  have lower14 : 10+2*L 18 7≤A 14 11 :=
    doubled_lower (L 18 7) (A 13 11) (L 13 11) (A 14 11) lower mform
  have low1410 : L 14 10=(A 14 11+L 14 11)/10 :=
    extra.low10 14 (by decide)
  have l1410 : L 14 10=1 :=
    large_high (A 14 11) (L 14 11) (L 14 10) (by omega)
      (r.bounds 14 (by decide) 11).1 (r.bounds 14 (by decide) 11).2.1 low1410
  have high1410 : H 14 10=(A 14 10+H 14 9)/10 :=
    r.high 14 (by decide) 10 (by decide) (by decide)
  have h1410 : H 14 10=1 :=
    large_high (15+2*L 18 7) 0 (H 14 10) (by omega) (by omega)
      (by decide) (by simpa only [tail.tenth14,tail.high149] using high1410)
  have even1410 : A 15 10=(A 14 10+L 14 10)%10+(A 14 11+H 14 10)%10 :=
    r.even 14 (by decide) (by decide) 10 (by decide) (by decide)
  have yform : A 15 10+3=A 14 11+2*L 18 7 :=
    row_fourteen_update (L 18 7) (A 14 11) (A 15 10) bitb lower14
      (r.bounds 14 (by decide) 11).1
      (by simpa only [tail.tenth14,l1410,h1410] using even1410)
  have low159 : L 15 9=(A 15 10+L 15 10)/10 :=
    r.low 15 (by decide) 9 (by decide) (by decide)
  have band15 : 10≤A 15 10+L 15 10 ∧ A 15 10+L 15 10≤19 :=
    decimal_band (A 15 10+L 15 10) 1 (by simpa only [tail.low15] using low159)
  have high159 : H 15 9=(A 15 9+H 15 8)/10 :=
    r.high 15 (by decide) 9 (by decide) (by decide)
  have h159 : H 15 9=0 :=
    small_high (5+2*L 18 7) 1 (H 15 9) (by omega) (by decide)
      (by simpa only [tail.ninth15,tail.high158] using high159)
  have odd1510 : A 16 10=(A 15 10+L 15 10)%10+(A 15 10+H 15 9)%10 :=
    r.odd 15 (by decide) (by decide) 10 (by decide) (by decide)
  have zform : A 16 10=(A 15 10+L 15 10)%10+(A 15 10)%10 := by
    simpa only [h159,Nat.add_zero] using odd1510
  have low169 : L 16 9=(A 16 10+L 16 10)/10 :=
    r.low 16 (by decide) 9 (by decide) (by decide)
  have tailLower : 12≤A 14 11+2*L 18 7 :=
    tail_lower (L 18 7) (A 14 11) (A 15 10) (L 15 10)
      (r.bounds 15 (by decide) 10).2.1 band15.1 yform
  have absolute := absolute_lower (L 18 7) (A 13 11) (L 13 11) (A 14 11)
    bitb (r.bounds 13 (by decide) 11).2.1 lower14 tailLower mform
  exact {
    lower13 := lower
    small13 := small13
    high1310 := h1310
    step13 := mform
    lower14 := lower14
    low1410 := l1410
    high1410 := h1410
    step14 := yform
    lower15 := band15.1
    upper15 := band15.2
    high159 := h159
    step15 := zform
    low169 := low169
    lower_tail := tailLower
    lower14_absolute := absolute.1
    lower13_absolute := absolute.2 }

/-- Pure Nat data used only for the new branch intersections. -/
private structure ArithmeticTail (b s e m y f z d t q : Nat) : Prop where
  bitb : b≤1
  bite : e≤1
  bitf : f≤1
  bitd : d≤1
  bitt : t≤1
  lower : 5+b≤s
  small : s+e≤9
  coefficient : m=2*s+e
  boundm : m≤18
  step14 : y+3=m+2*b
  lower15 : 10≤y+f
  upper15 : y+f≤19
  step15 : z=(y+f)%10+y%10
  boundz : z≤18
  low16 : d=(z+t)/10
  step16 : q=2+4*b+d+(z+1)%10

private theorem row_fifteen_modes (y f z : Nat) (bit : f≤1)
    (lower : 10≤y+f) (upper : y+f≤19)
    (step : z=(y+f)%10+y%10) :
    (y=9 ∧ f=1 ∧ z=9) ∨ (10≤y ∧ z+20=2*y+f) := by
  by_cases nine : y=9
  · have one : f=1 := by omega
    exact Or.inl ⟨nine,one,by simpa only [nine,one] using step⟩
  · have large : 10≤y := by omega
    have sumRem := remainder_one (y+f) lower upper
    have yRem := remainder_one y large (by omega)
    exact Or.inr ⟨large,by omega⟩

private theorem row_sixteen_modes (b z d t q : Nat) (bitt : t≤1)
    (bound : z≤18) (low : d=(z+t)/10)
    (step : q=2+4*b+d+(z+1)%10) :
    (z≤8 ∧ d=0 ∧ q=3+4*b+z) ∨
    (z=9 ∧ d=t ∧ q=2+4*b+d) ∨
    (10≤z ∧ d=1 ∧ q+6=4*b+z) := by
  by_cases small : z≤8
  · have dzero : d=0 := by omega
    have rem : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    exact Or.inl ⟨small,dzero,by omega⟩
  · by_cases nine : z=9
    · have same : d=t := by omega
      exact Or.inr (Or.inl ⟨nine,same,by simpa only [nine,Nat.add_zero] using step⟩)
    · have large : 10≤z := by omega
      have done : d=1 := by omega
      have rem := remainder_one (z+1) (by omega) (by omega)
      exact Or.inr (Or.inr ⟨large,done,by omega⟩)

private theorem zero_zero_intersection (s e m y f z d t q : Nat)
    (p : ArithmeticTail 0 s e m y f z d t q) (zero : d=0) (nine : z=9) :
    t=0 ∧ ((s=6 ∧ e=0 ∧ y=9 ∧ f=1) ∨
      (s=8 ∧ e=1 ∧ y=14 ∧ f=1)) := by
  rcases p with ⟨_bb,be,bf,_bd,bt,_lower,_small,meq,_bm,yeq,lo,hi,step,_bz,low,_next⟩
  have tzero : t=0 := by omega
  have modes := row_fifteen_modes y f z bf lo hi step
  refine ⟨tzero,?_⟩
  rcases modes with ⟨yy,ff,_zz⟩ | ⟨_large,linear⟩
  · exact Or.inl ⟨by omega,by omega,yy,ff⟩
  · exact Or.inr ⟨by omega,by omega,by omega,by omega⟩

private theorem zero_one_intersection (s e m y f z d t q : Nat)
    (p : ArithmeticTail 0 s e m y f z d t q) (choice : q=5 ∨ q=6) :
    (s=7 ∧ e=0 ∧ y=11 ∧ d=0 ∧ z=2+f ∧ q=5+f) ∨
    (s=9 ∧ e=0 ∧ y=15 ∧ f=1 ∧ d=1 ∧ z=11 ∧ q=5) := by
  rcases p with ⟨_bb,be,bf,bd,bt,lower,small,meq,_bm,yeq,lo,hi,step,bz,low,next⟩
  have first := row_fifteen_modes y f z bf lo hi step
  have second := row_sixteen_modes 0 z d t q bt bz low next
  rcases first with ⟨_yy,_ff,zz⟩ | ⟨_large,linear⟩
  · rcases second with ⟨_small,_d,qform⟩ | ⟨_z,_d,qform⟩ | ⟨_large,_d,qform⟩ <;> omega
  · rcases second with ⟨_small,dzero,qform⟩ | ⟨zz,_d,qform⟩ | ⟨_large,done,qform⟩
    · exact Or.inl ⟨by omega,by omega,by omega,dzero,by omega,by omega⟩
    · omega
    · exact Or.inr ⟨by omega,by omega,by omega,by omega,done,by omega,by omega⟩

private theorem one_linear (s e m y f z d t q : Nat)
    (p : ArithmeticTail 1 s e m y f z d t q) :
    z+22=4*s+2*e+f := by
  rcases p with ⟨_bb,_be,bf,_bd,_bt,lower,_small,meq,_bm,yeq,lo,hi,step,_bz,_low,_next⟩
  have modes := row_fifteen_modes y f z bf lo hi step
  rcases modes with ⟨yy,_ff,_zz⟩ | ⟨_large,linear⟩ <;> omega

private theorem one_zero_intersection (s e m y f z d t q : Nat)
    (p : ArithmeticTail 1 s e m y f z d t q)
    (choice : q=9 ∨ q=14 ∨ (10≤q ∧ q≤12)) :
    (s=6 ∧ d=0 ∧ q=9+2*e+f) ∨
    (s=7 ∧ e=0 ∧ f=1 ∧ d=0 ∧ q=14) ∨
    (s=8 ∧ d=1 ∧ 1≤2*e+f ∧ q=8+2*e+f) ∨
    (s=9 ∧ e=0 ∧ f=0 ∧ d=1 ∧ q=12) := by
  have linear := one_linear s e m y f z d t q p
  rcases p with ⟨_bb,be,bf,bd,bt,lower,small,_meq,_bm,_yeq,_lo,_hi,_step,bz,low,next⟩
  have modes := row_sixteen_modes 1 z d t q bt bz low next
  rcases modes with ⟨_small,dzero,qform⟩ | ⟨_nine,_d,qform⟩ | ⟨_large,done,qform⟩
  · by_cases fourteen : q=14
    · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,dzero,fourteen⟩)
    · exact Or.inl ⟨by omega,dzero,by omega⟩
  · omega
  · by_cases nine : s=9
    · exact Or.inr (Or.inr (Or.inr ⟨nine,by omega,by omega,done,by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,done,by omega,by omega⟩))

private theorem one_one_intersection (s e m y f z d t q : Nat)
    (p : ArithmeticTail 1 s e m y f z d t q)
    (choice : q=9 ∨ q=14 ∨ q=15 ∨ q=16) :
    (s=6 ∧ e=0 ∧ f=0 ∧ d=0 ∧ q=9) ∨
    (s=8 ∧ e=0 ∧ f=1 ∧ d=1 ∧ q=9) ∨
    (s=7 ∧ e+f=1 ∧ d=0 ∧ q=14+e) := by
  have linear := one_linear s e m y f z d t q p
  rcases p with ⟨_bb,be,bf,bd,bt,lower,small,_meq,_bm,_yeq,_lo,_hi,_step,bz,low,next⟩
  have modes := row_sixteen_modes 1 z d t q bt bz low next
  rcases modes with ⟨_small,dzero,qform⟩ | ⟨_nine,_d,qform⟩ | ⟨_large,done,qform⟩
  · by_cases nine : q=9
    · exact Or.inl ⟨by omega,by omega,by omega,dzero,nine⟩
    · exact Or.inr (Or.inr ⟨by omega,by omega,dzero,by omega⟩)
  · omega
  · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,done,by omega⟩)

def ZeroZeroModes (A L : Nat → Nat → Nat) : Prop :=
  L 16 9=0 ∧ A 16 10=9 ∧ L 16 10=0 ∧ A 17 9=2 ∧
  ((A 13 11=6 ∧ L 13 11=0 ∧ A 15 10=9 ∧ L 15 10=1) ∨
   (A 13 11=8 ∧ L 13 11=1 ∧ A 15 10=14 ∧ L 15 10=1))

def ZeroOneModes (A L : Nat → Nat → Nat) : Prop :=
  (A 13 11=7 ∧ L 13 11=0 ∧ A 15 10=11 ∧ L 16 9=0 ∧
    A 16 10=2+L 15 10 ∧ A 17 9=5+L 15 10) ∨
  (A 13 11=9 ∧ L 13 11=0 ∧ A 15 10=15 ∧ L 15 10=1 ∧
    L 16 9=1 ∧ A 16 10=11 ∧ A 17 9=5)

def OneZeroModes (A L : Nat → Nat → Nat) : Prop :=
  (A 13 11=6 ∧ L 16 9=0 ∧ A 17 9=9+2*L 13 11+L 15 10) ∨
  (A 13 11=7 ∧ L 13 11=0 ∧ L 15 10=1 ∧ L 16 9=0 ∧ A 17 9=14) ∨
  (A 13 11=8 ∧ L 16 9=1 ∧ 1≤2*L 13 11+L 15 10 ∧
    A 17 9=8+2*L 13 11+L 15 10) ∨
  (A 13 11=9 ∧ L 13 11=0 ∧ L 15 10=0 ∧ L 16 9=1 ∧ A 17 9=12)

def OneOneModes (A L : Nat → Nat → Nat) : Prop :=
  (A 13 11=6 ∧ L 13 11=0 ∧ L 15 10=0 ∧ L 16 9=0 ∧ A 17 9=9) ∨
  (A 13 11=8 ∧ L 13 11=0 ∧ L 15 10=1 ∧ L 16 9=1 ∧ A 17 9=9) ∨
  (A 13 11=7 ∧ L 13 11+L 15 10=1 ∧ L 16 9=0 ∧ A 17 9=14+L 13 11)

def LaterNinthModes (A L : Nat → Nat → Nat) : Prop :=
  (L 18 7=0 ∧ L 18 8=0 ∧ ZeroZeroModes A L) ∨
  (L 18 7=0 ∧ L 18 8=1 ∧ ZeroOneModes A L) ∨
  (L 18 7=1 ∧ L 18 8=0 ∧ OneZeroModes A L) ∨
  (L 18 7=1 ∧ L 18 8=1 ∧ OneOneModes A L)

structure LaterTailIntersection (A L H : Nat → Nat → Nat) : Prop where
  ports : LaterTailPorts A L H
  ninth : ShiftedNinth A L H
  modes : LaterNinthModes A L

private theorem one_zero_shape {A L H : Nat → Nat → Nat}
    (p : Query22NinthDepthBoundaryProfile.OneZeroProfile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)) :
    A 17 9=9 ∨ A 17 9=14 ∨ (10≤A 17 9 ∧ A 17 9≤12) := by
  rcases p with ⟨special,_rest⟩ | ⟨regular,_rest⟩
  · rcases special with ⟨nine,_rest⟩ | ⟨fourteen,_rest⟩
    · exact Or.inl nine
    · exact Or.inr (Or.inl fourteen)
  · rcases regular with ten | eleven | ⟨twelve,_low⟩
    · change A 17 9=10 at ten
      exact Or.inr (Or.inr ⟨by omega,by omega⟩)
    · change A 17 9=11 at eleven
      exact Or.inr (Or.inr ⟨by omega,by omega⟩)
    · change A 17 9=12 at twelve
      exact Or.inr (Or.inr ⟨by omega,by omega⟩)

private theorem one_one_shape {A L H : Nat → Nat → Nat}
    (p : Query22NinthDepthBoundaryProfile.OneOneProfile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)) :
    A 17 9=9 ∨ A 17 9=14 ∨ A 17 9=15 ∨ A 17 9=16 := by
  rcases p with ⟨special,_rest⟩ | ⟨regular,_rest⟩
  · rcases special with ⟨nine,_rest⟩ | ⟨fourteen,_rest⟩
    · exact Or.inl nine
    · exact Or.inr (Or.inl fourteen)
  · rcases regular with fifteen | sixteen
    · exact Or.inr (Or.inr (Or.inl fifteen))
    · exact Or.inr (Or.inr (Or.inr sixteen))

/-- Intersect the new ports with all four actual shifted12 Ninth branches.
The complete supplied Ninth profile is retained, not merely RowFourNinth. -/
theorem later_tail_ninth_intersection_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (ports : LaterTailPorts A L H)
    (full : ShiftedNinth A L H) : LaterTailIntersection A L H := by
  have next : A 17 9=2+4*L 18 7+L 16 9+(A 16 10+1)%10 := full.1.2.2.1
  have data : ArithmeticTail (L 18 7) (A 13 11) (L 13 11) (A 14 11)
      (A 15 10) (L 15 10) (A 16 10) (L 16 9) (L 16 10) (A 17 9) := {
    bitb := (r.bounds 18 (by decide) 7).2.1
    bite := (r.bounds 13 (by decide) 11).2.1
    bitf := (r.bounds 15 (by decide) 10).2.1
    bitd := (r.bounds 16 (by decide) 9).2.1
    bitt := (r.bounds 16 (by decide) 10).2.1
    lower := ports.lower13
    small := ports.small13
    coefficient := ports.step13
    boundm := (r.bounds 14 (by decide) 11).1
    step14 := ports.step14
    lower15 := ports.lower15
    upper15 := ports.upper15
    step15 := ports.step15
    boundz := (r.bounds 16 (by decide) 10).1
    low16 := ports.low169
    step16 := next }
  have kept := full
  rcases full.2.2 with ⟨b,c,old⟩ | ⟨b,c,old⟩ | ⟨b,c,old⟩ | ⟨b,c,old⟩
  · have dzero : L 16 9=0 := old.2.2.2.2.2.1
    have znine : A 16 10=9 := old.2.2.2.2.2.2.1
    have qtwo : A 17 9=2 := old.1
    have answer := zero_zero_intersection
      (A 13 11) (L 13 11) (A 14 11) (A 15 10) (L 15 10)
      (A 16 10) (L 16 9) (L 16 10) (A 17 9)
      (by simpa only [b] using data) dzero znine
    exact ⟨ports,kept,Or.inl ⟨b,c,dzero,znine,answer.1,qtwo,answer.2⟩⟩
  · have choices : A 17 9=5 ∨ A 17 9=6 := old.1
    have answer := zero_one_intersection
      (A 13 11) (L 13 11) (A 14 11) (A 15 10) (L 15 10)
      (A 16 10) (L 16 9) (L 16 10) (A 17 9)
      (by simpa only [b] using data) choices
    exact ⟨ports,kept,Or.inr (Or.inl ⟨b,c,answer⟩)⟩
  · have answer := one_zero_intersection
      (A 13 11) (L 13 11) (A 14 11) (A 15 10) (L 15 10)
      (A 16 10) (L 16 9) (L 16 10) (A 17 9)
      (by simpa only [b] using data) (one_zero_shape old)
    exact ⟨ports,kept,Or.inr (Or.inr (Or.inl ⟨b,c,answer⟩))⟩
  · have answer := one_one_intersection
      (A 13 11) (L 13 11) (A 14 11) (A 15 10) (L 15 10)
      (A 16 10) (L 16 9) (L 16 10) (A 17 9)
      (by simpa only [b] using data) (one_one_shape old)
    exact ⟨ports,kept,Or.inr (Or.inr (Or.inr ⟨b,c,answer⟩))⟩

#print axioms UniformSixRelaxationProbe.Query22C0LaterTailPropagation.later_tail_propagation_core
#print axioms UniformSixRelaxationProbe.Query22C0LaterTailPropagation.later_tail_ninth_intersection_core
end UniformSixRelaxationProbe.Query22C0LaterTailPropagation
