import P196.UniformSixRelaxationProbe.Query22C0OneOneSeamProjection

/-! Necessary successors of the actual M12/b1/c0 branch. The complete
same-array survivor and seam profiles remain attached. No selected finite
witness, new observation, depth-twelve update or periodicity is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0TwelveSuccessor
open Query22ThirdObservedLapTenthRules Query22C0LaterTailPropagation
open Query22C0SurvivorSeamIntersection Query22C0OneOneSeamProjection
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

def OuterPairs (v j q : Nat) : Prop :=
  (j=0 ∧ ((q≤8 ∧ q+3=v) ∨ (9≤q ∧ q=v+7))) ∨
  (j=1 ∧ ((q≤8 ∧ q+4=v) ∨ (9≤q ∧ q=v+6)))

private theorem outer_pairs (v j q : Nat) (bit : j≤1) (bound : q≤18)
    (step : v=(12+j)%10+(q+1)%10) : OuterPairs v j q := by
  have first := remainder_one (12+j) (by omega) (by omega)
  unfold OuterPairs
  by_cases zero : j=0
  · refine Or.inl ⟨zero,?_⟩
    by_cases small : q≤8
    · have last : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inl ⟨small,by omega⟩
    · have last := remainder_one (q+1) (by omega) (by omega)
      exact Or.inr ⟨by omega,by omega⟩
  · have one : j=1 := by omega
    refine Or.inr ⟨one,?_⟩
    by_cases small : q≤8
    · have last : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inl ⟨small,by omega⟩
    · have last := remainder_one (q+1) (by omega) (by omega)
      exact Or.inr ⟨by omega,by omega⟩

def InitialRelation (v t w u y : Nat) : Prop :=
  (v=9 ∧ t=1 ∧ w=0 ∧ u=0 ∧ y=3) ∨
  (10≤v ∧ v≤12 ∧ w+19=2*v+t ∧ u=0 ∧ y=3+w)

private theorem initial_relation (v t w e u y : Nat)
    (upper : v≤12) (bitt : t≤1) (bite : e≤1)
    (band15 : 10≤v+t ∧ v+t≤19)
    (step15 : w=(v+t)%10+(v+1)%10)
    (low16 : u=(w+e)/10) (step16 : y=(3+u)%10+w%10) :
    InitialRelation v t w u y := by
  unfold InitialRelation
  by_cases nine : v=9
  · have tone : t=1 := by omega
    have wzero : w=0 := by simpa only [nine,tone] using step15
    have band := decimal_band (w+e) u low16
    have uzero : u=0 := by omega
    have ythree : y=3 := by simpa only [wzero,uzero] using step16
    exact Or.inl ⟨nine,tone,wzero,uzero,ythree⟩
  · have ten : 10≤v := by omega
    have first := remainder_one (v+t) band15.1 band15.2
    have second := remainder_one (v+1) (by omega) (by omega)
    have balance : w+19=2*v+t := by omega
    have wsmall : w≤6 := by omega
    have band := decimal_band (w+e) u low16
    have uzero : u=0 := by omega
    have remw : w%10=w := Nat.mod_eq_of_lt (by omega)
    have yform : y=3+w := by simpa only [uzero,remw] using step16
    exact Or.inr ⟨ten,upper,balance,uzero,yform⟩

private theorem initial_y_range (v t w u y : Nat) (bitt : t≤1)
    (initial : InitialRelation v t w u y) : 3≤y ∧ y≤9 := by
  rcases initial with edge | ordinary <;> constructor <;> omega

/-- The row21 inlet retains all actual bits B,j,F jointly. -/
def TailScalarCases (q j k B p _T a F : Nat) : Prop :=
  (q=3 ∧ j=1 ∧ B=1 ∧ F=1 ∧ k=7 ∧ p=0 ∧ a=9) ∨
  (q=4 ∧ j=0 ∧ k=8 ∧ p=0 ∧ a=9+B ∧ 1≤B+F) ∨
  (q=8 ∧ k=16+j ∧ p=1 ∧ a=8+j+B ∧ 2≤j+B+F) ∨
  (q=9 ∧ j=0 ∧ k=18 ∧ p=1 ∧ a=10+B)

private theorem scalar_tail (q j k B p T a F : Nat)
    (bitj : j≤1) (bitB : B≤1) (bitT : T≤1) (bitF : F≤1)
    (small19 : q+j≤9) (step19 : k=(q+j)%10+q%10)
    (low20 : p=(k+T)/10)
    (step20 : a=(10+B+p)%10+(k+1)%10) (large21 : 10≤a+F) :
    TailScalarCases q j k B p T a F := by
  have first19 : (q+j)%10=q+j := Nat.mod_eq_of_lt (by omega)
  have second19 : q%10=q := Nat.mod_eq_of_lt (by omega)
  have kform : k=2*q+j := by rw [first19,second19] at step19; omega
  have kupper : k≤18 := by omega
  have band20 := decimal_band (k+T) p low20
  have pbit : p≤1 := by omega
  have first20 := remainder_one (10+B+p) (by omega) (by omega)
  have qchoices : q=3 ∨ q=4 ∨ q=8 ∨ q=9 := by
    by_cases small : k≤8
    · have pzero : p=0 := by omega
      have second20 : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
      rw [second20] at step20
      have lower : 7≤k := by omega
      omega
    · by_cases nine : k=9
      · have second20 : (k+1)%10=0 := by simpa only [nine]
        rw [second20] at step20
        omega
      · have ten : 10≤k := by omega
        have pone : p=1 := by omega
        have second20 := remainder_one (k+1) (by omega) (by omega)
        have lower : 16≤k := by omega
        omega
  unfold TailScalarCases
  rcases qchoices with three | four | eight | nine
  · have pzero : p=0 := by omega
    have second20 : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    rw [second20] at step20
    exact Or.inl ⟨three,by omega,by omega,by omega,by omega,pzero,by omega⟩
  · have jzero : j=0 := by
      by_cases zero : j=0
      · exact zero
      · have jone : j=1 := by omega
        have knine : k=9 := by omega
        have second20 : (k+1)%10=0 := by simpa only [knine]
        rw [second20] at step20
        omega
    have keight : k=8 := by omega
    have pzero : p=0 := by omega
    have second20 : (k+1)%10=9 := by simpa only [keight]
    rw [second20] at step20
    exact Or.inr (Or.inl ⟨four,jzero,keight,pzero,by omega,by omega⟩)
  · have kexact : k=16+j := by omega
    have pone : p=1 := by omega
    have second20 := remainder_one (k+1) (by omega) (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨eight,kexact,pone,by omega,by omega⟩))
  · have jzero : j=0 := by omega
    have kexact : k=18 := by omega
    have pone : p=1 := by omega
    have second20 : (k+1)%10=9 := by simpa only [kexact]
    rw [second20] at step20
    exact Or.inr (Or.inr (Or.inr ⟨nine,jzero,kexact,pone,by omega⟩))

private theorem digit_relation (y h z E D q : Nat)
    (small17 : y+h≤9) (boundz : z≤18) (bitE : E≤1) (qsmall : q≤9)
    (step17 : z=(y+h)%10+(y+1)%10)
    (low18 : D=(z+E)/10) (step18 : q=D+z%10) :
    ((D=0 ∧ z≤9 ∧ q=z) ∨ (D=1 ∧ 10≤z ∧ q+9=z)) ∧
    ((y=9 ∧ h=0 ∧ z=9) ∨ (y≤8 ∧ z=2*y+h+1)) ∧
    (z=9 → E=0) := by
  have band18 := decimal_band (z+E) D low18
  have dbit : D≤1 := by omega
  have quotient : (D=0 ∧ z≤9 ∧ q=z) ∨ (D=1 ∧ 10≤z ∧ q+9=z) := by
    by_cases zero : D=0
    · have zsmall : z≤9 := by omega
      have remz : z%10=z := Nat.mod_eq_of_lt (by omega)
      exact Or.inl ⟨zero,zsmall,by rw [remz] at step18; omega⟩
    · have one : D=1 := by omega
      have zlower : 9≤z := by omega
      have not_nine : z≠9 := by
        intro nine
        have impossible : q=10 := by simpa only [one,nine] using step18
        omega
      have zten : 10≤z := by omega
      have remz := remainder_one z zten (by omega)
      exact Or.inr ⟨one,zten,by omega⟩
  have digit : (y=9 ∧ h=0 ∧ z=9) ∨ (y≤8 ∧ z=2*y+h+1) := by
    by_cases nine : y=9
    · have hzero : h=0 := by omega
      exact Or.inl ⟨nine,hzero,by simpa only [nine,hzero] using step17⟩
    · have ysmall : y≤8 := by omega
      have first : (y+h)%10=y+h := Nat.mod_eq_of_lt (by omega)
      have second : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inr ⟨ysmall,by rw [first,second] at step17; omega⟩
  refine ⟨quotient,digit,?_⟩
  intro nine
  rcases quotient with zero | one <;> omega

def TailCases (y h z E D q j k B p _T a F : Nat) : Prop :=
  (q=3 ∧ y=5 ∧ h=1 ∧ z=12 ∧ D=1 ∧ j=1 ∧ B=1 ∧ F=1 ∧
    k=7 ∧ p=0 ∧ a=9) ∨
  (q=4 ∧ y=6 ∧ h=0 ∧ z=13 ∧ D=1 ∧ j=0 ∧ k=8 ∧ p=0 ∧
    a=9+B ∧ 1≤B+F) ∨
  (q=8 ∧ k=16+j ∧ p=1 ∧ a=8+j+B ∧ 2≤j+B+F ∧
    ((y=3 ∧ h=1 ∧ z=8 ∧ D=0) ∨ (y=8 ∧ h=0 ∧ z=17 ∧ D=1))) ∨
  (q=9 ∧ j=0 ∧ k=18 ∧ p=1 ∧ a=10+B ∧
    ((y=4 ∧ h=0 ∧ z=9 ∧ D=0) ∨ (y=9 ∧ h=0 ∧ z=9 ∧ D=0) ∨
      (y=8 ∧ h=1 ∧ z=18 ∧ D=1)) ∧ (z=9 → E=0))

private theorem tail_cases (y h z E D q j k B p T a F : Nat)
    (ylower : 3≤y) (bith : h≤1) (boundz : z≤18) (bitE : E≤1)
    (bitj : j≤1) (bitB : B≤1) (bitT : T≤1) (bitF : F≤1)
    (small17 : y+h≤9) (step17 : z=(y+h)%10+(y+1)%10)
    (low18 : D=(z+E)/10) (step18 : q=D+z%10)
    (small19 : q+j≤9) (step19 : k=(q+j)%10+q%10)
    (low20 : p=(k+T)/10)
    (step20 : a=(10+B+p)%10+(k+1)%10) (large21 : 10≤a+F) :
    TailCases y h z E D q j k B p T a F := by
  have scalars := scalar_tail q j k B p T a F bitj bitB bitT bitF
    small19 step19 low20 step20 large21
  obtain ⟨quotient,digit,at_nine⟩ := digit_relation y h z E D q
    small17 boundz bitE (by omega) step17 low18 step18
  unfold TailCases
  rcases scalars with three | four | eight | nine
  · have preimage : y=5 ∧ h=1 ∧ z=12 ∧ D=1 := by
      rcases quotient with zero | one <;> rcases digit with edge | ordinary <;> omega
    exact Or.inl ⟨three.1,preimage.1,preimage.2.1,preimage.2.2.1,
      preimage.2.2.2,three.2⟩
  · have preimage : y=6 ∧ h=0 ∧ z=13 ∧ D=1 := by
      rcases quotient with zero | one <;> rcases digit with edge | ordinary <;> omega
    exact Or.inr (Or.inl ⟨four.1,preimage.1,preimage.2.1,preimage.2.2.1,
      preimage.2.2.2,four.2⟩)
  · have preimage : (y=3 ∧ h=1 ∧ z=8 ∧ D=0) ∨ (y=8 ∧ h=0 ∧ z=17 ∧ D=1) := by
      rcases quotient with zero | one <;> rcases digit with edge | ordinary <;> omega
    exact Or.inr (Or.inr (Or.inl
      ⟨eight.1,eight.2.1,eight.2.2.1,eight.2.2.2.1,eight.2.2.2.2,preimage⟩))
  · have preimage : (y=4 ∧ h=0 ∧ z=9 ∧ D=0) ∨
        (y=9 ∧ h=0 ∧ z=9 ∧ D=0) ∨ (y=8 ∧ h=1 ∧ z=18 ∧ D=1) := by
      rcases quotient with zero | one <;> rcases digit with edge | ordinary <;> omega
    exact Or.inr (Or.inr (Or.inr
      ⟨nine.1,nine.2.1,nine.2.2.1,nine.2.2.2.1,nine.2.2.2.2,preimage,at_nine⟩))

def InitialFibres (v t w u y : Nat) : Prop :=
  (v=9 ∧ t=1 ∧ w=0 ∧ u=0 ∧ y=3) ∨
  (v=10 ∧ t=0 ∧ w=1 ∧ u=0 ∧ y=4) ∨
  (v=10 ∧ t=1 ∧ w=2 ∧ u=0 ∧ y=5) ∨
  (v=11 ∧ t=0 ∧ w=3 ∧ u=0 ∧ y=6) ∨
  (v=12 ∧ t=0 ∧ w=5 ∧ u=0 ∧ y=8) ∨
  (v=12 ∧ t=1 ∧ w=6 ∧ u=0 ∧ y=9)

private theorem initial_fibres (v t w u y h z E D q j k B p T a F : Nat)
    (bitt : t≤1) (initial : InitialRelation v t w u y)
    (tail : TailCases y h z E D q j k B p T a F) : InitialFibres v t w u y := by
  have choices : y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=8 ∨ y=9 := by
    rcases tail with three | four | eight | nine
    · exact Or.inr (Or.inr (Or.inl three.2.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl four.2.1)))
    · rcases eight.2.2.2.2.2 with first | second <;> omega
    · rcases nine.2.2.2.2.2.1 with first | second | third <;> omega
  unfold InitialFibres
  rcases initial with edge | ordinary
  · exact Or.inl edge
  · rcases choices with h3 | h4 | h5 | h6 | h8 | h9 <;> omega

structure TwelveAnchors (A L H : Nat → Nat → Nat) : Prop where
  mode12 : L 12 10=1
  coefficient1211 : A 12 11=16
  inlet1211 : L 12 11=0
  high1211 : H 12 11=1
  coefficient1212 : A 12 12=9
  coefficient1311 : A 13 11=6
  inlet1311 : L 13 11=0
  coefficient1510 : A 15 10=11
  inlet1510 : L 15 10=1
  coefficient1610 : A 16 10=3
  inlet169 : L 16 9=0
  coefficient179 : A 17 9=10
  inlet179 : L 17 9=0
  high179 : H 17 9=1
  coefficient189 : A 18 9=0
  high189 : H 18 9=0
  coefficient198 : A 19 8=5
  inlet198 : L 19 8=0
  coefficient217 : A 21 7=1
  inlet217 : L 21 7=1
  high1411 : H 14 11=1
  high1510 : H 15 10=1
  high1610 : H 16 10=0
  high198 : H 19 8=0
  coefficient208 : A 20 8=10+H 19 7
  high208 : H 20 8=1

private theorem twelve_anchors {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : NineTailSeamAttachment A L H) (full : ShiftedBoundarySeam A L H)
    (twelve : A 14 11=12) (first : L 18 7=1) (second : L 18 8=0) :
    TwelveAnchors A L H := by
  have ports := original.original.later.intersection.ports
  have bit13 : L 13 11≤1 := (r.bounds 13 (by decide) 11).2.1
  have balance := ports.step13
  rw [twelve] at balance
  have coefficient1311 : A 13 11=6 := by omega
  have inlet1311 : L 13 11=0 := by omega
  have high_layer : Query22C0KOneNinthIntersection.KOneProfile A L H := by
    rcases original.original.later.layers with low | high
    · have lower := low.lower13
      rw [first,coefficient1311] at lower
      omega
    · exact high
  have coefficient1211 : A 12 11=16 := by
    simpa only [first] using high_layer.eleventh12
  have row12 := high_layer.row12
  rw [first,coefficient1311] at row12
  have inlet1211 : L 12 11=0 := by omega
  have bound1212 : A 12 12≤18 := (r.bounds 12 (by decide) 12).1
  have coefficient1212 : A 12 12=9 := by omega
  have coefficient1510 : A 15 10=11 := by
    have step := ports.step14
    rw [twelve,first] at step
    omega
  have bit15 : L 15 10≤1 := (r.bounds 15 (by decide) 10).2.1
  have coefficient1610_form : A 16 10=2+L 15 10 := by
    have step := ports.step15
    rw [coefficient1510] at step
    have rem : (11+L 15 10)%10=1+L 15 10 := by omega
    rw [rem] at step
    omega
  have inlet169 : L 16 9=0 := by
    have bit : L 16 10≤1 := (r.bounds 16 (by decide) 10).2.1
    have band := decimal_band (A 16 10+L 16 10) (L 16 9) ports.low169
    omega
  have row4 : A 17 9=2+4*L 18 7+L 16 9+(A 16 10+1)%10 :=
    full.1.1.2.2.1
  have coefficient179_form : A 17 9=9+L 15 10 := by
    have rem : (A 16 10+1)%10=A 16 10+1 := Nat.mod_eq_of_lt (by omega)
    rw [first,inlet169,rem] at row4
    omega
  have actual : ShiftedOneZeroCases A L ∧ H 17 9=1 ∧ H 18 9=0 := by
    rcases full.2.2 with zero | middle | one
    · have contrary : L 18 7=0 := zero.1
      omega
    · exact middle.2.2
    · have contrary : L 18 8=1 := one.2.1
      omega
  have choice : A 17 9=10 ∨ A 17 9=11 := by
    rcases actual.1 with ten | eleven | eleven
    · exact Or.inl ten.1
    · exact Or.inr eleven.1
    · exact Or.inr eleven.1
  have inlet1510 : L 15 10=1 := by
    rcases choice with ten | eleven <;> omega
  have coefficient1610 : A 16 10=3 := by omega
  have coefficient179 : A 17 9=10 := by omega
  have seam : L 17 9=0 ∧ A 18 9=0 ∧ A 19 8=5 := by
    rcases actual.1 with ten | eleven | eleven
    · exact ten.2
    · have contrary : A 17 9=11 := eleven.1
      omega
    · have contrary : A 17 9=11 := eleven.1
      omega
  have later : L 19 8=0 ∧ A 21 7=1 ∧ L 21 7=1 := by
    rcases full.2.1 with five | seven | eight
    · exact ⟨five.2.1,five.2.2.1,five.2.2.2.1⟩
    · have contrary : A 19 8=7 := seven.1
      have five := seam.2.2
      omega
    · have contrary : A 19 8=8 := eight.1
      have five := seam.2.2
      omega
  have high14 : H 14 11=(A 14 11+H 14 10)/10 := extra.high11 14 (by decide)
  have high1411 : H 14 11=1 := by
    simpa only [twelve,ports.high1410] using high14
  have high15 : H 15 10=(A 15 10+H 15 9)/10 :=
    r.high 15 (by decide) 10 (by decide) (by decide)
  have high1510 : H 15 10=1 := by
    simpa only [coefficient1510,ports.high159] using high15
  have high16 : H 16 10=(A 16 10+H 16 9)/10 :=
    r.high 16 (by decide) 10 (by decide) (by decide)
  have high1610 : H 16 10=0 := by
    have bit : H 16 9≤1 := (r.bounds 16 (by decide) 9).2.2
    have band := decimal_band (A 16 10+H 16 9) (H 16 10) high16
    omega
  have high19 : H 19 8=(A 19 8+H 19 7)/10 :=
    r.high 19 (by decide) 8 (by decide) (by decide)
  have bit197 : H 19 7≤1 := (r.bounds 19 (by decide) 7).2.2
  have coefficient198 : A 19 8=5 := seam.2.2
  have high198 : H 19 8=0 := by
    have band := decimal_band (A 19 8+H 19 7) (H 19 8) high19
    omega
  have odd19 : A 20 8=(A 19 8+L 19 8)%10+(A 19 8+H 19 7)%10 :=
    r.odd 19 (by decide) (by decide) 8 (by decide) (by decide)
  have second19 : (A 19 8+H 19 7)%10=A 19 8+H 19 7 :=
    Nat.mod_eq_of_lt (by omega)
  have coefficient208 : A 20 8=10+H 19 7 := by
    rw [second19,coefficient198,later.1] at odd19
    omega
  have high20 : H 20 8=(A 20 8+H 20 7)/10 :=
    r.high 20 (by decide) 8 (by decide) (by decide)
  have high208 : H 20 8=1 := by
    have bit : H 20 7≤1 := (r.bounds 20 (by decide) 7).2.2
    have band := decimal_band (A 20 8+H 20 7) (H 20 8) high20
    omega
  exact ⟨high_layer.inlet12,coefficient1211,inlet1211,high_layer.high1211,
    coefficient1212,coefficient1311,inlet1311,coefficient1510,inlet1510,
    coefficient1610,inlet169,coefficient179,seam.1,actual.2.1,seam.2.1,
    actual.2.2,coefficient198,later.1,later.2.1,later.2.2,high1411,high1510,
    high1610,high198,coefficient208,high208⟩

structure TwelveSuccessorProfile (A L H : Nat → Nat → Nat) : Prop where
  original : NineTailSeamAttachment A L H
  seam : ShiftedBoundarySeam A L H
  selected : A 14 11=12
  first_bit : L 18 7=1
  second_bit : L 18 8=0
  anchors : TwelveAnchors A L H
  initial : InitialRelation (A 15 11) (L 15 11) (A 16 11) (L 16 10) (A 17 10)
  outer_pairs : OuterPairs (A 15 11) (L 14 11) (A 14 12)
  fibres : InitialFibres (A 15 11) (L 15 11) (A 16 11) (L 16 10) (A 17 10)
  tail : TailCases (A 17 10) (L 17 10) (A 18 10) (L 18 10) (L 18 9)
    (A 19 9) (L 19 9) (A 20 9) (H 19 7) (L 20 8) (L 20 9) (A 21 8) (L 21 8)
  excluded_fifteen_pair : ¬(A 15 11=11 ∧ L 15 11=1)

theorem twelve_successor_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : NineTailSeamAttachment A L H) (full : ShiftedBoundarySeam A L H)
    (twelve : A 14 11=12) (first : L 18 7=1) (second : L 18 8=0) :
    TwelveSuccessorProfile A L H := by
  have anchors := twelve_anchors r extra original full twelve first second
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  have outer : A 15 11=(12+L 14 11)%10+(A 14 12+1)%10 := by
    simpa only [twelve,anchors.high1411] using even14
  have bit1411 : L 14 11≤1 := (r.bounds 14 (by decide) 11).2.1
  have vupper : A 15 11≤12 := by
    have rem1 := remainder_one (12+L 14 11) (by omega) (by omega)
    have rem2 : (A 14 12+1)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have pairs := outer_pairs (A 15 11) (L 14 11) (A 14 12)
    bit1411 (r.bounds 14 (by decide) 12).1 outer
  have low15 : L 15 10=(A 15 11+L 15 11)/10 := extra.low10 15 (by decide)
  have band15 : 10≤A 15 11+L 15 11 ∧ A 15 11+L 15 11≤19 := by
    have band := decimal_band (A 15 11+L 15 11) (L 15 10) low15
    rw [anchors.inlet1510] at band
    exact band
  have odd15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+H 15 10)%10 :=
    extra.odd11 15 (by decide) (by decide)
  have step15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+1)%10 := by
    simpa only [anchors.high1510] using odd15
  have low16 : L 16 10=(A 16 11+L 16 11)/10 := extra.low10 16 (by decide)
  have even16 : A 17 10=(A 16 10+L 16 10)%10+(A 16 11+H 16 10)%10 :=
    r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
  have step16 : A 17 10=(3+L 16 10)%10+(A 16 11)%10 := by
    simpa only [anchors.coefficient1610,anchors.high1610,Nat.add_zero] using even16
  have initial := initial_relation (A 15 11) (L 15 11) (A 16 11)
    (L 16 11) (L 16 10) (A 17 10) vupper
    (r.bounds 15 (by decide) 11).2.1 (r.bounds 16 (by decide) 11).2.1
    band15 step15 low16 step16
  have yrange := initial_y_range (A 15 11) (L 15 11) (A 16 11)
    (L 16 10) (A 17 10) (r.bounds 15 (by decide) 11).2.1 initial
  have low17 : L 17 9=(A 17 10+L 17 10)/10 :=
    r.low 17 (by decide) 9 (by decide) (by decide)
  have small17 : A 17 10+L 17 10≤9 := by
    have band := decimal_band (A 17 10+L 17 10) (L 17 9) low17
    rw [anchors.inlet179] at band
    omega
  have odd17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+H 17 9)%10 :=
    r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
  have step17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+1)%10 := by
    simpa only [anchors.high179] using odd17
  have low18 : L 18 9=(A 18 10+L 18 10)/10 :=
    r.low 18 (by decide) 9 (by decide) (by decide)
  have even18 : A 19 9=(A 18 9+L 18 9)%10+(A 18 10+H 18 9)%10 :=
    r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
  have bit189 : L 18 9≤1 := (r.bounds 18 (by decide) 9).2.1
  have rem189 : (L 18 9)%10=L 18 9 := Nat.mod_eq_of_lt (by omega)
  have step18 : A 19 9=L 18 9+(A 18 10)%10 := by
    simpa only [anchors.coefficient189,anchors.high189,Nat.zero_add,
      Nat.add_zero,rem189] using even18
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
  have low20 : L 20 8=(A 20 9+L 20 9)/10 :=
    r.low 20 (by decide) 8 (by decide) (by decide)
  have even20 : A 21 8=(A 20 8+L 20 8)%10+(A 20 9+H 20 8)%10 :=
    r.even 20 (by decide) (by decide) 8 (by decide) (by decide)
  have step20 : A 21 8=(10+H 19 7+L 20 8)%10+(A 20 9+1)%10 := by
    simpa only [anchors.coefficient208,anchors.high208] using even20
  have low21 : L 21 7=(A 21 8+L 21 8)/10 :=
    r.low 21 (by decide) 7 (by decide) (by decide)
  have large21 : 10≤A 21 8+L 21 8 := by
    have band := decimal_band (A 21 8+L 21 8) (L 21 7) low21
    rw [anchors.inlet217] at band
    omega
  have tail := tail_cases (A 17 10) (L 17 10) (A 18 10) (L 18 10) (L 18 9)
    (A 19 9) (L 19 9) (A 20 9) (H 19 7) (L 20 8) (L 20 9) (A 21 8) (L 21 8)
    yrange.1 (r.bounds 17 (by decide) 10).2.1 (r.bounds 18 (by decide) 10).1
    (r.bounds 18 (by decide) 10).2.1 (r.bounds 19 (by decide) 9).2.1
    (r.bounds 19 (by decide) 7).2.2 (r.bounds 20 (by decide) 9).2.1
    (r.bounds 21 (by decide) 8).2.1
    small17 step17 low18 step18 small19 step19 low20 step20 large21
  have fibres := initial_fibres (A 15 11) (L 15 11) (A 16 11) (L 16 10)
    (A 17 10) (L 17 10) (A 18 10) (L 18 10) (L 18 9)
    (A 19 9) (L 19 9) (A 20 9) (H 19 7) (L 20 8) (L 20 9) (A 21 8) (L 21 8)
    (r.bounds 15 (by decide) 11).2.1 initial tail
  refine ⟨original,full,twelve,first,second,anchors,initial,pairs,fibres,tail,?_⟩
  intro incompatible
  rcases fibres with h9 | h10zero | h10one | h11 | h12zero | h12one <;> omega

structure RetainedTwelveProfile (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedOneOneProfile A L H
  twelve : A 14 11=12 → L 18 7=1 → L 18 8=0 → TwelveSuccessorProfile A L H

theorem retained_twelve_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : RetainedOneOneProfile A L H) : RetainedTwelveProfile A L H := by
  refine ⟨original,?_⟩
  intro twelve first second
  rcases original.original.branches with nine | seven
  · exact twelve_successor_core r extra nine original.original.seam twelve first second
  · have contrary : L 18 7=0 := seven.later.original.2.2.2.2.2.1
    omega

theorem observed_twelve_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) :
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedTwelveProfile A L H := by
  obtain ⟨observed,original⟩ := observed_one_one_profile r extra values inlets
  exact ⟨observed,retained_twelve_profile r extra original⟩

#print axioms UniformSixRelaxationProbe.Query22C0TwelveSuccessor.twelve_successor_core
#print axioms UniformSixRelaxationProbe.Query22C0TwelveSuccessor.retained_twelve_profile
#print axioms UniformSixRelaxationProbe.Query22C0TwelveSuccessor.observed_twelve_profile
end UniformSixRelaxationProbe.Query22C0TwelveSuccessor
