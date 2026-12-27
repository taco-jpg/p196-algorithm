import P196.UniformSixRelaxationProbe.Query22C0LowModeResidueProfile

/-! Necessary row-fifteen through row-twenty-one ports for the actual
M=17, L(15,10)=1 arm. Both shifted-seam alternatives and the complete
earlier residue profile are retained. Boundary always concerns the same
arrays; no depth-twelve update or hidden periodicity is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor
open Query22ThirdObservedLapTenthRules Query22C0LowModeResidueProfile
open Query22C0LowModeSeamRefinement Query22C0LaterTailPropagation
open Query22C0SurvivorSeamIntersection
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

private theorem bit_sum_remainder (a b : Nat) (small : a≤8) (bit : b≤1) :
    (a+b)%10=a+b := by
  exact Nat.mod_eq_of_lt (by omega)

private theorem next_seventeen_range (j q v : Nat) (bit : j≤1)
    (step : v=(17+j)%10+(q+1)%10) : 7≤v ∧ v≤17 := by
  have first := remainder_one (17+j) (by omega) (by omega)
  have second : (q+1)%10<10 := Nat.mod_lt _ (by decide)
  constructor <;> omega

def OuterPairs (v j q : Nat) : Prop :=
  (j=0 ∧ ((q≤8 ∧ q+8=v) ∨ (9≤q ∧ q=v+2))) ∨
  (j=1 ∧ ((q≤8 ∧ q+9=v) ∨ (9≤q ∧ q=v+1)))

private theorem outer_pairs (v j q : Nat) (bit : j≤1) (bound : q≤18)
    (step : v=(17+j)%10+(q+1)%10) : OuterPairs v j q := by
  have first := remainder_one (17+j) (by omega) (by omega)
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

/-- Symbolic quotient intervals before either shifted seam is selected. -/
def InitialRelation (v t w e u y : Nat) : Prop :=
  (v=9 ∧ t=1 ∧ w=0 ∧ u=0 ∧ y=4) ∨
  (10≤v ∧ v≤17 ∧ w+19=2*v+t ∧
    ((w≤8 ∧ u=0 ∧ y=w+4) ∨
     (w=9 ∧ u=e ∧ y=3+e) ∨
     (10≤w ∧ w≤16 ∧ u=1 ∧ y+5=w)))

private theorem initial_relation (v t w e u y : Nat)
    (_lower : 7≤v) (upper : v≤17) (bitt : t≤1) (bite : e≤1)
    (band15 : 10≤v+t ∧ v+t≤19)
    (step15 : w=(v+t)%10+(v+1)%10)
    (low16 : u=(w+e)/10)
    (step16 : y=(13+u)%10+(w+1)%10) : InitialRelation v t w e u y := by
  unfold InitialRelation
  by_cases nine : v=9
  · have tone : t=1 := by omega
    have wzero : w=0 := by simpa only [nine,tone] using step15
    have band := decimal_band (w+e) u low16
    have uzero : u=0 := by omega
    have yfour : y=4 := by simpa only [wzero,uzero] using step16
    exact Or.inl ⟨nine,tone,wzero,uzero,yfour⟩
  · have ten : 10≤v := by omega
    have first := remainder_one (v+t) band15.1 band15.2
    have second := remainder_one (v+1) (by omega) (by omega)
    have balance : w+19=2*v+t := by omega
    have wupper : w≤16 := by omega
    have band := decimal_band (w+e) u low16
    refine Or.inr ⟨ten,upper,balance,?_⟩
    by_cases small : w≤8
    · have uzero : u=0 := by omega
      have first16 : (13+u)%10=3 := by simp only [uzero]
      have second16 : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
      have yform : y=w+4 := by rw [first16,second16] at step16; omega
      exact Or.inl ⟨small,uzero,yform⟩
    · by_cases wnine : w=9
      · have ue : u=e := by omega
        have first16 := remainder_one (13+u) (by omega) (by omega)
        have second16 : (w+1)%10=0 := by simp only [wnine]
        have yform : y=3+e := by rw [second16] at step16; omega
        exact Or.inr (Or.inl ⟨wnine,ue,yform⟩)
      · have wten : 10≤w := by omega
        have uone : u=1 := by omega
        have first16 : (13+u)%10=4 := by simp only [uone]
        have second16 := remainder_one (w+1) (by omega) (by omega)
        have yform : y+5=w := by rw [first16] at step16; omega
        exact Or.inr (Or.inr ⟨wten,wupper,uone,yform⟩)

private theorem initial_y_bound (v t w e u y : Nat) (bite : e≤1)
    (relation : InitialRelation v t w e u y) : y≤12 := by
  rcases relation with small | ⟨_lower,_upper,_balance,cases⟩
  · omega
  · rcases cases with small | nine | large <;> omega

def SevenInitialFibres (v t w e u y : Nat) : Prop :=
  (y=3 ∧ v=14 ∧ t=0 ∧ w=9 ∧ e=0 ∧ u=0) ∨
  (y=4 ∧ ((v=9 ∧ t=1 ∧ w=0 ∧ u=0) ∨
    (v=14 ∧ t=0 ∧ w=9 ∧ e=1 ∧ u=1))) ∨
  (y=7 ∧ ((v=11 ∧ t=0 ∧ w=3 ∧ u=0) ∨
    (v=15 ∧ t=1 ∧ w=12 ∧ u=1))) ∨
  (y=8 ∧ ((v=11 ∧ t=1 ∧ w=4 ∧ u=0) ∨
    (v=16 ∧ t=0 ∧ w=13 ∧ u=1))) ∨
  (y=9 ∧ ((v=12 ∧ t=0 ∧ w=5 ∧ u=0) ∨
    (v=16 ∧ t=1 ∧ w=14 ∧ u=1)))

private theorem seven_initial_fibres (v t w e u y : Nat)
    (bitt : t≤1) (bite : e≤1) (relation : InitialRelation v t w e u y)
    (choice : y=3 ∨ y=4 ∨ y=7 ∨ y=8 ∨ y=9) :
    SevenInitialFibres v t w e u y := by
  unfold SevenInitialFibres
  rcases relation with ⟨v9,t1,w0,u0,y4⟩ | ⟨lower,_upper,balance,cases⟩
  · exact Or.inr (Or.inl ⟨y4,Or.inl ⟨v9,t1,w0,u0⟩⟩)
  · rcases cases with ⟨_small,u0,yform⟩ | ⟨w9,ue,yform⟩ | ⟨large,_wupper,u1,yform⟩
    · rcases choice with h3 | h4 | h7 | h8 | h9
      · exfalso; omega
      · exfalso; omega
      · exact Or.inr (Or.inr (Or.inl ⟨h7,
          Or.inl ⟨by omega,by omega,by omega,u0⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h8,
          Or.inl ⟨by omega,by omega,by omega,u0⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h9,
          Or.inl ⟨by omega,by omega,by omega,u0⟩⟩)))
    · rcases choice with h3 | h4 | h7 | h8 | h9
      · exact Or.inl ⟨h3,by omega,by omega,w9,by omega,by omega⟩
      · exact Or.inr (Or.inl ⟨h4,
          Or.inr ⟨by omega,by omega,w9,by omega,by omega⟩⟩)
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
    · rcases choice with h3 | h4 | h7 | h8 | h9
      · exfalso; omega
      · exfalso; omega
      · exact Or.inr (Or.inr (Or.inl ⟨h7,
          Or.inr ⟨by omega,by omega,by omega,u1⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h8,
          Or.inr ⟨by omega,by omega,by omega,u1⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h9,
          Or.inr ⟨by omega,by omega,by omega,u1⟩⟩)))

def EightInitialFibres (v t w u : Nat) : Prop :=
  (v=12 ∧ t=1 ∧ w=6 ∧ u=0) ∨ (v=17 ∧ t=0 ∧ w=15 ∧ u=1)

private theorem eight_initial_fibres (v t w e u y : Nat)
    (bitt : t≤1) (bite : e≤1) (relation : InitialRelation v t w e u y)
    (ten : y=10) : EightInitialFibres v t w u := by
  unfold EightInitialFibres
  rcases relation with small | ⟨lower,_upper,balance,cases⟩
  · exfalso; omega
  · rcases cases with ⟨_small,u0,yform⟩ | nine | ⟨large,_wupper,u1,yform⟩
    · exact Or.inl ⟨by omega,by omega,by omega,u0⟩
    · exfalso; omega
    · exact Or.inr ⟨by omega,by omega,by omega,u1⟩

private theorem seven_q_range (z E D q j k B p T a F : Nat)
    (boundz : z≤18) (bitE : E≤1) (bitj : j≤1) (bitB : B≤1) (bitT : T≤1)
    (low18 : D=(z+E)/10) (step18 : q=2+D+z%10)
    (large19 : 10≤q+j) (step19 : k=(q+j)%10+q%10)
    (low20 : p=(k+T)/10)
    (step20 : a=(15+B+p)%10+(k+1)%10) (small21 : a+F≤9) :
    q=9 ∨ q=10 ∨ q=11 := by
  have band18 := decimal_band (z+E) D low18
  have dbit : D≤1 := by omega
  have remz : z%10<10 := Nat.mod_lt _ (by decide)
  have qrange : 9≤q ∧ q≤12 := by constructor <;> omega
  have not_twelve : q≠12 := by
    intro twelve
    have first19 := remainder_one (q+j) (by omega) (by omega)
    have second19 : q%10=2 := by simp only [twelve]
    have kform : k=4+j := by rw [second19] at step19; omega
    have band20 := decimal_band (k+T) p low20
    have pzero : p=0 := by omega
    have first20 := remainder_one (15+B+p) (by omega) (by omega)
    have second20 : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    rw [second20] at step20
    omega
  omega

private theorem seven_digit_relation (y h z E D q : Nat)
    (small17 : y+h≤9) (boundz : z≤18) (bitE : E≤1) (qsmall : q≤11)
    (step17 : z=(y+h)%10+(y+1)%10)
    (low18 : D=(z+E)/10) (step18 : q=2+D+z%10) :
    ((D=0 ∧ z≤9 ∧ q=z+2) ∨ (D=1 ∧ 10≤z ∧ q+7=z)) ∧
    ((y=9 ∧ h=0 ∧ z=9) ∨ (y≤8 ∧ z=2*y+h+1)) ∧
    (z=9 → E=0) := by
  have band18 := decimal_band (z+E) D low18
  have dbit : D≤1 := by omega
  have quotient : (D=0 ∧ z≤9 ∧ q=z+2) ∨ (D=1 ∧ 10≤z ∧ q+7=z) := by
    by_cases zero : D=0
    · have zsmall : z≤9 := by omega
      have remz : z%10=z := Nat.mod_eq_of_lt (by omega)
      exact Or.inl ⟨zero,zsmall,by rw [remz] at step18; omega⟩
    · have one : D=1 := by omega
      have zlower : 9≤z := by omega
      have not_nine : z≠9 := by
        intro nine
        have impossible : q=12 := by simpa only [one,nine] using step18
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

def SevenTail (y h z E D q j k B p T a F : Nat) : Prop :=
  (q=9 ∧ j=1 ∧ k=9 ∧ p=T ∧ a=5+B+T ∧
    ((y=3 ∧ h=0 ∧ z=7 ∧ D=0) ∨ (y=7 ∧ h=1 ∧ z=16 ∧ D=1))) ∨
  (q=10 ∧ k=j ∧ p=0 ∧ a=6+B+j ∧
    ((y=3 ∧ h=1 ∧ z=8 ∧ D=0) ∨ (y=8 ∧ h=0 ∧ z=17 ∧ D=1))) ∨
  (q=11 ∧ k=2+j ∧ p=0 ∧ a=8+B+j ∧ B+j+F≤1 ∧
    ((y=4 ∧ h=0 ∧ z=9 ∧ D=0) ∨ (y=9 ∧ h=0 ∧ z=9 ∧ D=0) ∨
      (y=8 ∧ h=1 ∧ z=18 ∧ D=1)) ∧ (z=9 → E=0))

private theorem seven_tail (y h z E D q j k B p T a F : Nat)
    (bith : h≤1) (boundz : z≤18) (bitE : E≤1) (bitj : j≤1)
    (bitB : B≤1) (bitT : T≤1)
    (small17 : y+h≤9) (step17 : z=(y+h)%10+(y+1)%10)
    (low18 : D=(z+E)/10) (step18 : q=2+D+z%10)
    (large19 : 10≤q+j) (step19 : k=(q+j)%10+q%10)
    (low20 : p=(k+T)/10)
    (step20 : a=(15+B+p)%10+(k+1)%10) (small21 : a+F≤9) :
    SevenTail y h z E D q j k B p T a F := by
  have range := seven_q_range z E D q j k B p T a F boundz bitE bitj bitB bitT
    low18 step18 large19 step19 low20 step20 small21
  have qsmall : q≤11 := by rcases range with h9 | h10 | h11 <;> omega
  obtain ⟨quotient,digit,at_nine⟩ := seven_digit_relation y h z E D q
    small17 boundz bitE qsmall step17 low18 step18
  unfold SevenTail
  rcases range with nine | ten | eleven
  · have jone : j=1 := by omega
    have knine : k=9 := by simpa only [nine,jone] using step19
    have band20 := decimal_band (k+T) p low20
    have pequal : p=T := by omega
    have first20 := remainder_one (15+B+p) (by omega) (by omega)
    have second20 : (k+1)%10=0 := by simp only [knine]
    have aform : a=5+B+T := by rw [second20] at step20; omega
    have preimage : (y=3 ∧ h=0 ∧ z=7 ∧ D=0) ∨
        (y=7 ∧ h=1 ∧ z=16 ∧ D=1) := by
      rcases quotient with zero | one <;> rcases digit with edge | ordinary <;> omega
    exact Or.inl ⟨nine,jone,knine,pequal,aform,preimage⟩
  · have first19 : (q+j)%10=j := by omega
    have second19 : q%10=0 := by simp only [ten]
    have kequal : k=j := by rw [first19,second19] at step19; omega
    have band20 := decimal_band (k+T) p low20
    have pzero : p=0 := by omega
    have first20 := remainder_one (15+B+p) (by omega) (by omega)
    have second20 : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    have aform : a=6+B+j := by rw [second20] at step20; omega
    have preimage : (y=3 ∧ h=1 ∧ z=8 ∧ D=0) ∨
        (y=8 ∧ h=0 ∧ z=17 ∧ D=1) := by
      rcases quotient with zero | one <;> rcases digit with edge | ordinary <;> omega
    exact Or.inr (Or.inl ⟨ten,kequal,pzero,aform,preimage⟩)
  · have first19 := remainder_one (q+j) (by omega) (by omega)
    have second19 : q%10=1 := by simp only [eleven]
    have kform : k=2+j := by rw [second19] at step19; omega
    have band20 := decimal_band (k+T) p low20
    have pzero : p=0 := by omega
    have first20 := remainder_one (15+B+p) (by omega) (by omega)
    have second20 : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    have aform : a=8+B+j := by rw [second20] at step20; omega
    have correlation : B+j+F≤1 := by omega
    have preimage : (y=4 ∧ h=0 ∧ z=9 ∧ D=0) ∨
        (y=9 ∧ h=0 ∧ z=9 ∧ D=0) ∨ (y=8 ∧ h=1 ∧ z=18 ∧ D=1) := by
      rcases quotient with zero | one <;> rcases digit with edge | ordinary <;> omega
    exact Or.inr (Or.inr ⟨eleven,kform,pzero,aform,correlation,preimage,at_nine⟩)

private theorem seven_y_choices (y h z E D q j k B p T a F : Nat)
    (tail : SevenTail y h z E D q j k B p T a F) :
    y=3 ∨ y=4 ∨ y=7 ∨ y=8 ∨ y=9 := by
  rcases tail with nine | ten | eleven
  · rcases nine.2.2.2.2.2 with first | second
    · exact Or.inl first.1
    · exact Or.inr (Or.inr (Or.inl second.1))
  · rcases ten.2.2.2.2 with first | second
    · exact Or.inl first.1
    · exact Or.inr (Or.inr (Or.inr (Or.inl second.1)))
  · rcases eleven.2.2.2.2.2.1 with first | second | third
    · exact Or.inr (Or.inl first.1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr second.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl third.1)))

def EightTail (y h z D q j k B p T a F : Nat) : Prop :=
  y=10 ∧ z=1+h ∧ D=0 ∧ q=4+h ∧
    ((h=0 ∧ j=1 ∧ k=9 ∧ p=T ∧ a=6+B+T) ∨
     (h=1 ∧ k=10+j ∧ p=1 ∧ a=8+B+j ∧ B+j+F≤1))

private theorem eight_tail (y h z E D q j k B p T a F : Nat)
    (yupper : y≤12) (bith : h≤1) (bitE : E≤1) (bitj : j≤1)
    (bitB : B≤1) (bitT : T≤1)
    (large17 : 10≤y+h) (step17 : z=(y+h)%10+(y+1)%10)
    (low18 : D=(z+E)/10) (step18 : q=3+D+z%10)
    (small19 : q+j≤9) (step19 : k=(q+j)%10+q%10)
    (low20 : p=(k+T)/10)
    (step20 : a=(16+B+p)%10+(k+1)%10) (small21 : a+F≤9) :
    EightTail y h z D q j k B p T a F := by
  have ylower : 9≤y := by omega
  have zrelation : (y=9 ∧ h=1 ∧ z=0) ∨
      (10≤y ∧ z+19=2*y+h) := by
    by_cases nine : y=9
    · have hone : h=1 := by omega
      exact Or.inl ⟨nine,hone,by simpa only [nine,hone] using step17⟩
    · have ten : 10≤y := by omega
      have first := remainder_one (y+h) large17 (by omega)
      have second := remainder_one (y+1) (by omega) (by omega)
      exact Or.inr ⟨ten,by omega⟩
  have zsmall : z≤6 := by rcases zrelation with edge | ordinary <;> omega
  have band18 := decimal_band (z+E) D low18
  have dzero : D=0 := by omega
  have remz : z%10=z := Nat.mod_eq_of_lt (by omega)
  have qform : q=3+z := by rw [remz] at step18; omega
  have first19 : (q+j)%10=q+j := Nat.mod_eq_of_lt (by omega)
  have second19 : q%10=q := Nat.mod_eq_of_lt (by omega)
  have kform : k=6+2*z+j := by rw [first19,second19] at step19; omega
  have kupper : k≤18 := by omega
  have band20 := decimal_band (k+T) p low20
  have klower : 9≤k := by
    by_cases enough : 9≤k
    · exact enough
    · have pzero : p=0 := by omega
      have first20 := remainder_one (16+B+p) (by omega) (by omega)
      have second20 : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
      rw [second20] at step20
      omega
  have ksmall : k≤11 := by
    by_cases nine : k=9
    · omega
    · have ten : 10≤k := by omega
      have pone : p=1 := by omega
      have first20 := remainder_one (16+B+p) (by omega) (by omega)
      have second20 := remainder_one (k+1) (by omega) (by omega)
      omega
  have yrange : y=10 ∧ z=1+h := by
    rcases zrelation with edge | ordinary <;> omega
  have qexact : q=4+h := by omega
  unfold EightTail
  refine ⟨yrange.1,yrange.2,dzero,qexact,?_⟩
  by_cases hzero : h=0
  · have jone : j=1 := by omega
    have knine : k=9 := by omega
    have pequal : p=T := by omega
    have first20 := remainder_one (16+B+p) (by omega) (by omega)
    have second20 : (k+1)%10=0 := by simp only [knine]
    have aform : a=6+B+T := by rw [second20] at step20; omega
    exact Or.inl ⟨hzero,jone,knine,pequal,aform⟩
  · have hone : h=1 := by omega
    have kexact : k=10+j := by omega
    have pone : p=1 := by omega
    have first20 := remainder_one (16+B+p) (by omega) (by omega)
    have second20 := remainder_one (k+1) (by omega) (by omega)
    have aform : a=8+B+j := by omega
    exact Or.inr ⟨hone,kexact,pone,aform,by omega⟩

private theorem second_bit_zero {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (low : NineTailLowOneProfile A L H)
    (seventeen : A 14 11=17) : L 18 8=0 := by
  by_cases zero : L 18 8=0
  · exact zero
  · have bit : L 18 8≤1 := (r.bounds 18 (by decide) 8).2.1
    have one : L 18 8=1 := by omega
    rcases low.one_one one with branch | branch | branch
    · have fixed := branch.1
      omega
    · have fixed := branch.1
      omega
    · have fixed := branch.1
      omega

private theorem one_zero_seam {A L H : Nat → Nat → Nat}
    (low : NineTailLowOneProfile A L H) (zero : L 18 8=0) :
    ShiftedOneZeroCases A L ∧ H 17 9=1 ∧ H 18 9=0 := by
  rcases low.seam.2.2 with branch | branch | branch
  · have first : L 18 7=0 := branch.1
    have one := low.first_bit
    omega
  · exact branch.2.2
  · have one : L 18 8=1 := branch.2.1
    omega

private theorem seven_seam_ports {A L H : Nat → Nat → Nat}
    (low : NineTailLowOneProfile A L H) (seven : A 19 8=7) :
    L 19 8=1 ∧ A 21 7=6 ∧ L 21 7=0 := by
  rcases low.seam.2.1 with branch | branch | branch
  · have five : A 19 8=5 := branch.1
    omega
  · exact ⟨branch.2.1,branch.2.2.1,branch.2.2.2.1⟩
  · have eight : A 19 8=8 := branch.1
    omega

private theorem eight_seam_ports {A L H : Nat → Nat → Nat}
    (low : NineTailLowOneProfile A L H) (eight : A 19 8=8) :
    L 19 8=0 ∧ A 21 7=7 ∧ L 21 7=0 := by
  rcases low.seam.2.1 with branch | branch | branch
  · have five : A 19 8=5 := branch.1
    omega
  · have seven : A 19 8=7 := branch.1
    omega
  · exact ⟨branch.2.1,branch.2.2.1,branch.2.2.2.1⟩

def SevenSeamPorts (A L : Nat → Nat → Nat) : Prop :=
  L 17 9=0 ∧ A 18 9=2 ∧ A 19 8=7 ∧ L 19 8=1 ∧ A 21 7=6

def EightSeamPorts (A L : Nat → Nat → Nat) : Prop :=
  L 17 9=1 ∧ A 18 9=3 ∧ A 19 8=8 ∧ L 19 8=0 ∧ A 21 7=7

structure SeventeenOneAnchors (A L H : Nat → Nat → Nat) : Prop where
  second_bit : L 18 8=0
  coefficient1510 : A 15 10=16
  coefficient1610 : A 16 10=13
  inlet169 : L 16 9=1
  coefficient179 : A 17 9=11
  high179 : H 17 9=1
  high189 : H 18 9=0
  seams : SevenSeamPorts A L ∨ EightSeamPorts A L
  inlet217 : L 21 7=0
  high1411 : H 14 11=1
  high1510 : H 15 10=1
  high1610 : H 16 10=1
  high198 : H 19 8=0
  coefficient208 : A 20 8=8+A 19 8+H 19 7
  high208 : H 20 8=1

private theorem seventeen_one_anchors {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : NineTailLowOneResidueProfile A L H)
    (seventeen : A 14 11=17) (one : L 15 10=1) :
    SeventeenOneAnchors A L H := by
  have low := original.original
  have ports := low.original.original.later.intersection.ports
  have second := second_bit_zero r low seventeen
  have coefficient1510 : A 15 10=16 := by
    have step := ports.step14
    rw [seventeen,low.first_bit] at step
    omega
  have coefficient1610 : A 16 10=13 := by
    simpa only [coefficient1510,one] using ports.step15
  have inlet169 : L 16 9=1 := by
    have bit : L 16 10≤1 := (r.bounds 16 (by decide) 10).2.1
    have band := decimal_band (A 16 10+L 16 10) (L 16 9) ports.low169
    rw [coefficient1610] at band
    omega
  have row4 : A 17 9=2+4*L 18 7+L 16 9+(A 16 10+1)%10 :=
    low.seam.1.1.2.2.1
  have coefficient179 : A 17 9=11 := by
    simpa only [low.first_bit,inlet169,coefficient1610] using row4
  obtain ⟨cases,high179,high189⟩ := one_zero_seam low second
  have shifted : (SevenSeamPorts A L ∨ EightSeamPorts A L) ∧ L 21 7=0 := by
    rcases cases with ten | seven | eight
    · have impossible : A 17 9=10 := ten.1
      omega
    · obtain ⟨inlet179,coefficient189,coefficient198⟩ := seven.2
      obtain ⟨inlet198,coefficient217,inlet217⟩ := seven_seam_ports low coefficient198
      exact ⟨Or.inl ⟨inlet179,coefficient189,coefficient198,inlet198,coefficient217⟩,
        inlet217⟩
    · obtain ⟨inlet179,coefficient189,coefficient198⟩ := eight.2
      obtain ⟨inlet198,coefficient217,inlet217⟩ := eight_seam_ports low coefficient198
      exact ⟨Or.inr ⟨inlet179,coefficient189,coefficient198,inlet198,coefficient217⟩,
        inlet217⟩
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
  have small198 : A 19 8≤8 := by
    rcases shifted.1 with seven | eight
    · have fixed := seven.2.2.1
      omega
    · have fixed := eight.2.2.1
      omega
  have sum198 : A 19 8+L 19 8=8 := by
    rcases shifted.1 with seven | eight
    · have fixed := seven.2.2.1
      have inlet := seven.2.2.2.1
      omega
    · have fixed := eight.2.2.1
      have inlet := eight.2.2.2.1
      omega
  have high19 : H 19 8=(A 19 8+H 19 7)/10 :=
    r.high 19 (by decide) 8 (by decide) (by decide)
  have bit197 : H 19 7≤1 := (r.bounds 19 (by decide) 7).2.2
  have high198 : H 19 8=0 :=
    small_high (A 19 8) (H 19 7) (H 19 8) small198 bit197 high19
  have odd19 : A 20 8=(A 19 8+L 19 8)%10+(A 19 8+H 19 7)%10 :=
    r.odd 19 (by decide) (by decide) 8 (by decide) (by decide)
  have second19 : (A 19 8+H 19 7)%10=A 19 8+H 19 7 :=
    Nat.mod_eq_of_lt (by omega)
  have coefficient208 : A 20 8=8+A 19 8+H 19 7 := by
    rw [second19,sum198] at odd19
    omega
  have lower208 : 10≤A 20 8 := by
    rcases shifted.1 with seven | eight
    · have fixed := seven.2.2.1
      omega
    · have fixed := eight.2.2.1
      omega
  have high20 : H 20 8=(A 20 8+H 20 7)/10 :=
    r.high 20 (by decide) 8 (by decide) (by decide)
  have high208 : H 20 8=1 :=
    large_high (A 20 8) (H 20 7) (H 20 8) lower208
      (r.bounds 20 (by decide) 8).1 (r.bounds 20 (by decide) 7).2.2 high20
  exact ⟨second,coefficient1510,coefficient1610,inlet169,coefficient179,
    high179,high189,shifted.1,shifted.2,high1411,high1510,high1610,
    high198,coefficient208,high208⟩

structure SevenSeamSuccessor (A L H : Nat → Nat → Nat) : Prop where
  seam : SevenSeamPorts A L
  initial : SevenInitialFibres (A 15 11) (L 15 11) (A 16 11)
    (L 16 11) (L 16 10) (A 17 10)
  tail : SevenTail (A 17 10) (L 17 10) (A 18 10) (L 18 10) (L 18 9)
    (A 19 9) (L 19 9) (A 20 9) (H 19 7) (L 20 8) (L 20 9) (A 21 8) (L 21 8)

/-- Neither L(16,11) nor L(18,10) is selected in this seam. -/
structure EightSeamSuccessor (A L H : Nat → Nat → Nat) : Prop where
  seam : EightSeamPorts A L
  initial : EightInitialFibres (A 15 11) (L 15 11) (A 16 11) (L 16 10)
  tail : EightTail (A 17 10) (L 17 10) (A 18 10) (L 18 9)
    (A 19 9) (L 19 9) (A 20 9) (H 19 7) (L 20 8) (L 20 9) (A 21 8) (L 21 8)

structure SeventeenOneSuccessorProfile (A L H : Nat → Nat → Nat) : Prop where
  original : NineTailLowOneResidueProfile A L H
  selected : A 14 11=17
  fifteenth_one : L 15 10=1
  anchors : SeventeenOneAnchors A L H
  initial : InitialRelation (A 15 11) (L 15 11) (A 16 11)
    (L 16 11) (L 16 10) (A 17 10)
  outer_pairs : OuterPairs (A 15 11) (L 14 11) (A 14 12)
  branches : SevenSeamSuccessor A L H ∨ EightSeamSuccessor A L H

/-- All original residue/seam information is retained before adding the
two necessary successor classifications. No converse is claimed. -/
theorem low_mode_seventeen_one_successor_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : NineTailLowOneResidueProfile A L H)
    (seventeen : A 14 11=17) (one : L 15 10=1) :
    SeventeenOneSuccessorProfile A L H := by
  have anchors := seventeen_one_anchors r extra original seventeen one
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  have outer : A 15 11=(17+L 14 11)%10+(A 14 12+1)%10 := by
    simpa only [seventeen,anchors.high1411] using even14
  have range := next_seventeen_range (L 14 11) (A 14 12) (A 15 11)
    (r.bounds 14 (by decide) 11).2.1 outer
  have pairs := outer_pairs (A 15 11) (L 14 11) (A 14 12)
    (r.bounds 14 (by decide) 11).2.1 (r.bounds 14 (by decide) 12).1 outer
  have low15 : L 15 10=(A 15 11+L 15 11)/10 := extra.low10 15 (by decide)
  have band15 : 10≤A 15 11+L 15 11 ∧ A 15 11+L 15 11≤19 := by
    have band := decimal_band (A 15 11+L 15 11) (L 15 10) low15
    rw [one] at band
    exact band
  have odd15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+H 15 10)%10 :=
    extra.odd11 15 (by decide) (by decide)
  have step15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+1)%10 := by
    simpa only [anchors.high1510] using odd15
  have low16 : L 16 10=(A 16 11+L 16 11)/10 := extra.low10 16 (by decide)
  have even16 : A 17 10=(A 16 10+L 16 10)%10+(A 16 11+H 16 10)%10 :=
    r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
  have step16 : A 17 10=(13+L 16 10)%10+(A 16 11+1)%10 := by
    simpa only [anchors.coefficient1610,anchors.high1610] using even16
  have initial := initial_relation (A 15 11) (L 15 11) (A 16 11)
    (L 16 11) (L 16 10) (A 17 10) range.1 range.2
    (r.bounds 15 (by decide) 11).2.1 (r.bounds 16 (by decide) 11).2.1
    band15 step15 low16 step16
  have yupper := initial_y_bound (A 15 11) (L 15 11) (A 16 11)
    (L 16 11) (L 16 10) (A 17 10) (r.bounds 16 (by decide) 11).2.1 initial
  have low17 : L 17 9=(A 17 10+L 17 10)/10 :=
    r.low 17 (by decide) 9 (by decide) (by decide)
  have band17 := decimal_band (A 17 10+L 17 10) (L 17 9) low17
  have odd17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+H 17 9)%10 :=
    r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
  have step17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+1)%10 := by
    simpa only [anchors.high179] using odd17
  have low18 : L 18 9=(A 18 10+L 18 10)/10 :=
    r.low 18 (by decide) 9 (by decide) (by decide)
  have even18 : A 19 9=(A 18 9+L 18 9)%10+(A 18 10+H 18 9)%10 :=
    r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
  have low19 : L 19 8=(A 19 9+L 19 9)/10 :=
    r.low 19 (by decide) 8 (by decide) (by decide)
  have band19 := decimal_band (A 19 9+L 19 9) (L 19 8) low19
  have odd19 : A 20 9=(A 19 9+L 19 9)%10+(A 19 9+H 19 8)%10 :=
    r.odd 19 (by decide) (by decide) 9 (by decide) (by decide)
  have step19 : A 20 9=(A 19 9+L 19 9)%10+(A 19 9)%10 := by
    simpa only [anchors.high198,Nat.add_zero] using odd19
  have low20 : L 20 8=(A 20 9+L 20 9)/10 :=
    r.low 20 (by decide) 8 (by decide) (by decide)
  have even20 : A 21 8=(A 20 8+L 20 8)%10+(A 20 9+H 20 8)%10 :=
    r.even 20 (by decide) (by decide) 8 (by decide) (by decide)
  have low21 : L 21 7=(A 21 8+L 21 8)/10 :=
    r.low 21 (by decide) 7 (by decide) (by decide)
  have small21 : A 21 8+L 21 8≤9 := by
    have band := decimal_band (A 21 8+L 21 8) (L 21 7) low21
    rw [anchors.inlet217] at band
    exact band.2
  refine ⟨original,seventeen,one,anchors,initial,pairs,?_⟩
  rcases anchors.seams with seven | eight
  · obtain ⟨inlet179,coefficient189,coefficient198,inlet198,coefficient217⟩ := seven
    have small17 : A 17 10+L 17 10≤9 := by
      have upper := band17.2
      rw [inlet179] at upper
      exact upper
    have large19 : 10≤A 19 9+L 19 9 := by
      have lower := band19.1
      rw [inlet198] at lower
      exact lower
    have bit189 : L 18 9≤1 := (r.bounds 18 (by decide) 9).2.1
    have first18 : (A 18 9+L 18 9)%10=2+L 18 9 := by
      rw [coefficient189]
      exact bit_sum_remainder 2 (L 18 9) (by decide) bit189
    have step18 : A 19 9=2+L 18 9+(A 18 10)%10 := by
      simpa only [first18,anchors.high189,Nat.add_zero] using even18
    have step20 : A 21 8=(15+H 19 7+L 20 8)%10+(A 20 9+1)%10 := by
      simpa only [anchors.coefficient208,coefficient198,anchors.high208] using even20
    have tail := seven_tail (A 17 10) (L 17 10) (A 18 10) (L 18 10) (L 18 9)
      (A 19 9) (L 19 9) (A 20 9) (H 19 7) (L 20 8) (L 20 9) (A 21 8) (L 21 8)
      (r.bounds 17 (by decide) 10).2.1 (r.bounds 18 (by decide) 10).1
      (r.bounds 18 (by decide) 10).2.1 (r.bounds 19 (by decide) 9).2.1
      (r.bounds 19 (by decide) 7).2.2 (r.bounds 20 (by decide) 9).2.1
      small17 step17 low18 step18 large19 step19 low20 step20 small21
    have choice := seven_y_choices (A 17 10) (L 17 10) (A 18 10) (L 18 10) (L 18 9)
      (A 19 9) (L 19 9) (A 20 9) (H 19 7) (L 20 8) (L 20 9) (A 21 8) (L 21 8) tail
    have fibres := seven_initial_fibres (A 15 11) (L 15 11) (A 16 11)
      (L 16 11) (L 16 10) (A 17 10)
      (r.bounds 15 (by decide) 11).2.1 (r.bounds 16 (by decide) 11).2.1 initial choice
    exact Or.inl ⟨⟨inlet179,coefficient189,coefficient198,inlet198,coefficient217⟩,
      fibres,tail⟩
  · obtain ⟨inlet179,coefficient189,coefficient198,inlet198,coefficient217⟩ := eight
    have large17 : 10≤A 17 10+L 17 10 := by
      have lower := band17.1
      rw [inlet179] at lower
      exact lower
    have small19 : A 19 9+L 19 9≤9 := by
      have upper := band19.2
      rw [inlet198] at upper
      exact upper
    have bit189 : L 18 9≤1 := (r.bounds 18 (by decide) 9).2.1
    have first18 : (A 18 9+L 18 9)%10=3+L 18 9 := by
      rw [coefficient189]
      exact bit_sum_remainder 3 (L 18 9) (by decide) bit189
    have step18 : A 19 9=3+L 18 9+(A 18 10)%10 := by
      simpa only [first18,anchors.high189,Nat.add_zero] using even18
    have step20 : A 21 8=(16+H 19 7+L 20 8)%10+(A 20 9+1)%10 := by
      simpa only [anchors.coefficient208,coefficient198,anchors.high208] using even20
    have tail := eight_tail (A 17 10) (L 17 10) (A 18 10) (L 18 10) (L 18 9)
      (A 19 9) (L 19 9) (A 20 9) (H 19 7) (L 20 8) (L 20 9) (A 21 8) (L 21 8)
      yupper (r.bounds 17 (by decide) 10).2.1
      (r.bounds 18 (by decide) 10).2.1 (r.bounds 19 (by decide) 9).2.1
      (r.bounds 19 (by decide) 7).2.2 (r.bounds 20 (by decide) 9).2.1
      large17 step17 low18 step18 small19 step19 low20 step20 small21
    have fibres := eight_initial_fibres (A 15 11) (L 15 11) (A 16 11)
      (L 16 11) (L 16 10) (A 17 10)
      (r.bounds 15 (by decide) 11).2.1 (r.bounds 16 (by decide) 11).2.1 initial tail.1
    exact Or.inr ⟨⟨inlet179,coefficient189,coefficient198,inlet198,coefficient217⟩,
      fibres,tail⟩

structure RetainedSeventeenOneProfile (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedLowModeResidueProfile A L H
  seventeen_one : L 12 10=0 → L 18 7=1 → A 14 11=17 → L 15 10=1 →
    SeventeenOneSuccessorProfile A L H

theorem retained_low_mode_seventeen_one_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : RetainedLowModeResidueProfile A L H) :
    RetainedSeventeenOneProfile A L H := by
  exact ⟨original,fun zero one seventeen fifteenth =>
    low_mode_seventeen_one_successor_core r extra (original.low_one zero one)
      seventeen fifteenth⟩

theorem observed_low_mode_seventeen_one_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) :
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedSeventeenOneProfile A L H := by
  obtain ⟨observed,original⟩ := observed_low_mode_residue_profile r extra values inlets
  exact ⟨observed,retained_low_mode_seventeen_one_profile r extra original⟩

#print axioms UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor.low_mode_seventeen_one_successor_core
#print axioms UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor.retained_low_mode_seventeen_one_profile
#print axioms UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor.observed_low_mode_seventeen_one_profile
end UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor
