import P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix
import P196.UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve

/-! Same-array M17 fifteenth-one profiles without a selected row-twelve mode.
The private numerical proofs are exact extractions from the existing successor
and two-tail sources. The retained ancestor is the generic full seam profile.
The shared twelfth prefix keeps both actual row-twelve modes 7 and 16. -/
namespace UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile
open Query22ThirdObservedLapTenthRules Query22C0GenericSeventeenPrefix
open Query22C0LowModeSeventeenOneSuccessor Query22C0SeventeenOneDepthTwelve
open Query22C0SurvivorSeamIntersection Query22C0TwelveDepthTwelve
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

private theorem early_depth_twelve_arithmetic
    (a b z m k n w : Nat)
    (ha : a≤11) (hb : b≤1) (hm : m≤1) (hw : w≤1)
    (hin : 1=(a+b)/10)
    (hz : z=(a+b)%10+a%10)
    (hk : k=(z+m)/10)
    (hn : n=(17+k)%10+(z+1)%10)
    (hout : 1=(n+w)/10) :
    (n=9 ∨ n=10 ∨ n=11) ∧
      ((n=9 ∨ n=11) → b=1 ∧ k=0 ∧
        ((a=10 ∧ z=1 ∧ n=9) ∨ (a=11 ∧ z=3 ∧ n=11))) := by
  have aCases : a=9 ∨ a=10 ∨ a=11 := by omega
  have bCases : b=0 ∨ b=1 := by omega
  constructor
  · rcases aCases with rfl | rfl | rfl <;>
      rcases bCases with rfl | rfl <;> omega
  · intro choice
    rcases aCases with rfl | rfl | rfl <;>
      rcases bCases with rfl | rfl <;>
      rcases choice with rfl | rfl <;> omega

private theorem one_zero_seam {A L H : Nat → Nat → Nat}
    (low : SeventeenBaseProfile A L H) (zero : L 18 8=0) :
    ShiftedOneZeroCases A L ∧ H 17 9=1 ∧ H 18 9=0 := by
  rcases low.seam.2.2 with branch | branch | branch
  · have first : L 18 7=0 := branch.1
    have one := low.first_bit
    ((try clear branch); (try clear zero); (try clear low); omega)
  · exact branch.2.2
  · have one : L 18 8=1 := branch.2.1
    ((try clear branch); (try clear first); (try clear low); omega)

private theorem seven_seam_ports {A L H : Nat → Nat → Nat}
    (low : SeventeenBaseProfile A L H) (seven : A 19 8=7) :
    L 19 8=1 ∧ A 21 7=6 ∧ L 21 7=0 := by
  rcases low.seam.2.1 with branch | branch | branch
  · have five : A 19 8=5 := branch.1
    ((try clear branch); (try clear eight); (try clear low); omega)
  · exact ⟨branch.2.1,branch.2.2.1,branch.2.2.2.1⟩
  · have eight : A 19 8=8 := branch.1
    ((try clear branch); (try clear five); (try clear low); omega)

private theorem eight_seam_ports {A L H : Nat → Nat → Nat}
    (low : SeventeenBaseProfile A L H) (eight : A 19 8=8) :
    L 19 8=0 ∧ A 21 7=7 ∧ L 21 7=0 := by
  rcases low.seam.2.1 with branch | branch | branch
  · have five : A 19 8=5 := branch.1
    ((try clear branch); (try clear seven); (try clear low); omega)
  · have seven : A 19 8=7 := branch.1
    ((try clear branch); (try clear five); (try clear low); omega)
  · exact ⟨branch.2.1,branch.2.2.1,branch.2.2.2.1⟩

private theorem seventeen_one_anchors {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : SeventeenBaseProfile A L H)
    (seventeen : A 14 11=17) (one : L 15 10=1) :
    SeventeenOneAnchors A L H := by
  have low := original
  have ports := low.original.original.later.intersection.ports
  have second := low.second_bit
  have coefficient1510 : A 15 10=16 := by
    have step := ports.step14
    rw [seventeen,low.first_bit] at step
    ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear coefficient208); (try clear second19); (try clear odd19); (try clear high198); (try clear bit197); (try clear high19); (try clear inlet); (try clear sum198); (try clear fixed); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear coefficient1610); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega)
  have coefficient1610 : A 16 10=13 := by
    simpa only [coefficient1510,one] using ports.step15
  have inlet169 : L 16 9=1 := by
    have bit : L 16 10≤1 := (r.bounds 16 (by decide) 10).2.1
    have band := decimal_band (A 16 10+L 16 10) (L 16 9) ports.low169
    rw [coefficient1610] at band
    ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear coefficient208); (try clear second19); (try clear odd19); (try clear high198); (try clear bit197); (try clear high19); (try clear inlet); (try clear sum198); (try clear fixed); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear inlet169); (try clear coefficient1610); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega)
  have row4 : A 17 9=2+4*L 18 7+L 16 9+(A 16 10+1)%10 :=
    low.seam.1.1.2.2.1
  have coefficient179 : A 17 9=11 := by
    simpa only [low.first_bit,inlet169,coefficient1610] using row4
  obtain ⟨cases,high179,high189⟩ := one_zero_seam low second
  have shifted : (SevenSeamPorts A L ∨ EightSeamPorts A L) ∧ L 21 7=0 := by
    rcases cases with ten | seven | eight
    · have impossible : A 17 9=10 := ten.1
      ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear coefficient208); (try clear second19); (try clear odd19); (try clear high198); (try clear bit197); (try clear high19); (try clear inlet); (try clear sum198); (try clear fixed); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear shifted); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear coefficient1610); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega)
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
    large_high (A 16 10) (H 16 9) (H 16 10) (by ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear coefficient208); (try clear second19); (try clear odd19); (try clear high198); (try clear bit197); (try clear high19); (try clear inlet); (try clear sum198); (try clear fixed); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega))
      (r.bounds 16 (by decide) 10).1 (r.bounds 16 (by decide) 9).2.2 high16
  have small198 : A 19 8≤8 := by
    rcases shifted.1 with seven | eight
    · have fixed := seven.2.2.1
      ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear coefficient208); (try clear second19); (try clear odd19); (try clear high198); (try clear bit197); (try clear high19); (try clear inlet); (try clear sum198); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear coefficient1610); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega)
    · have fixed := eight.2.2.1
      ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear coefficient208); (try clear second19); (try clear odd19); (try clear high198); (try clear bit197); (try clear high19); (try clear inlet); (try clear sum198); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear coefficient1610); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega)
  have sum198 : A 19 8+L 19 8=8 := by
    rcases shifted.1 with seven | eight
    · have fixed := seven.2.2.1
      have inlet := seven.2.2.2.1
      ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear coefficient208); (try clear second19); (try clear odd19); (try clear high198); (try clear bit197); (try clear high19); (try clear sum198); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear coefficient1610); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega)
    · have fixed := eight.2.2.1
      have inlet := eight.2.2.2.1
      ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear coefficient208); (try clear second19); (try clear odd19); (try clear high198); (try clear bit197); (try clear high19); (try clear sum198); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear coefficient1610); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega)
  have high19 : H 19 8=(A 19 8+H 19 7)/10 :=
    r.high 19 (by decide) 8 (by decide) (by decide)
  have bit197 : H 19 7≤1 := (r.bounds 19 (by decide) 7).2.2
  have high198 : H 19 8=0 :=
    small_high (A 19 8) (H 19 7) (H 19 8) small198 bit197 high19
  have odd19 : A 20 8=(A 19 8+L 19 8)%10+(A 19 8+H 19 7)%10 :=
    r.odd 19 (by decide) (by decide) 8 (by decide) (by decide)
  have second19 : (A 19 8+H 19 7)%10=A 19 8+H 19 7 :=
    Nat.mod_eq_of_lt (by ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear coefficient208); (try clear second19); (try clear odd19); (try clear high198); (try clear high19); (try clear inlet); (try clear sum198); (try clear fixed); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear coefficient1610); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega))
  have coefficient208 : A 20 8=8+A 19 8+H 19 7 := by
    rw [second19,sum198] at odd19
    ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear coefficient208); (try clear second19); (try clear high198); (try clear bit197); (try clear high19); (try clear inlet); (try clear sum198); (try clear fixed); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear coefficient1610); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega)
  have lower208 : 10≤A 20 8 := by
    rcases shifted.1 with seven | eight
    · have fixed := seven.2.2.1
      ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear second19); (try clear odd19); (try clear high198); (try clear bit197); (try clear high19); (try clear inlet); (try clear sum198); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear coefficient1610); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega)
    · have fixed := eight.2.2.1
      ((try clear eight); (try clear seven); (try clear ten); (try clear inlet217); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear high189); (try clear high179); (try clear cases); (try clear high208); (try clear high20); (try clear lower208); (try clear second19); (try clear odd19); (try clear high198); (try clear bit197); (try clear high19); (try clear inlet); (try clear sum198); (try clear small198); (try clear high1610); (try clear high16); (try clear high1510); (try clear high15); (try clear high1411); (try clear high14); (try clear impossible); (try clear shifted); (try clear coefficient179); (try clear row4); (try clear band); (try clear bit); (try clear inlet169); (try clear coefficient1610); (try clear step); (try clear coefficient1510); (try clear second); (try clear ports); (try clear low); (try clear one); (try clear seventeen); (try clear original); (try clear extra); (try clear r); omega)
  have high20 : H 20 8=(A 20 8+H 20 7)/10 :=
    r.high 20 (by decide) 8 (by decide) (by decide)
  have high208 : H 20 8=1 :=
    large_high (A 20 8) (H 20 7) (H 20 8) lower208
      (r.bounds 20 (by decide) 8).1 (r.bounds 20 (by decide) 7).2.2 high20
  exact ⟨second,coefficient1510,coefficient1610,inlet169,coefficient179,
    high179,high189,shifted.1,shifted.2,high1411,high1510,high1610,
    high198,coefficient208,high208⟩

structure GenericOneSuccessorProfile (A L H : Nat → Nat → Nat) : Prop where
  original : SeventeenBaseProfile A L H
  selected : A 14 11=17
  fifteenth_one : L 15 10=1
  anchors : SeventeenOneAnchors A L H
  initial : InitialRelation (A 15 11) (L 15 11) (A 16 11)
    (L 16 11) (L 16 10) (A 17 10)
  outer_pairs : OuterPairs (A 15 11) (L 14 11) (A 14 12)
  branches : SevenSeamSuccessor A L H ∨ EightSeamSuccessor A L H

/-- The existing full successor classification with its true generic ancestor. -/
theorem seventeen_one_successor_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : SeventeenBaseProfile A L H)
    (one : L 15 10=1) : GenericOneSuccessorProfile A L H := by
  have seventeen := original.selected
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
    ((try clear eight); (try clear seven); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear small19); (try clear large17); (try clear fibres); (try clear choice); (try clear tail); (try clear step20); (try clear step18); (try clear first18); (try clear bit189); (try clear large19); (try clear small17); (try clear small21); (try clear low21); (try clear even20); (try clear low20); (try clear step19); (try clear odd19); (try clear band19); (try clear low19); (try clear even18); (try clear low18); (try clear step17); (try clear odd17); (try clear band17); (try clear low17); (try clear yupper); (try clear initial); (try clear step16); (try clear even16); (try clear low16); (try clear step15); (try clear odd15); (try clear band15); (try clear low15); (try clear pairs); (try clear range); (try clear outer); (try clear even14); (try clear anchors); (try clear seventeen); (try clear one); (try clear original); (try clear extra); (try clear r); omega)
  refine ⟨original,seventeen,one,anchors,initial,pairs,?_⟩
  rcases anchors.seams with seven | eight
  · obtain ⟨inlet179,coefficient189,coefficient198,inlet198,coefficient217⟩ := seven
    have small17 : A 17 10+L 17 10≤9 := by ((try clear eight); (try clear seven); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear small19); (try clear large17); (try clear fibres); (try clear choice); (try clear tail); (try clear step20); (try clear step18); (try clear first18); (try clear bit189); (try clear large19); (try clear small17); (try clear small21); (try clear low21); (try clear even20); (try clear low20); (try clear step19); (try clear odd19); (try clear band19); (try clear low19); (try clear even18); (try clear low18); (try clear step17); (try clear odd17); (try clear low17); (try clear yupper); (try clear initial); (try clear step16); (try clear even16); (try clear low16); (try clear step15); (try clear odd15); (try clear band); (try clear band15); (try clear low15); (try clear pairs); (try clear range); (try clear outer); (try clear even14); (try clear anchors); (try clear seventeen); (try clear one); (try clear original); (try clear extra); (try clear r); omega)
    have large19 : 10≤A 19 9+L 19 9 := by ((try clear eight); (try clear seven); (try clear coefficient217); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear small19); (try clear large17); (try clear fibres); (try clear choice); (try clear tail); (try clear step20); (try clear step18); (try clear first18); (try clear bit189); (try clear large19); (try clear small17); (try clear small21); (try clear low21); (try clear even20); (try clear low20); (try clear step19); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear step17); (try clear odd17); (try clear band17); (try clear low17); (try clear yupper); (try clear initial); (try clear step16); (try clear even16); (try clear low16); (try clear step15); (try clear odd15); (try clear band); (try clear band15); (try clear low15); (try clear pairs); (try clear range); (try clear outer); (try clear even14); (try clear anchors); (try clear seventeen); (try clear one); (try clear original); (try clear extra); (try clear r); omega)
    have bit189 : L 18 9≤1 := (r.bounds 18 (by decide) 9).2.1
    have first18 : (A 18 9+L 18 9)%10=2+L 18 9 := by
      rw [coefficient189]
      exact Nat.mod_eq_of_lt (by ((try clear eight); (try clear seven); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear small19); (try clear large17); (try clear fibres); (try clear choice); (try clear tail); (try clear step20); (try clear step18); (try clear first18); (try clear large19); (try clear small17); (try clear small21); (try clear low21); (try clear even20); (try clear low20); (try clear step19); (try clear odd19); (try clear band19); (try clear low19); (try clear even18); (try clear low18); (try clear step17); (try clear odd17); (try clear band17); (try clear low17); (try clear yupper); (try clear initial); (try clear step16); (try clear even16); (try clear low16); (try clear step15); (try clear odd15); (try clear band); (try clear band15); (try clear low15); (try clear pairs); (try clear range); (try clear outer); (try clear even14); (try clear anchors); (try clear seventeen); (try clear one); (try clear original); (try clear extra); (try clear r); omega))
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
    have large17 : 10≤A 17 10+L 17 10 := by ((try clear eight); (try clear seven); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear small19); (try clear large17); (try clear fibres); (try clear choice); (try clear tail); (try clear step20); (try clear step18); (try clear first18); (try clear bit189); (try clear large19); (try clear small17); (try clear small21); (try clear low21); (try clear even20); (try clear low20); (try clear step19); (try clear odd19); (try clear band19); (try clear low19); (try clear even18); (try clear low18); (try clear step17); (try clear odd17); (try clear low17); (try clear yupper); (try clear initial); (try clear step16); (try clear even16); (try clear low16); (try clear step15); (try clear odd15); (try clear band); (try clear band15); (try clear low15); (try clear pairs); (try clear range); (try clear outer); (try clear even14); (try clear anchors); (try clear seventeen); (try clear one); (try clear original); (try clear extra); (try clear r); omega)
    have small19 : A 19 9+L 19 9≤9 := by ((try clear eight); (try clear seven); (try clear coefficient217); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear small19); (try clear large17); (try clear fibres); (try clear choice); (try clear tail); (try clear step20); (try clear step18); (try clear first18); (try clear bit189); (try clear large19); (try clear small17); (try clear small21); (try clear low21); (try clear even20); (try clear low20); (try clear step19); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear step17); (try clear odd17); (try clear band17); (try clear low17); (try clear yupper); (try clear initial); (try clear step16); (try clear even16); (try clear low16); (try clear step15); (try clear odd15); (try clear band); (try clear band15); (try clear low15); (try clear pairs); (try clear range); (try clear outer); (try clear even14); (try clear anchors); (try clear seventeen); (try clear one); (try clear original); (try clear extra); (try clear r); omega)
    have bit189 : L 18 9≤1 := (r.bounds 18 (by decide) 9).2.1
    have first18 : (A 18 9+L 18 9)%10=3+L 18 9 := by
      rw [coefficient189]
      exact Nat.mod_eq_of_lt (by ((try clear eight); (try clear seven); (try clear coefficient217); (try clear inlet198); (try clear coefficient198); (try clear coefficient189); (try clear inlet179); (try clear small19); (try clear large17); (try clear fibres); (try clear choice); (try clear tail); (try clear step20); (try clear step18); (try clear first18); (try clear large19); (try clear small17); (try clear small21); (try clear low21); (try clear even20); (try clear low20); (try clear step19); (try clear odd19); (try clear band19); (try clear low19); (try clear even18); (try clear low18); (try clear step17); (try clear odd17); (try clear band17); (try clear low17); (try clear yupper); (try clear initial); (try clear step16); (try clear even16); (try clear low16); (try clear step15); (try clear odd15); (try clear band); (try clear band15); (try clear low15); (try clear pairs); (try clear range); (try clear outer); (try clear even14); (try clear anchors); (try clear seventeen); (try clear one); (try clear original); (try clear extra); (try clear r); omega))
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

structure GenericDepthTwelveProfile (A L H : Nat → Nat → Nat) : Prop where
  original : GenericOneSuccessorProfile A L H
  «prefix» : SeventeenPrefixProfile A L H
  twelfth_pair : (L 12 11=0 ∧ A 12 12=1) ∨ (L 12 11=1 ∧ A 12 12=10)
  inlet1312 : L 13 12=1
  high1311 : H 13 11=0
  inlet1411 : L 14 11=0
  early_rows :
    (A 13 12=10 ∧ A 14 12=1 ∧ A 15 11=9) ∨
    (A 13 12=11 ∧ A 14 12=3 ∧ A 15 11=11)
  seven : SevenSeamSuccessor A L H
  initial : ThreeInitialFibres A L

private theorem depth_twelve_seam_selection {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : GenericOneSuccessorProfile A L H) :
    GenericDepthTwelveProfile A L H := by
  have prefixResult := seventeen_prefix_core r extra twelfth p.original
  have l1311 : L 13 11=1 := p.original.inlet1311
  have pair12 : (L 12 11=0 ∧ A 12 12=1) ∨ (L 12 11=1 ∧ A 12 12=10) := by
    rcases prefixResult.twelfth_pair with left | right
    · exact Or.inl ⟨left.1,left.2.1⟩
    · exact Or.inr ⟨right.1,right.2.1⟩
  have bound1312 : A 13 12≤11 := prefixResult.bound1312
  have h1311 : H 13 11=0 := prefixResult.high1311
  have low13 : L 13 11=(A 13 12+L 13 12)/10 := twelfth.low10 13 (by decide)
  rw [l1311] at low13
  have bit1312 := (r.bounds 13 (by decide) 12).2.1
  have odd13 : A 14 12=(A 13 12+L 13 12)%10+(A 13 12+H 13 11)%10 :=
    twelfth.odd11 13 (by decide) (by decide)
  rw [h1311,Nat.add_zero] at odd13
  have low14 : L 14 11=(A 14 12+L 14 12)/10 := twelfth.low10 14 (by decide)
  have bit1412 := (r.bounds 14 (by decide) 12).2.1
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  rw [p.selected,p.anchors.high1411] at even14
  have low15 : L 15 10=(A 15 11+L 15 11)/10 := extra.low10 15 (by decide)
  rw [p.fifteenth_one] at low15
  have bit1511 := (r.bounds 15 (by decide) 11).2.1
  have arithmetic := early_depth_twelve_arithmetic
    (A 13 12) (L 13 12) (A 14 12) (L 14 12) (L 14 11) (A 15 11) (L 15 11)
    bound1312 bit1312 bit1412 bit1511 low13 odd13 low14 even14 low15
  have range : A 15 11=9 ∨ A 15 11=10 ∨ A 15 11=11 := arithmetic.1
  have seven : SevenSeamSuccessor A L H := by
    rcases p.branches with seven | eight
    · exact seven
    · have initial := eight.initial
      unfold EightInitialFibres at initial
      rcases initial with left | right <;> ((try clear arithmetic); (try clear eleven); (try clear third); (try clear second); (try clear first); (try clear nine); (try clear four); (try clear three); (try clear eight); (try clear forced); (try clear choices); (try clear old); (try clear initial); (try clear seven); (try clear bit1511); (try clear low15); (try clear even14); (try clear bit1412); (try clear low14); (try clear odd13); (try clear bit1312); (try clear low13); (try clear h1311); (try clear bound1312); (try clear pair12); (try clear l1311); (try clear prefixResult); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have initial : ThreeInitialFibres A L := by
    have old := seven.initial
    unfold SevenInitialFibres at old
    unfold ThreeInitialFibres
    rcases old with fibreThree | fibreFour | fibreSeven | fibreEight | fibreNine <;> ((try clear arithmetic); (try clear eleven); (try clear third); (try clear second); (try clear first); (try clear nine); (try clear four); (try clear three); (try clear eight); (try clear right); (try clear left); (try clear forced); (try clear choices); (try clear old); (try clear initial); (try clear seven); (try clear bit1511); (try clear low15); (try clear even14); (try clear bit1412); (try clear low14); (try clear odd13); (try clear bit1312); (try clear low13); (try clear h1311); (try clear bound1312); (try clear pair12); (try clear l1311); (try clear prefixResult); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have choices : A 15 11=9 ∨ A 15 11=11 := by
    rcases initial with first | second | third <;> ((try clear arithmetic); (try clear eleven); (try clear nine); (try clear four); (try clear three); (try clear eight); (try clear right); (try clear left); (try clear forced); (try clear choices); (try clear old); (try clear initial); (try clear seven); (try clear range); (try clear bit1511); (try clear low15); (try clear even14); (try clear bit1412); (try clear low14); (try clear odd13); (try clear bit1312); (try clear low13); (try clear h1311); (try clear bound1312); (try clear pair12); (try clear l1311); (try clear prefixResult); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have forced : L 13 12=1 ∧ L 14 11=0 ∧
      ((A 13 12=10 ∧ A 14 12=1 ∧ A 15 11=9) ∨
       (A 13 12=11 ∧ A 14 12=3 ∧ A 15 11=11)) := by
    exact arithmetic.2 choices
  exact ⟨p,prefixResult,pair12,forced.1,h1311,forced.2.1,forced.2.2,seven,initial⟩

private theorem eleven_tail_contradiction {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (p : GenericOneSuccessorProfile A L H)
    (seven : SevenSeamSuccessor A L H) (eleven : A 19 9=11) : False := by
  have tail : A 20 9=2+L 19 9 ∧ A 21 8=8+H 19 7+L 19 9 ∧
      H 19 7+L 19 9+L 21 8≤1 ∧
      ((A 18 10=9 ∧ L 18 10=0) ∨ A 18 10=18) := by
    rcases seven.tail with nine | ten | last
    · ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
    · ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
    · rcases last with ⟨_,next,_,coefficient,small,branches,at_nine⟩
      refine ⟨next,coefficient,small,?_⟩
      rcases branches with first | second | third
      · exact Or.inl ⟨first.2.2.1,at_nine first.2.2.1⟩
      · exact Or.inl ⟨second.2.2.1,at_nine second.2.2.1⟩
      · exact Or.inr third.2.2.1
  have tailNext : A 20 9=2+L 19 9 := tail.1
  have tailCoefficient : A 21 8=8+H 19 7+L 19 9 := tail.2.1
  have tailBudget : H 19 7+L 19 9+L 21 8≤1 := tail.2.2.1
  have c217 : A 21 7=6 := seven.seam.2.2.2.2
  have l217 := p.anchors.inlet217
  have b216 := (r.bounds 21 (by decide) 6).2.2
  have b226 := (r.bounds 22 (by decide) 6).2.2
  have b228 := (r.bounds 22 (by decide) 8).2.1
  have b235 := (r.bounds 23 (by decide) 5).2.2
  have b237 := (r.bounds 23 (by decide) 7).2.1
  have b245 := (r.bounds 24 (by decide) 5).2.2
  have b247 := (r.bounds 24 (by decide) 7).2.1
  have b254 := (r.bounds 25 (by decide) 4).2.2
  have b256 := (r.bounds 25 (by decide) 6).2.1
  have b264 := (r.bounds 26 (by decide) 4).2.2
  have b266 := (r.bounds 26 (by decide) 6).2.1
  have leftbit := third.left_bit_bounds.1
  have rightbit := third.left_bit_bounds.2
  have ordered := third.ordered_left_bits
  have c246 := third.left_seam.1
  have c236 := third.left_seam.2.1
  have l236 := third.left_seam.2.2
  have c255 := third.left_fifth.1
  have l255 := third.left_fifth.2.1
  have c265 := third.left_fifth.2.2.1
  have c275 := third.left_fifth.2.2.2.1
  have high21 : H 21 7=(A 21 7+H 21 6)/10 :=
    r.high 21 (by decide) 7 (by decide) (by decide)
  have h217 : H 21 7=0 := by rw [c217] at high21; ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have odd217 : A 22 7=(A 21 7+L 21 7)%10+(A 21 7+H 21 6)%10 :=
    r.odd 21 (by decide) (by decide) 7 (by decide) (by decide)
  have a227 : A 22 7=12+H 21 6 := by rw [c217,l217] at odd217; ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have odd218 : A 22 8=(A 21 8+L 21 8)%10+(A 21 8+H 21 7)%10 :=
    r.odd 21 (by decide) (by decide) 8 (by decide) (by decide)
  rw [h217] at odd218
  have a228 : A 22 8=2*A 21 8+L 21 8 := by ((try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have high22 : H 22 7=(A 22 7+H 22 6)/10 :=
    r.high 22 (by decide) 7 (by decide) (by decide)
  have h227 : H 22 7=1 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear a228); (try clear odd218); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have low22 : L 22 7=(A 22 8+L 22 8)/10 :=
    r.low 22 (by decide) 7 (by decide) (by decide)
  have l227 : L 22 7=1 := by ((try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear h227); (try clear high22); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have even22 : A 23 7=(A 22 7+L 22 7)%10+(A 22 8+H 22 7)%10 :=
    r.even 22 (by decide) (by decide) 7 (by decide) (by decide)
  rw [l227,h227] at even22
  have a237 : A 23 7+6=2*A 21 8+H 21 6+L 21 8 := by ((try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear odd218); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have range237 : 10≤A 23 7 ∧ A 23 7≤13 := by constructor <;> ((try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have low23 : L 23 6=(A 23 7+L 23 7)/10 :=
    r.low 23 (by decide) 6 (by decide) (by decide)
  have left_one : L 26 4=1 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have right_one : L 28 4=1 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have high23 : H 23 6=(A 23 6+H 23 5)/10 :=
    r.high 23 (by decide) 6 (by decide) (by decide)
  have h236 : H 23 6=0 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear right_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have odd23 : A 24 7=(A 23 7+L 23 7)%10+(A 23 7+H 23 6)%10 :=
    r.odd 23 (by decide) (by decide) 7 (by decide) (by decide)
  rw [h236] at odd23
  have a247 : A 24 7+20=2*A 23 7+L 23 7 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have bound247 : A 24 7≤7 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have low24 : L 24 6=(A 24 7+L 24 7)/10 :=
    r.low 24 (by decide) 6 (by decide) (by decide)
  have l246 : L 24 6=0 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have high24 : H 24 6=(A 24 6+H 24 5)/10 :=
    r.high 24 (by decide) 6 (by decide) (by decide)
  have h246 : H 24 6=1 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have even24 : A 25 6=(A 24 6+L 24 6)%10+(A 24 7+H 24 6)%10 :=
    r.even 24 (by decide) (by decide) 6 (by decide) (by decide)
  rw [l246,h246] at even24
  have a256 : A 25 6=8+A 24 7 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have low25 : L 25 5=(A 25 6+L 25 6)/10 :=
    r.low 25 (by decide) 5 (by decide) (by decide)
  have small25 : A 25 6+L 25 6≤9 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have high25 : H 25 5=(A 25 5+H 25 4)/10 :=
    r.high 25 (by decide) 5 (by decide) (by decide)
  have h255 : H 25 5=0 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have odd25 : A 26 6=(A 25 6+L 25 6)%10+(A 25 6+H 25 5)%10 :=
    r.odd 25 (by decide) (by decide) 6 (by decide) (by decide)
  rw [h255] at odd25
  have a266 : A 26 6=2*A 25 6+L 25 6 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear h255); (try clear high25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have low26 : L 26 5=(A 26 6+L 26 6)/10 :=
    r.low 26 (by decide) 5 (by decide) (by decide)
  have l265 : L 26 5=1 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear odd25); (try clear h255); (try clear high25); (try clear low25); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have high26 : H 26 5=(A 26 5+H 26 4)/10 :=
    r.high 26 (by decide) 5 (by decide) (by decide)
  have h265 : H 26 5=1 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have even26 : A 27 5=(A 26 5+L 26 5)%10+(A 26 6+H 26 5)%10 :=
    r.even 26 (by decide) (by decide) 5 (by decide) (by decide)
  rw [l265,h265] at even26
  have a266_eighteen : A 26 6=18 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear odd25); (try clear h255); (try clear high25); (try clear low25); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have a247_one : A 24 7=1 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have a237_ten : A 23 7=10 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have a218_eight : A 21 8=8 := by ((try clear tailBudget); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have l218_zero : L 21 8=0 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have l199_zero : L 19 9=0 := by ((try clear tailBudget); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have a209_two : A 20 9=2 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have even18 : A 19 10=(A 18 10+L 18 10)%10+(A 18 11+H 18 10)%10 :=
    r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
  have lower1910 : 8≤A 19 10 := by
    rcases tail.2.2.2 with nine | eighteen
    · rw [nine.1,nine.2] at even18
      ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
    · rw [eighteen] at even18
      ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  have low19 : L 19 9=(A 19 10+L 19 10)/10 :=
    r.low 19 (by decide) 9 (by decide) (by decide)
  rw [l199_zero] at low19
  have high19 : H 19 9=(A 19 9+H 19 8)/10 :=
    r.high 19 (by decide) 9 (by decide) (by decide)
  have h199 : H 19 9=1 := by
    simpa only [eleven,p.anchors.high198] using high19
  have odd19 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+H 19 9)%10 :=
    r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
  rw [h199] at odd19
  have low20 : L 20 9=(A 20 10+L 20 10)/10 :=
    r.low 20 (by decide) 9 (by decide) (by decide)
  have bit2010 := (r.bounds 20 (by decide) 10).2.1
  have high20 : H 20 9=(A 20 9+H 20 8)/10 :=
    r.high 20 (by decide) 9 (by decide) (by decide)
  have h209 : H 20 9=0 := by
    simpa only [a209_two,p.anchors.high208] using high20
  have even20 : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
    r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
  rw [a209_two,h209] at even20
  have low21 : L 21 8=(A 21 9+L 21 9)/10 :=
    r.low 21 (by decide) 8 (by decide) (by decide)
  rw [l218_zero] at low21
  by_cases nine : A 19 10=9
  · have l1910 : L 19 10=0 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
    have a2010 : A 20 10=9 := by simpa only [nine,l1910] using odd19
    ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear eight); (try clear l1910); (try clear h209); (try clear high20); (try clear odd19); (try clear h199); (try clear high19); (try clear low19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
  · have eight : A 19 10=8 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear l209); (try clear eight); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
    have a2010 : A 20 10=17+L 19 10 := by rw [eight] at odd19; ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear a2010); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear h199); (try clear high19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
    have l209 : L 20 9=1 := by ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l209); (try clear l1910); (try clear low21); (try clear even20); (try clear h209); (try clear high20); (try clear odd19); (try clear h199); (try clear high19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)
    ((try clear tailBudget); (try clear tailCoefficient); (try clear tailNext); (try clear eighteen); (try clear second); (try clear first); (try clear at_nine); (try clear branches); (try clear small); (try clear coefficient); (try clear next); (try clear last); (try clear ten); (try clear nine); (try clear l1910); (try clear h209); (try clear high20); (try clear bit2010); (try clear low20); (try clear odd19); (try clear h199); (try clear high19); (try clear lower1910); (try clear even18); (try clear bit1810); (try clear a209_two); (try clear l199_zero); (try clear l218_zero); (try clear a218_eight); (try clear a237_ten); (try clear a247_one); (try clear a266_eighteen); (try clear even26); (try clear h265); (try clear high26); (try clear l265); (try clear low26); (try clear a266); (try clear odd25); (try clear h255); (try clear high25); (try clear small25); (try clear low25); (try clear a256); (try clear even24); (try clear h246); (try clear high24); (try clear l246); (try clear low24); (try clear bound247); (try clear a247); (try clear odd23); (try clear h236); (try clear high23); (try clear right_one); (try clear left_one); (try clear low23); (try clear range237); (try clear a237); (try clear even22); (try clear l227); (try clear low22); (try clear h227); (try clear high22); (try clear a228); (try clear odd218); (try clear a227); (try clear odd217); (try clear h217); (try clear high21); (try clear c275); (try clear c265); (try clear l255); (try clear c255); (try clear l236); (try clear c236); (try clear c246); (try clear ordered); (try clear rightbit); (try clear leftbit); (try clear b266); (try clear b264); (try clear b256); (try clear b254); (try clear b247); (try clear b245); (try clear b237); (try clear b235); (try clear b228); (try clear b226); (try clear b216); (try clear l217); (try clear c217); (try clear tail); (try clear eleven); (try clear seven); (try clear p); (try clear third); (try clear r); omega)

structure GenericTwoTailProfile (A L H : Nat → Nat → Nat) : Prop where
  original : GenericDepthTwelveProfile A L H
  coefficient1312 : A 13 12=11
  coefficient1412 : A 14 12=3
  coefficient1511 : A 15 11=11
  tails : TwoTails A L H

private theorem two_tail_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (p : GenericOneSuccessorProfile A L H) : GenericTwoTailProfile A L H := by
  have original := depth_twelve_seam_selection r extra twelfth p
  have no_eleven : A 19 9≠11 := by
    intro eleven
    exact eleven_tail_contradiction r third p original.seven eleven
  have tails : TwoTails A L H := by
    have initial := original.initial
    rcases original.seven.tail with nine | ten | eleven
    · rcases nine with ⟨q,j,k,carry,coefficient,branches⟩
      rcases branches with small | large
      · rcases initial with initialFirst | initialSecond | initialThird <;> ((try clear second); (try clear first); (try clear large); (try clear branches); (try clear coefficient); (try clear carry); (try clear k); (try clear j); (try clear q); (try clear ten); (try clear nine); (try clear eleven); (try clear early); (try clear coefficient1511); (try clear initial); (try clear tails); (try clear no_eleven); (try clear original); (try clear p); (try clear third); (try clear twelfth); (try clear extra); (try clear r); omega)
      · apply Or.inl
        rcases initial with initialFirst | initialSecond | initialThird <;> ((try clear second); (try clear first); (try clear small); (try clear branches); (try clear ten); (try clear nine); (try clear eleven); (try clear early); (try clear coefficient1511); (try clear initial); (try clear tails); (try clear no_eleven); (try clear original); (try clear p); (try clear third); (try clear twelfth); (try clear extra); (try clear r); omega)
    · rcases ten with ⟨q,k,carry,coefficient,branches⟩
      rcases branches with small | large
      · rcases initial with initialFirst | initialSecond | initialThird <;> ((try clear second); (try clear first); (try clear large); (try clear branches); (try clear coefficient); (try clear carry); (try clear k); (try clear j); (try clear q); (try clear ten); (try clear nine); (try clear eleven); (try clear early); (try clear coefficient1511); (try clear initial); (try clear tails); (try clear no_eleven); (try clear original); (try clear p); (try clear third); (try clear twelfth); (try clear extra); (try clear r); omega)
      · apply Or.inr
        rcases initial with initialFirst | initialSecond | initialThird <;> ((try clear second); (try clear first); (try clear small); (try clear branches); (try clear j); (try clear ten); (try clear nine); (try clear eleven); (try clear early); (try clear coefficient1511); (try clear initial); (try clear tails); (try clear no_eleven); (try clear original); (try clear p); (try clear third); (try clear twelfth); (try clear extra); (try clear r); omega)
    · exact False.elim (no_eleven eleven.1)
  have coefficient1511 : A 15 11=11 := by
    have initial := original.initial
    rcases tails with nine | ten <;> rcases initial with initialFirst | initialSecond | initialThird <;> ((try clear second); (try clear first); (try clear large); (try clear small); (try clear branches); (try clear coefficient); (try clear carry); (try clear k); (try clear j); (try clear q); (try clear eleven); (try clear early); (try clear coefficient1511); (try clear initial); (try clear tails); (try clear no_eleven); (try clear original); (try clear p); (try clear third); (try clear twelfth); (try clear extra); (try clear r); omega)
  have early : A 13 12=11 ∧ A 14 12=3 := by
    rcases original.early_rows with nine | eleven <;> ((try clear second); (try clear first); (try clear large); (try clear small); (try clear branches); (try clear coefficient); (try clear carry); (try clear k); (try clear j); (try clear q); (try clear ten); (try clear early); (try clear initial); (try clear tails); (try clear no_eleven); (try clear original); (try clear p); (try clear third); (try clear twelfth); (try clear extra); (try clear r); omega)
  exact ⟨original,early.1,early.2,coefficient1511,tails⟩

/-- Both original tails remain correlated with the full shared prefix.
No low row-twelve inlet is selected or reconstructed. -/
theorem seventeen_two_tail_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (base : SeventeenBaseProfile A L H) (one : L 15 10=1) :
    GenericTwoTailProfile A L H := by
  exact two_tail_profile r extra twelfth third (seventeen_one_successor_core r extra base one)

#print axioms UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile.seventeen_one_successor_core
#print axioms UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile.seventeen_two_tail_core
end UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile
