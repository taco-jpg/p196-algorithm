import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineSixthAlgebra
import P196.W20ScalarT240.Terminal73FifteenLateRefinedAlgebra

namespace W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOne
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

theorem image69_four (a : Fin 2) :
    (step 69 [12,10,1,2] a.val).take 4=[5,1,3,4+a.val] := by
  rcases bit_cases a.val (Nat.le_of_lt_succ a.isLt) with h | h <;>
    simp only [h] <;> rfl

theorem image69_five (q a : Nat) :
    (step 69 [12,10,1,2,q] a).getD 4 0=q%10+(q+a)%10 := by
  rfl

theorem fifth69_upper (z h : Nat) (hz : z≤18) (hh : h≤1) :
    Terminal65SeventeenElevenTwelveNineSixth.five69 z h≤11 := by
  unfold Terminal65SeventeenElevenTwelveNineSixth.five69
  have quotient : (z+h)/10≤1 := by omega
  have right : (11+(z+h)/10)%10=1+(z+h)/10 := by omega
  rw [right]
  by_cases low : z≤8
  · have rem : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [rem]
    omega
  · have rem : (z+1)%10=z+1-10 := by omega
    rw [rem]
    omega

theorem fifth69_selected (q a : Nat) (hq : q≤11) (ha : a≤1)
    (source : (q+a)/10=1)
    (image : q%10+(q+a)%10=2 ∨ q%10+(q+a)%10=11) :
    q=11 ∧ a=0 := by
  rcases image with two | eleven
  · constructor <;> omega
  · omega

private theorem fifth69_eleven_inverse (z h : Nat)
    (hz : z≤18) (hh : h≤1)
    (image : 11=Terminal65SeventeenElevenTwelveNineSixth.five69 z h) :
    z=18 := by
  unfold Terminal65SeventeenElevenTwelveNineSixth.five69 at image
  have quotient : (z+h)/10≤1 := by omega
  have right : (11+(z+h)/10)%10=1+(z+h)/10 := by omega
  rw [right] at image
  by_cases low : z≤8
  · have rem : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [rem] at image
    omega
  · have rem : (z+1)%10=z+1-10 := by omega
    rw [rem] at image
    omega

private theorem sixth68_eighteen_inverse (l g : Nat)
    (hl : l≤18) (hg : g≤1) (gate : (l+g)/10=0)
    (image : 18=Terminal65SeventeenElevenTwelveNineSixth.six68 l g) :
    l=8 ∧ g=1 := by
  unfold Terminal65SeventeenElevenTwelveNineSixth.six68 at image
  constructor <;> omega

private theorem sixth67_eight_inverse (n f : Nat)
    (hn : n≤18) (hf : f≤1) (gate : (n+f)/10=1)
    (image : 8=Terminal65SeventeenElevenTwelveNineSixth.six67 n f) :
    n=18 := by
  unfold Terminal65SeventeenElevenTwelveNineSixth.six67 at image
  rw [gate] at image
  change 8=n%10 at image
  omega

private theorem sixth66_eighteen_inverse (y e : Nat)
    (hy : y≤18) (he : e≤1) (gate : (y+e)/10=0)
    (image : 18=Terminal65SeventeenElevenTwelveNineSixth.six66 y e) :
    y=8 ∧ e=1 := by
  unfold Terminal65SeventeenElevenTwelveNineSixth.six66 at image
  constructor <;> omega

theorem incoming65_eight (y n l z q e f g h : Nat)
    (hy : y≤18) (hn : n≤18) (hl : l≤18) (hz : z≤18)
    (he : e≤1) (hf : f≤1) (hg : g≤1) (hh : h≤1)
    (ne : n=Terminal65SeventeenElevenTwelveNineSixth.six66 y e)
    (le : l=Terminal65SeventeenElevenTwelveNineSixth.six67 n f)
    (ze : z=Terminal65SeventeenElevenTwelveNineSixth.six68 l g)
    (qe : q=Terminal65SeventeenElevenTwelveNineSixth.five69 z h)
    (source : (y+e)/10=0) (first : (n+f)/10=1)
    (middle : (l+g)/10=0) (q11 : q=11) :
    y=8 ∧ e=1 ∧ n=18 ∧ l=8 ∧ g=1 ∧ z=18 := by
  have z18 := fifth69_eleven_inverse z h hz hh (q11.symm.trans qe)
  have lg := sixth68_eighteen_inverse l g hl hg middle (z18.symm.trans ze)
  have n18 := sixth67_eight_inverse n f hn hf first (lg.1.symm.trans le)
  have ye := sixth66_eighteen_inverse y e hy he source (n18.symm.trans ne)
  exact ⟨ye.1,ye.2,n18,lg.1,lg.2,z18⟩

theorem image69_six (s a : Nat) :
    (step 69 [12,10,1,2,11,s] a).getD 5 0=(s+1)%10+(s+a)%10 := by
  rfl

theorem image70_six (u b : Nat) (hu : u≤18) (hb : b≤1) :
    (step 70 [5,1,3,5,2,u] b).getD 5 0=u%10+2+(u+b)/10 := by
  change u%10+(2+(u+b)/10)%10=u%10+2+(u+b)/10
  have quotient : (u+b)/10≤1 := by omega
  omega

theorem image71_six (v c : Nat) :
    (step 71 [13,6,4,8,7,v] c).getD 5 0=v%10+(v+c)%10 := by
  rfl

theorem image72_five (w d : Nat) (hw : w≤18) (hd : d≤1) :
    ((step 72 [7,13,8,16,15,w] d).take 5).getD 4 0=
      (w+1)%10+5+(w+d)/10 := by
  change (w+1)%10+(15+(w+d)/10)%10=(w+1)%10+5+(w+d)/10
  have quotient : (w+d)/10≤1 := by omega
  omega

private theorem middle71_twelve (v c w d x : Nat)
    (hv : v≤12) (hc : c≤1) (hd : d≤1)
    (gate : (v+c)/10=1)
    (we : w=v%10+(v+c)%10)
    (xe : x=(w+1)%10+5+(w+d)/10) (lower : 10≤x) :
    v=12 ∧ w=4+c ∧ x=10+c := by
  have values : v=9 ∨ v=10 ∨ v=11 ∨ v=12 := by omega
  have v12 : v=12 := by
    rcases values with v9 | v10 | v11 | v12
    · rcases bit_cases c hc with c0 | c1 <;> omega
    · rcases bit_cases c hc with c0 | c1 <;> omega
    · rcases bit_cases c hc with c0 | c1 <;> omega
    · exact v12
  exact ⟨v12,by omega,by omega⟩

private theorem first70_nine (u b v : Nat) (hu : u≤18) (hb : b≤1)
    (ve : v=u%10+2+(u+b)/10) (v12 : v=12) : u=9 ∧ b=1 := by
  have quotient : (u+b)/10≤1 := by omega
  have remainder : u%10<10 := Nat.mod_lt u (by decide)
  constructor <;> omega

private theorem source69_nine (s a u : Nat) (hs : s≤18) (ha : a≤1)
    (source : (s+a)/10=0)
    (ue : u=(s+1)%10+(s+a)%10) (u9 : u=9) :
    (s=4 ∨ s=9) ∧ a=0 := by
  constructor
  · omega
  · omega

theorem late_selected (s u v w x a b c d : Nat)
    (hs : s≤18) (hu : u≤18)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (ue : u=(s+1)%10+(s+a)%10)
    (ve : v=u%10+2+(u+b)/10)
    (we : w=v%10+(v+c)%10)
    (xe : x=(w+1)%10+5+(w+d)/10)
    (source : (s+a)/10=0) (middle : (v+c)/10=1) (lower : 10≤x) :
    (s=4 ∨ s=9) ∧ a=0 ∧ u=9 ∧ b=1 ∧ v=12 ∧ w=4+c ∧ x=10+c := by
  have quotient : (u+b)/10≤1 := by omega
  have remainder : u%10<10 := Nat.mod_lt u (by decide)
  have upper : v≤12 := by omega
  have selected := middle71_twelve v c w d x upper hc hd middle we xe lower
  have ub := first70_nine u b v hu hb ve selected.1
  have sa := source69_nine s a u hs ha source ue ub.1
  exact ⟨sa.1,sa.2,ub.1,ub.2,selected.1,selected.2.1,selected.2.2⟩

theorem low70_six_zero (left : Nat) (hl : left≤1) :
    (norm [5,1,3,5,2,9] left).2=0 := by
  rcases bit_cases left hl with rfl | rfl <;> rfl

theorem source73_ten (a c r : Nat)
    (port : Terminal73FifteenLateRefined.SourcePort 10 a c r) :
    a=1 ∧ c=0 ∧ r=5 := by
  unfold Terminal73FifteenLateRefined.SourcePort at port
  rcases port with ⟨r5,h⟩ | ⟨r7,h⟩ | ⟨r8,h⟩
  all_goals rcases h with h | h | h
  all_goals rcases h with ⟨hx,ha,hc⟩
  all_goals exact ⟨by omega,by omega,by omega⟩

theorem next_one (r y z t e g : Nat) (he : e≤1) (hg : g≤1)
    (r5 : r=5)
    (ye : y=r%10+(r+e)%10)
    (ze : z=y%10+9)
    (te : t=(z+1)%10+(z+g)%10)
    (cover : t=1 ∨ t=10) : e=1 ∧ g=0 ∧ t=1 := by
  rcases bit_cases e he with e0 | e1
  · rcases bit_cases g hg with g0 | g1 <;> rcases cover with one | ten <;> omega
  · have g0 : g=0 := by
      rcases bit_cases g hg with g0 | g1
      · exact g0
      · rcases cover with one | ten <;> omega
    exact ⟨e1,g0,by omega⟩

#print axioms image69_four
#print axioms image69_five
#print axioms fifth69_upper
#print axioms fifth69_selected
#print axioms incoming65_eight
#print axioms image69_six
#print axioms image70_six
#print axioms image71_six
#print axioms image72_five
#print axioms late_selected
#print axioms low70_six_zero
#print axioms source73_ten
#print axioms next_one

end W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOne
