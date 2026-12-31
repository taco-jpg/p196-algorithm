import P196.W20ScalarT240.Terminal69FiveSeventhThirteenReturnAlgebra
import P196.W20ScalarT240.Terminal2FifteenFifthAlgebra

namespace W20ScalarT240.Terminal69FiveSeventhReturnSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def firstFifth (z n k : Nat) : Nat :=
  (n+z/10)%10+(z+(n+k)/10)%10
def secondFifth (w l : Nat) : Nat := w%10+(w+l)%10
abbrev thirdFifth := Terminal2FifteenFifth.x3
def fourthFifth (x c : Nat) : Nat := (x+1)%10+(x+c)%10
def fifthFourth (y d : Nat) : Nat := y%10+(y+d)/10

theorem image0_fifth (z n k : Nat) :
    (step 0 [17,3,6,1,z,n] k).getD 4 0=firstFifth z n k := by rfl

theorem image1_fifth (y w l : Nat) (hy : y=2 ∨ y=6) :
    (step 1 [11,9,7,y,w] l).getD 4 0=secondFifth w l := by
  rcases hy with rfl | rfl <;> rfl

theorem image3_fifth (x c : Nat) :
    (step 3 [9,13,5,10,x] c).getD 4 0=fourthFifth x c := by rfl

theorem image4_fourth (y d : Nat) (hy : y≤18) (hd : d≤1) :
    (step 4 [0,7,12,0,y] d).getD 3 0=fifthFourth y d := by
  change (y+0)%10+(0+(y+d)/10)%10=y%10+(y+d)/10
  have quotient : (y+d)/10≤1 := by omega
  rw [Nat.add_zero,Nat.zero_add,Nat.mod_eq_of_lt (by omega : (y+d)/10<10)]

theorem incoming_four_thirteen (p b c d : Nat)
    (values : p=4 ∨ p=13)
    (port : Terminal2FifteenPorts.IncomingPort p b c d) :
    Terminal2FifteenPorts.v3 p b=10 ∧
      Terminal2FifteenPorts.w4 (Terminal2FifteenPorts.v3 p b) c=0 ∧
      c=0 ∧
      Terminal2FifteenPorts.t5
        (Terminal2FifteenPorts.w4 (Terminal2FifteenPorts.v3 p b) c) d=3 := by
  rcases port with three | six | eight
  · rcases three.2 with first | second | third
    · rcases values with hp | hp <;>
        rcases first.1 with bad | bad <;> omega
    · exact ⟨second.2.1,second.2.2.1,second.2.2.2,three.1⟩
    · rcases values with hp | hp <;>
        rcases third.1 with bad | bad <;> omega
  · rcases values with hp | hp <;>
      rcases six.2.1 with bad | bad <;> omega
  · rcases values with hp | hp <;>
      rcases eight.2.1 with bad | bad <;> omega

theorem last_gate_values (y d u e : Nat)
    (hy : y≤18) (hd : d≤1) (he : e≤1)
    (image : u=fifthFourth y d) (gate : (u+e)/10=1) :
    (y=9 ∨ y=18) ∧ (u=9 ∨ u=10) := by
  have ub : u≤10 := by
    have quotient : (y+d)/10≤1 := by omega
    change u=y%10+(y+d)/10 at image
    omega
  have lower : 9≤u := by omega
  have us : u=9 ∨ u=10 := by omega
  by_cases small : y<10
  · have y9 : y=9 := by
      by_cases below : y≤8
      · have quotient : (y+d)/10=0 := Nat.div_eq_of_lt (by omega)
        change u=y%10+(y+d)/10 at image
        rw [quotient,Nat.mod_eq_of_lt small] at image
        omega
      · omega
    exact ⟨Or.inl y9,us⟩
  · have ylower : 10≤y := by omega
    have quotient : (y+d)/10=1 := by omega
    have residue : y%10=y-10 := by omega
    change u=y%10+(y+d)/10 at image
    rw [quotient,residue] at image
    exact ⟨Or.inr (by omega),us⟩

def MiddlePort (x c y d u e : Nat) : Prop :=
  (x=4 ∧ c=0 ∧ y=9 ∧ u=9+d ∧ 1≤d+e) ∨
  (x=8 ∧ c=1 ∧ y=18 ∧ u=9 ∧ e=1) ∨
  (x=9 ∧ c=0 ∧ y=9 ∧ u=9+d ∧ 1≤d+e)

theorem middle_port (x c y d u e : Nat)
    (hc : c≤1) (hd : d≤1) (he : e≤1)
    (gate3 : (x+c)/10=0)
    (image3 : y=fourthFifth x c)
    (image4 : u=fifthFourth y d)
    (gate5 : (u+e)/10=1) : MiddlePort x c y d u e := by
  have xb : x≤9 := by omega
  have yb : y≤18 := by
    change y=(x+1)%10+(x+c)%10 at image3
    omega
  have last := last_gate_values y d u e yb hd he image4 gate5
  rcases last.1 with y9 | y18
  · have quotient : (9+d)/10=d := by omega
    have uvalue : u=9+d := by
      change u=y%10+(y+d)/10 at image4
      rw [y9,quotient] at image4
      exact image4
    have bitgate : 1≤d+e := by omega
    by_cases x9 : x=9
    · have czero : c=0 := by omega
      exact Or.inr (Or.inr ⟨x9,czero,y9,uvalue,bitgate⟩)
    · have xs : x≤8 := by omega
      have first : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
      have second : (x+c)%10=x+c := Nat.mod_eq_of_lt (by omega)
      change y=(x+1)%10+(x+c)%10 at image3
      rw [first,second] at image3
      exact Or.inl ⟨by omega,by omega,y9,uvalue,bitgate⟩
  · have quotient : (18+d)/10=1 := by omega
    have u9 : u=9 := by
      change u=y%10+(y+d)/10 at image4
      rw [y18,quotient] at image4
      exact image4
    have eone : e=1 := by omega
    have xs : x≤8 := by
      by_cases x9 : x=9
      · have czero : c=0 := by omega
        rw [x9,czero] at image3
        change y=9 at image3
        omega
      · omega
    have first : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    have second : (x+c)%10=x+c := Nat.mod_eq_of_lt (by omega)
    change y=(x+1)%10+(x+c)%10 at image3
    rw [first,second] at image3
    exact Or.inr (Or.inl ⟨by omega,by omega,y18,u9,eone⟩)

theorem middle_values (x c y d u e : Nat) (hd : d≤1)
    (port : MiddlePort x c y d u e) :
    (x=4 ∨ x=8 ∨ x=9) ∧ (u=9 ∨ u=10) := by
  rcases port with four | eight | nine
  · exact ⟨Or.inl four.1,by omega⟩
  · exact ⟨Or.inr (Or.inl eight.1),Or.inl eight.2.2.2.1⟩
  · exact ⟨Or.inr (Or.inr nine.1),by omega⟩

theorem phase2_four_source_values (z b x : Nat)
    (hz : z≤13) (hb : b≤1)
    (image : x=thirdFifth 4 z b) (values : x=4 ∨ x=8 ∨ x=9) :
    z=0 ∨ z=4 ∨ z=5 ∨ z=13 := by
  have quotient : (z+b)/10≤1 := by omega
  have highsmall : 4+(z+b)/10<10 := by omega
  change x=(z+0)%10+(4+(z+b)/10)%10 at image
  rw [Nat.add_zero,Nat.mod_eq_of_lt highsmall] at image
  by_cases small : z<10
  · rw [Nat.mod_eq_of_lt small] at image
    have lower : z≤5 := by rcases values with h | h | h <;> omega
    have zero : (z+b)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [zero] at image
    rcases values with h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · have lower : 10≤z := by omega
    have one : (z+b)/10=1 := by omega
    have residue : z%10=z-10 := by omega
    rw [one,residue] at image
    exact Or.inr (Or.inr (Or.inr (by rcases values with h | h | h <;> omega)))

theorem phase2_thirteen_source_values (z b x : Nat)
    (hz : z≤9) (hb : b≤1)
    (image : x=thirdFifth 13 z b) (values : x=4 ∨ x=8 ∨ x=9) :
    (z=0 ∨ z=4 ∨ z=5 ∨ z=9) ∧ (z=9 → b=1) := by
  have quotient : (z+b)/10≤1 := by omega
  have residue : (13+(z+b)/10)%10=3+(z+b)/10 := by omega
  change x=(z+1)%10+(13+(z+b)/10)%10 at image
  rw [residue] at image
  by_cases nine : z=9
  · have q : (9+b)/10=b := by omega
    rw [nine,q] at image
    change x=0+(3+b) at image
    have bone : b=1 := by rcases values with h | h | h <;> omega
    exact ⟨Or.inr (Or.inr (Or.inr nine)),fun _ => bone⟩
  · have small : z≤8 := by omega
    have q : (z+b)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [q,Nat.mod_eq_of_lt (by omega : z+1<10)] at image
    have choice : z=0 ∨ z=4 ∨ z=5 ∨ z=9 := by
      rcases values with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    exact ⟨choice,fun bad => False.elim (nine bad)⟩

theorem thirteen_second_bound (n k w l z : Nat)
    (hn : n≤5 ∨ n=9) (hk : k≤1) (hl : l≤1)
    (image0 : w=firstFifth 10 n k)
    (image1 : z=secondFifth w l) : z≤13 := by
  change w=Terminal69FiveSeventhThirteenReturn.firstFifth n k at image0
  have wb := Terminal69FiveSeventhThirteenReturn.first_fifth_bound n k w hn hk image0
  change z=w%10+(w+l)%10 at image1
  rw [Nat.mod_eq_of_lt (by omega : w<10),
    Nat.mod_eq_of_lt (by omega : w+l<10)] at image1
  omega

theorem thirteen_return_values (n k w l z : Nat)
    (hn : n≤5 ∨ n=9) (hk : k≤1) (hl : l≤1)
    (image0 : w=firstFifth 10 n k)
    (image1 : z=secondFifth w l)
    (values : z=0 ∨ z=4 ∨ z=5 ∨ z=13) :
    (n=1 ∨ n=5 ∨ n=9) ∧ (n+k)/10=0 := by
  rcases hn with small | nine
  · have q : (n+k)/10=0 := Nat.div_eq_of_lt (by omega)
    change w=(n+1)%10+(10+(n+k)/10)%10 at image0
    rw [q,Nat.mod_eq_of_lt (by omega : n+1<10)] at image0
    have wvalue : w=n+1 := by omega
    have wb : w≤6 := by omega
    change z=w%10+(w+l)%10 at image1
    rw [Nat.mod_eq_of_lt (by omega : w<10),
      Nat.mod_eq_of_lt (by omega : w+l<10)] at image1
    have choice : n=1 ∨ n=5 := by rcases values with h | h | h | h <;> omega
    have all : n=1 ∨ n=5 ∨ n=9 := by
      rcases choice with one | five
      · exact Or.inl one
      · exact Or.inr (Or.inl five)
    exact ⟨all,q⟩
  · have q : (9+k)/10=k := by omega
    change w=(n+1)%10+(10+(n+k)/10)%10 at image0
    rw [nine,q] at image0
    change w=0+(10+k)%10 at image0
    have residue : (10+k)%10=k := by omega
    rw [residue,Nat.zero_add] at image0
    change z=w%10+(w+l)%10 at image1
    have wb : w≤1 := by omega
    rw [Nat.mod_eq_of_lt (by omega : w<10),
      Nat.mod_eq_of_lt (by omega : w+l<10)] at image1
    have zsmall : z≤3 := by omega
    have zero : z=0 := by rcases values with h | h | h | h <;> omega
    have kzero : k=0 := by omega
    exact ⟨Or.inr (Or.inr nine),by rw [nine,kzero]⟩

theorem fourteen_second_bound (n k w l z : Nat)
    (hn : 13≤n ∧ n≤17) (hk : k≤1) (hl : l≤1)
    (image0 : w=firstFifth 5 n k)
    (gate1 : (w+l)/10=1)
    (image1 : z=secondFifth w l) : z≤9 := by
  have q : (n+k)/10=1 := by omega
  have residue : n%10=n-10 := by omega
  change w=(n+0)%10+(5+(n+k)/10)%10 at image0
  rw [Nat.add_zero,q,residue] at image0
  have wb : 9≤w ∧ w≤13 := by omega
  by_cases nine : w=9
  · have lone : l=1 := by omega
    rw [nine,lone] at image1
    change z=9 at image1
    omega
  · have lower : 10≤w := by omega
    have first : w%10=w-10 := by omega
    have second : (w+l)%10=w+l-10 := by omega
    change z=w%10+(w+l)%10 at image1
    rw [first,second] at image1
    omega

theorem fourteen_return_values (n k w l z : Nat)
    (hn : 13≤n ∧ n≤17) (hk : k≤1) (hl : l≤1)
    (image0 : w=firstFifth 5 n k)
    (gate1 : (w+l)/10=1)
    (image1 : z=secondFifth w l)
    (values : z=0 ∨ z=4 ∨ z=5 ∨ z=9) :
    n=13 ∨ n=14 ∨ n=16 := by
  have q : (n+k)/10=1 := by omega
  have residue : n%10=n-10 := by omega
  change w=(n+0)%10+(5+(n+k)/10)%10 at image0
  rw [Nat.add_zero,q,residue] at image0
  have wvalue : w=n-4 := by omega
  by_cases first : n=13
  · exact Or.inl first
  · have lower : 14≤n := by omega
    have wb : 10≤w ∧ w≤13 := by omega
    have r1 : w%10=w-10 := by omega
    have r2 : (w+l)%10=w+l-10 := by omega
    change z=w%10+(w+l)%10 at image1
    rw [r1,r2] at image1
    have zbound : z≤7 := by omega
    have choice : n=14 ∨ n=16 := by rcases values with h | h | h | h <;> omega
    exact Or.inr choice

#print axioms image0_fifth
#print axioms image1_fifth
#print axioms image3_fifth
#print axioms image4_fourth
#print axioms incoming_four_thirteen
#print axioms last_gate_values
#print axioms middle_port
#print axioms middle_values
#print axioms phase2_four_source_values
#print axioms phase2_thirteen_source_values
#print axioms thirteen_second_bound
#print axioms thirteen_return_values
#print axioms fourteen_second_bound
#print axioms fourteen_return_values
end W20ScalarT240.Terminal69FiveSeventhReturnSixth
