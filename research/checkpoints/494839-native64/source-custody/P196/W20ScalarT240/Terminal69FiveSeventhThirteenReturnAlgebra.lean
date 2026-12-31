import P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedAlgebra
import P196.W20ScalarT240.Terminal76OneSixthNextFifthAlgebra
import P196.W20ScalarT240.Terminal0SixOneFifthAlgebra

namespace W20ScalarT240.Terminal69FiveSeventhThirteenReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seventh76 (z g : Nat) : Nat := z%10+(z+g)%10
def sixth77 (u h : Nat) : Nat := u%10+(9+(u+h)/10)%10
def sixth78 (r j : Nat) : Nat := (r+1)%10+(r+j)%10
def sixth79 (s k : Nat) : Nat := s%10+2+(s+k)/10
def nextSixth (t l : Nat) : Nat := t%10+(t+l)%10
def firstFifth (n k : Nat) : Nat := (n+1)%10+(10+(n+k)/10)%10

theorem early_thirteen (r a u v c w : Nat)
    (port : Terminal69FiveSeventhColumnRefined.EarlyPort r a u v c w)
    (r13 : r=13) : a=0 ∧ u=6 ∧ v=9 ∧ c=1 ∧ w=9 := by
  unfold Terminal69FiveSeventhColumnRefined.EarlyPort at port
  omega

theorem late_thirteen (d e f t p z u v n r a c a76 : Nat)
    (hd : d≤1) (he : e≤1) (hf : f≤1)
    (im72 : t=Terminal69FiveSeventhColumnRefined.seventh73 9 d)
    (im73 : p=Terminal69FiveSeventhColumnRefined.seventh74 t e)
    (im74 : z=Terminal69FiveSeventhColumnRefined.seventh75 u p f)
    (gate73 : a=(t+e)/10)
    (incoming : Terminal73TenSixthIncoming.IncomingPort 10 u v n r a c a76) :
    t=15+d ∧ a=1 ∧ u=2 ∧ v=4 ∧ c=0 ∧ n=9 ∧
      r=10+a76 ∧ p=11+2*d+e ∧ z=4+2*d+e := by
  have td : t=15+d := by
    have choices : d=0 ∨ d=1 := by omega
    rcases choices with rfl | rfl
    · change t=15 at im72
      omega
    · change t=16 at im72
      omega
  have aone : a=1 := by omega
  have incoming_fields : u=2 ∧ v=4 ∧ c=0 ∧ n=9 ∧ r=10+a76 := by
    unfold Terminal73TenSixthIncoming.IncomingPort at incoming
    omega
  have u2 := incoming_fields.1
  have pformula : p=11+2*d+e := by
    change p=(t+1)%10+(t+e)%10 at im73
    have first : (t+1)%10=t+1-10 := by omega
    have second : (t+e)%10=t+e-10 := by omega
    rw [first,second] at im73
    omega
  have zformula : z=4+2*d+e := by
    rw [u2] at im74
    change z=(p+0)%10+(2+(p+f)/10)%10 at im74
    have quotient : (p+f)/10=1 := by omega
    have residue : p%10=p-10 := by omega
    rw [Nat.add_zero,quotient,residue] at im74
    omega
  exact ⟨td,aone,incoming_fields.1,incoming_fields.2.1,
    incoming_fields.2.2.1,incoming_fields.2.2.2.1,
    incoming_fields.2.2.2.2,pformula,zformula⟩

theorem image75_seventh (z g : Nat) :
    (step 75 [10,10,9,11,10,4,z] g).getD 6 0=seventh76 z g := by
  change (z+0)%10+(z+g)%10=z%10+(z+g)%10
  rw [Nat.add_zero]

theorem image76_sixth (u h : Nat) :
    (step 76 [1,2,0,4,1,9,u] h).getD 5 0=sixth77 u h := by
  change (u+0)%10+(9+(u+h)/10)%10=u%10+(9+(u+h)/10)%10
  rw [Nat.add_zero]

theorem image77_sixth (r j : Nat) :
    (step 77 [3,2,4,5,11,r] j).getD 5 0=sixth78 r j := by rfl

theorem image78_sixth (s k : Nat) (hs : s≤18) (hk : k≤1) :
    (step 78 [7,4,8,11,2,s] k).getD 5 0=sixth79 s k := by
  change (s+0)%10+(2+(s+k)/10)%10=s%10+2+(s+k)/10
  have quotient : (s+k)/10≤1 := by omega
  have small : 2+(s+k)/10<10 := by omega
  rw [Nat.add_zero,Nat.mod_eq_of_lt small]
  omega

theorem image79_sixth (t l : Nat) :
    (step 79 [8,11,12,10,4,t] l).getD 5 0=nextSixth t l := by
  change (t+0)%10+(t+l)%10=t%10+(t+l)%10
  rw [Nat.add_zero]

theorem image0_fifth (n k : Nat) :
    (step 0 [17,3,6,1,10,n] k).getD 4 0=firstFifth n k := by rfl

theorem seventh76_bounds (z g u : Nat)
    (hz : 4≤z ∧ z≤7) (hg : g≤1) (image : u=seventh76 z g) :
    u=2*z+g ∧ 8≤u ∧ u≤15 := by
  change u=z%10+(z+g)%10 at image
  rw [Nat.mod_eq_of_lt (by omega : z<10),
    Nat.mod_eq_of_lt (by omega : z+g<10)] at image
  omega

theorem flow_ten_low (r s t z b c d : Nat)
    (port : Terminal76OneSixthNextFifth.Flow r s t z b c d)
    (r10 : r=10) : b=0 := by
  unfold Terminal76OneSixthNextFifth.Flow at port
  omega

theorem source76_high (u h r j a b : Nat)
    (hu : 8≤u ∧ u≤15) (hh : h≤1) (hj : j≤1) (ha : a≤1)
    (gate76 : a=(u+h)/10) (image : r=sixth77 u h)
    (gate77 : b=(r+j)/10) (zero_low : a=0 → b=0) :
    a=1 := by
  by_cases zero : a=0
  · have bzero := zero_low zero
    have usmall : u<10 := by omega
    have quotient : (u+h)/10=0 := gate76.symm.trans zero
    change r=u%10+(9+(u+h)/10)%10 at image
    rw [quotient,Nat.mod_eq_of_lt usmall] at image
    have rlarge : 17≤r := by omega
    omega
  · omega

theorem flow_eleven_not_eleven (r s t z b c d : Nat)
    (port : Terminal76OneSixthNextFifth.Flow r s t z b c d)
    (r11 : r=11) (not_eleven : z≠11) :
    b=0 ∧ s=2 ∧ t=4 ∧ d=1 ∧ z=10 := by
  unfold Terminal76OneSixthNextFifth.Flow at port
  omega

theorem next_sixth_bound (t l n : Nat)
    (ht : t≤12) (hl : l≤1) (gate : (t+l)/10=1)
    (image : n=nextSixth t l) : n≤5 ∨ n=9 := by
  have lower : 9≤t := by omega
  by_cases nine : t=9
  · have lone : l=1 := by omega
    rw [nine,lone] at image
    change n=9 at image
    exact Or.inr image
  · have lower10 : 10≤t := by omega
    change n=t%10+(t+l)%10 at image
    have first : t%10=t-10 := by omega
    have second : (t+l)%10=t+l-10 := by omega
    rw [first,second] at image
    exact Or.inl (by omega)

theorem return_sixth_small_or_nine
    (u h r j s k t l n : Nat)
    (hu : 8≤u ∧ u≤15) (hh : h≤1) (hj : j≤1)
    (hk : k≤1) (hl : l≤1)
    (gate76 : (u+h)/10=1) (image76 : r=sixth77 u h)
    (gate77 : (r+j)/10=0) (image77 : s=sixth78 r j)
    (image78 : t=sixth79 s k) (gate79 : (t+l)/10=1)
    (image79 : n=nextSixth t l) : s≤9 ∧ t≤12 ∧ (n≤5 ∨ n=9) := by
  have rimage : r=u%10 := by
    change r=u%10+(9+(u+h)/10)%10 at image76
    rw [gate76] at image76
    change r=u%10+0 at image76
    omega
  have slow : s≤9 := by
    by_cases small : u<10
    · have u9 : u=9 := by omega
      have r9 : r=9 := by rw [u9] at rimage; exact rimage
      have jzero : j=0 := by omega
      rw [r9,jzero] at image77
      change s=9 at image77
      omega
    · have rb : r≤5 := by omega
      change s=(r+1)%10+(r+j)%10 at image77
      rw [Nat.mod_eq_of_lt (by omega : r+1<10),
        Nat.mod_eq_of_lt (by omega : r+j<10)] at image77
      have sb : s≤12 := by omega
      by_cases ssmall : s<10
      · omega
      · have quotient : (s+k)/10=1 := by omega
        have residue : s%10=s-10 := by omega
        change t=s%10+2+(s+k)/10 at image78
        rw [quotient,residue] at image78
        have tb : t≤5 := by omega
        omega
  have tbound : t≤12 := by
    change t=s%10+2+(s+k)/10 at image78
    have quotient : (s+k)/10≤1 := by omega
    have residue : s%10=s := Nat.mod_eq_of_lt (by omega)
    rw [residue] at image78
    omega
  exact ⟨slow,tbound,next_sixth_bound t l n tbound hl gate79 image79⟩

theorem first_fifth_bound (n k w : Nat)
    (hn : n≤5 ∨ n=9) (hk : k≤1) (image : w=firstFifth n k) :
    w≤6 := by
  change w=(n+1)%10+(10+(n+k)/10)%10 at image
  rcases hn with small | nine
  · have quotient : (n+k)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [quotient,Nat.mod_eq_of_lt (by omega : n+1<10)] at image
    omega
  · rw [nine] at image
    have quotient : (9+k)/10≤1 := by omega
    have residue : (10+(9+k)/10)%10=(9+k)/10 := by omega
    rw [residue] at image
    omega

theorem first_cut_zero (w l a : Nat)
    (hw : w≤6) (hl : l≤1) (link : a=(w+l)/10) : a=0 := by
  rw [link]
  exact Nat.div_eq_of_lt (by omega)

theorem same_source_ten_four (z y p a : Nat)
    (port : Terminal0SixOneFifth.SourcePort z y p a)
    (z10 : z=10) (a0 : a=0) : y=2 ∧ p=4 := by
  unfold Terminal0SixOneFifth.SourcePort at port
  omega

#print axioms early_thirteen
#print axioms late_thirteen
#print axioms image75_seventh
#print axioms image76_sixth
#print axioms image77_sixth
#print axioms image78_sixth
#print axioms image79_sixth
#print axioms image0_fifth
#print axioms seventh76_bounds
#print axioms flow_ten_low
#print axioms source76_high
#print axioms flow_eleven_not_eleven
#print axioms next_sixth_bound
#print axioms return_sixth_small_or_nine
#print axioms first_fifth_bound
#print axioms first_cut_zero
#print axioms same_source_ten_four
end W20ScalarT240.Terminal69FiveSeventhThirteenReturn
