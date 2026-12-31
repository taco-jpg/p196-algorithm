import P196.W20ScalarT240.Terminal5TenThreeNineIncomingAlgebra

namespace W20ScalarT240.Terminal5TenThreeNineR13Four
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seventh0_to_sixth1 (s a : Nat) : Nat :=
  (s+1)%10+(9+(s+a)/10)%10
def normal_zero (s a : Nat) : Nat := s%10+(s+a)%10
def source_zero (s a : Nat) : Nat := s%10+(0+(s+a)/10)%10

theorem phase2_four_zero (z b : Nat) (hz : z≤13) (hb : b≤1)
    (image : 4=Terminal2FifteenFifth.x3 4 z b) : z=0 := by
  have quotient : (z+b)/10≤1 := by omega
  have highsmall : 4+(z+b)/10<10 := by omega
  change 4=(z+0)%10+(4+(z+b)/10)%10 at image
  rw [Nat.add_zero,Nat.mod_eq_of_lt highsmall] at image
  by_cases small : z<10
  · rw [Nat.mod_eq_of_lt small] at image
    omega
  · have one : (z+b)/10=1 := by omega
    have residue : z%10=z-10 := by omega
    rw [one,residue] at image
    omega

theorem zero_seed (n k w l : Nat)
    (ns : n=1 ∨ n=5 ∨ n=9) (hk : k≤1) (hl : l≤1)
    (image0 : w=Terminal69FiveSeventhReturnSixth.firstFifth 10 n k)
    (image1 : 0=Terminal69FiveSeventhReturnSixth.secondFifth w l) :
    n=9 ∧ k=0 ∧ w=0 ∧ l=0 := by
  rcases ns with rfl | rfl | rfl
  · have q : (1+k)/10=0 := Nat.div_eq_of_lt (by omega)
    have w2 : w=2 := by
      change w=(1+1)%10+(10+(1+k)/10)%10 at image0
      rw [q] at image0
      exact image0
    change 0=w%10+(w+l)%10 at image1
    rw [w2,Nat.mod_eq_of_lt (by omega : 2+l<10)] at image1
    omega
  · have q : (5+k)/10=0 := Nat.div_eq_of_lt (by omega)
    have w6 : w=6 := by
      change w=(5+1)%10+(10+(5+k)/10)%10 at image0
      rw [q] at image0
      exact image0
    change 0=w%10+(w+l)%10 at image1
    rw [w6,Nat.mod_eq_of_lt (by omega : 6+l<10)] at image1
    omega
  · have q : (9+k)/10=k := by omega
    have high : (10+k)%10=k := by omega
    change w=(9+1)%10+(10+(9+k)/10)%10 at image0
    rw [q,high] at image0
    have wk : w=k := by simpa only [Nat.zero_add] using image0
    change 0=w%10+(w+l)%10 at image1
    rw [wk,Nat.mod_eq_of_lt (by omega : k<10),
      Nat.mod_eq_of_lt (by omega : k+l<10)] at image1
    exact ⟨rfl,by omega,by omega,by omega⟩

theorem image0_sixth (s a : Nat) :
    (step 0 [17,3,6,1,10,9,s] a).getD 5 0=seventh0_to_sixth1 s a := by rfl

theorem image1_sixth (s a : Nat) :
    (step 1 [11,9,7,2,0,s] a).getD 5 0=normal_zero s a := by rfl

theorem image2_sixth (s a : Nat) :
    (step 2 [3,9,15,4,0,s] a).getD 5 0=source_zero s a := by rfl

theorem image3_sixth (s a : Nat) :
    (step 3 [9,13,5,10,4,s] a).getD 5 0=normal_zero s a := by rfl

/-- The sixth-column contradiction keeps five different physical cuts.
No numerical search or finite transition table is a premise. -/
theorem r13_four_impossible (s0 a0 s1 a1 s2 a2 s3 a3 s4 a4 : Nat)
    (a2bound : a2≤1)
    (image0 : s1=seventh0_to_sixth1 s0 a0)
    (image1 : s2=normal_zero s1 a1)
    (image2 : s3=source_zero s2 a2)
    (image3 : s4=normal_zero s3 a3)
    (gate0 : (s0+a0)/10=0)
    (gate1 : (s1+a1)/10=0)
    (gate3 : (s3+a3)/10=0)
    (gate4 : (s4+a4)/10=0) : False := by
  change s1=(s0+1)%10+(9+(s0+a0)/10)%10 at image0
  rw [gate0] at image0
  have s1nine : s1=9 := by omega
  have a1zero : a1=0 := by omega
  rw [s1nine,a1zero] at image1
  change s2=18 at image1
  have q2 : (18+a2)/10=1 := by omega
  rw [image1] at image2
  change s3=8+(0+(18+a2)/10)%10 at image2
  rw [q2] at image2
  change s3=9 at image2
  have a3zero : a3=0 := by omega
  rw [image2,a3zero] at image3
  change s4=18 at image3
  omega

#print axioms phase2_four_zero
#print axioms zero_seed
#print axioms image0_sixth
#print axioms image1_sixth
#print axioms image2_sixth
#print axioms image3_sixth
#print axioms r13_four_impossible
end W20ScalarT240.Terminal5TenThreeNineR13Four
