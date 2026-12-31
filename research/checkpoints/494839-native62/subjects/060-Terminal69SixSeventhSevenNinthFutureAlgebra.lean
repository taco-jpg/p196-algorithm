import P196.W20ScalarT240.Terminal69SixSeventhSevenNinthAlgebra
import P196.W20ScalarT240.Terminal0SixOneFifthAlgebra

namespace W20ScalarT240.Terminal69SixSeventhSevenNinthFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def lowSixth77 (z g : Nat) : Nat := (z+1)%10+(17+(z+g)/10)%10
def sixth78 (r h : Nat) : Nat := r%10+(r+h)%10
def sixth79 (s i : Nat) : Nat := (s+1)%10+(9+(s+i)/10)%10
def nextSixth (t j : Nat) : Nat := t%10+(t+j)%10
def firstFifth (n k : Nat) : Nat := n%10+(5+(n+k)/10)%10

theorem seven_five_ancestor (t r d : Nat)
    (selected : Terminal69SixSeventhNinthAncestry.FirstPort 7 t)
    (hr : r≤18) (hd : d≤1)
    (image : 5=Terminal69SixSeventhNinthAncestry.ninth67 t r d) :
    t=15 ∧ r=9 ∧ d=0 := by
  have tc : t=6 ∨ t=15 := by
    unfold Terminal69SixSeventhNinthAncestry.FirstPort at selected
    omega
  have qbound : (r+d)/10≤1 := by omega
  rcases tc with six | fifteen
  · rw [six] at image
    change 5=(r+0)%10+(6+(r+d)/10)%10 at image
    have small : 6+(r+d)/10<10 := by omega
    rw [Nat.add_zero,Nat.mod_eq_of_lt small] at image
    omega
  · rw [fifteen] at image
    change 5=(r+1)%10+(15+(r+d)/10)%10 at image
    have residue : (15+(r+d)/10)%10=5+(r+d)/10 := by omega
    rw [residue] at image
    have zero : (r+d)/10=0 := by omega
    have rb : r≤9 := by omega
    exact ⟨fifteen,by omega,by omega⟩

theorem seven_low_gate (f v : Nat) (hf : f≤1)
    (link : v=(7+f)/10) : v=0 := by
  have small : 7+f<10 := by omega
  rw [Nat.div_eq_of_lt small] at link
  exact link

theorem low_fifth_flow (r s t z b c d : Nat)
    (selected : Terminal76OneSixthNextFifth.Flow r s t z b c d)
    (nine : r=9) : s=9 ∧ b=1 ∧ c=1 ∧ t=2 ∧ z=5+d := by
  unfold Terminal76OneSixthNextFifth.Flow at selected
  omega

theorem image76_low_sixth (z g : Nat) :
    (step 76 [1,2,0,4,1,17,z] g).getD 5 0=lowSixth77 z g := by
  rfl

theorem image77_sixth (r h : Nat) :
    (step 77 [3,2,4,5,9,r] h).getD 5 0=sixth78 r h := by
  change (r+0)%10+(r+h)%10=r%10+(r+h)%10
  rw [Nat.add_zero]

theorem image78_sixth (s i : Nat) :
    (step 78 [7,4,8,11,9,s] i).getD 5 0=sixth79 s i := by
  rfl

theorem image79_sixth (t j : Nat) :
    (step 79 [8,11,12,10,2,t] j).getD 5 0=nextSixth t j := by
  change (t+0)%10+(t+j)%10=t%10+(t+j)%10
  rw [Nat.add_zero]

theorem image0_fifth (n k : Nat) :
    (step 0 [17,3,6,1,5,n] k).getD 4 0=firstFifth n k := by
  change (n+0)%10+(5+(n+k)/10)%10=n%10+(5+(n+k)/10)%10
  rw [Nat.add_zero]

theorem seven_tail (z r s t f g h i : Nat)
    (hf : f≤1) (hg : g≤1) (hh : h≤1) (hi : i≤1)
    (image75 : z=Terminal69EightSeventhSeventeenFuture.seventh76 7 f)
    (image76 : r=lowSixth77 z g)
    (image77 : s=sixth78 r h)
    (image78 : t=sixth79 s i)
    (gate78 : (s+i)/10=1) :
    f=1 ∧ h=1 ∧ i=1 ∧ z=15 ∧ r=14 ∧ s=9 ∧ t=0 := by
  have zdef : z=14+f := by
    change z=7+(7+f)%10 at image75
    have small : 7+f<10 := by omega
    rw [Nat.mod_eq_of_lt small] at image75
    omega
  have zb : 14≤z ∧ z≤15 := by omega
  have q76 : (z+g)/10=1 := by omega
  have low76 : (z+1)%10=z-9 := by omega
  have rdef : r=13+f := by
    unfold lowSixth77 at image76
    rw [q76,low76] at image76
    change r=z-9+8 at image76
    omega
  have rb : 13≤r ∧ r≤14 := by omega
  have rmod : r%10=r-10 := by omega
  have rhmod : (r+h)%10=r+h-10 := by omega
  have sdef : s=6+2*f+h := by
    unfold sixth78 at image77
    rw [rmod,rhmod] at image77
    omega
  have fone : f=1 := by omega
  have hone : h=1 := by omega
  have ione : i=1 := by omega
  have snine : s=9 := by omega
  have tzero : t=0 := by
    unfold sixth79 at image78
    rw [snine,ione] at image78
    exact image78
  exact ⟨fone,hone,ione,by omega,by omega,snine,tzero⟩

theorem zero_next_sixth (t j n : Nat)
    (ht : t=0) (hj : j≤1) (image : n=nextSixth t j) :
    n=j ∧ n≤1 := by
  unfold nextSixth at image
  rw [ht] at image
  simp only [Nat.zero_mod,Nat.zero_add] at image
  have small : j<10 := by omega
  rw [Nat.mod_eq_of_lt small] at image
  exact ⟨image,by omega⟩

theorem source_five_high (y p a : Nat)
    (selected : Terminal0SixOneFifth.SourcePort 5 y p a) :
    y=6 ∧ p=13 ∧ a=1 := by
  unfold Terminal0SixOneFifth.SourcePort at selected
  omega

theorem wrapped_fifth_upper (n k y : Nat)
    (hn : n≤1) (hk : k≤1) (image : y=firstFifth n k) : y≤6 := by
  have nsmall : n<10 := by omega
  have sumsmall : n+k<10 := by omega
  unfold firstFifth at image
  rw [Nat.mod_eq_of_lt nsmall,Nat.div_eq_of_lt sumsmall] at image
  change y=n+5 at image
  omega

theorem wrapped_gate_impossible (n k y l : Nat)
    (hn : n≤1) (hk : k≤1) (hl : l≤1)
    (image : y=firstFifth n k) (gate : (y+l)/10=1) : False := by
  have upper := wrapped_fifth_upper n k y hn hk image
  omega

theorem late_without_seven (p : Nat)
    (choice : p∈[7,8,9,10]) (not_seven : p≠7) : p∈[8,9,10] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choice ⊢
  omega

#print axioms seven_five_ancestor
#print axioms seven_low_gate
#print axioms low_fifth_flow
#print axioms image76_low_sixth
#print axioms image77_sixth
#print axioms image78_sixth
#print axioms image79_sixth
#print axioms image0_fifth
#print axioms seven_tail
#print axioms zero_next_sixth
#print axioms source_five_high
#print axioms wrapped_fifth_upper
#print axioms wrapped_gate_impossible
#print axioms late_without_seven
end W20ScalarT240.Terminal69SixSeventhSevenNinthFuture
