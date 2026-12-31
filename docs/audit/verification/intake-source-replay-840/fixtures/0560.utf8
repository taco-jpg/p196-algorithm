import P196.W20ScalarT240.Terminal69SixSeventhNinthAncestryAlgebra
import P196.W20ScalarT240.Terminal69SixSeventhFuturePortsAlgebra

namespace W20ScalarT240.Terminal69SixSeventhSevenNinth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def tenth68 (x a : Nat) : Nat := x%10+(x+a)%10
def ninth69 (y b : Nat) : Nat := (y+1)%10+(11+(y+b)/10)%10
def ninth70 (x a : Nat) : Nat := x%10+(x+a)%10
def ninth71 (y b : Nat) : Nat := (y+1)%10+(17+(y+b)/10)%10
def ninth72 (z c : Nat) : Nat := (z+1)%10+(z+c)%10
def eighth73 (w d : Nat) : Nat := w%10+(5+(w+d)/10)%10

theorem normal_one_upper (x a y : Nat)
    (hx : x≤18) (ha : a≤1) (gate : (x+a)/10=1)
    (image : y=tenth68 x a) : y≤17 := by
  have lower : 9≤x := by omega
  by_cases nine : x=9
  · have one : a=1 := by omega
    rw [nine,one] at image
    change y=9 at image
    omega
  · have lower10 : 10≤x := by omega
    have rx : x%10=x-10 := by omega
    have ra : (x+a)%10=x+a-10 := by omega
    unfold tenth68 at image
    rw [rx,ra] at image
    omega

theorem incoming_upper (x a y b r : Nat)
    (hx : x≤18) (ha : a≤1) (hb : b≤1)
    (gate : (x+a)/10=1)
    (image67 : y=tenth68 x a) (image68 : r=ninth69 y b) :
    y≤17 ∧ r≤10 := by
  have upper := normal_one_upper x a y hx ha gate image67
  have quotient : (y+b)/10=0 ∨ (y+b)/10=1 := by omega
  unfold ninth69 at image68
  constructor
  · exact upper
  · rcases quotient with zero | one
    · rw [zero] at image68
      change r=(y+1)%10+1 at image68
      have residue : (y+1)%10<10 := Nat.mod_lt _ (by decide)
      omega
    · have residue : (y+1)%10≤8 := by omega
      rw [one] at image68
      change r=(y+1)%10+2 at image68
      omega

theorem low69_normal (x a y : Nat)
    (hx : x≤10) (ha : a≤1) (gate : (x+a)/10=1)
    (image : y=ninth70 x a) : y=9 ∨ y≤1 := by
  have lower : 9≤x := by omega
  by_cases nine : x=9
  · have one : a=1 := by omega
    rw [nine,one] at image
    change y=9 at image
    exact Or.inl image
  · have ten : x=10 := by omega
    have rx : x%10=0 := by omega
    have ra : (x+a)%10=a := by omega
    unfold ninth70 at image
    rw [rx,ra] at image
    exact Or.inr (by omega)

theorem low70_shifted (y b z : Nat)
    (hy : y=9 ∨ y≤1) (hb : b≤1)
    (image : z=ninth71 y b) : z≤9 := by
  rcases hy with nine | small
  · have quotient : (y+b)/10=0 ∨ (y+b)/10=1 := by omega
    unfold ninth71 at image
    rcases quotient with zero | one
    · rw [zero,nine] at image
      change z=7 at image
      omega
    · rw [one,nine] at image
      change z=8 at image
      omega
  · have quotient : (y+b)/10=0 := by omega
    have residue : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    unfold ninth71 at image
    rw [quotient,residue] at image
    change z=y+1+7 at image
    omega

theorem twelve_excluded (x a y b z c w d t e : Nat)
    (hx : x≤10) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hd : d≤1) (he : e≤1)
    (gate69 : (x+a)/10=1) (gate71 : (z+c)/10=1)
    (gate73 : (t+e)/10=1)
    (image69 : y=ninth70 x a) (image70 : z=ninth71 y b)
    (image71 : w=ninth72 z c) (image72 : t=eighth73 w d) : False := by
  have yvalues := low69_normal x a y hx ha gate69 image69
  have zupper := low70_shifted y b z yvalues hb image70
  have znine : z=9 := by omega
  have cone : c=1 := by omega
  unfold ninth72 at image71
  rw [znine,cone] at image71
  change w=0 at image71
  unfold eighth73 at image72
  rw [image71] at image72
  have quotient : (0+d)/10=0 := by omega
  rw [quotient] at image72
  change t=5 at image72
  omega


theorem image67_nine :
    step 67 [11,8,10,9,15,8,10,7,5] 1=[3,18,1,0,11,18,0,15,11] := by
  rfl

theorem image67_tenth (x a : Nat) :
    (step 67 [11,8,10,9,15,8,10,7,5,x] a).getD 9 0=tenth68 x a := by
  change (x+0)%10+(x+a)%10=x%10+(x+a)%10
  rw [Nat.add_zero]

theorem image68_ninth (y b : Nat) :
    (step 68 [3,18,1,0,11,18,0,15,11,y] b).getD 8 0=ninth69 y b := by
  rfl

theorem image69_ninth (x a : Nat) :
    (step 69 [12,10,1,2,11,9,6,8,x] a).getD 8 0=ninth70 x a := by
  change (x+0)%10+(x+a)%10=x%10+(x+a)%10
  rw [Nat.add_zero]

theorem image70_ninth (y b : Nat) :
    (step 70 [5,1,3,5,2,9,13,17,y] b).getD 8 0=ninth71 y b := by
  rfl

theorem image71_ninth (z c : Nat) :
    (step 71 [13,6,4,8,7,12,3,12,z] c).getD 8 0=ninth72 z c := by
  rfl

theorem image72_eighth (w d : Nat) :
    (step 72 [7,13,8,16,15,4,8,5,w] d).getD 7 0=eighth73 w d := by
  change (w+0)%10+(5+(w+d)/10)%10=w%10+(5+(w+d)/10)%10
  rw [Nat.add_zero]

theorem scalar67_not_five (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : 5≠scalar (base+67) := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem source_seven_eight (s m b n r : Nat)
    (selected : Terminal69SixSeventhNinthAncestry.NinthPort s m b n r)
    (seven : s=7) (eight : r=8) : m=5 ∧ b=1 ∧ n=11 := by
  unfold Terminal69SixSeventhNinthAncestry.NinthPort at selected
  omega

theorem early_eight_twelve (u v a : Nat)
    (selected : Terminal69SixSeventhColumnRefined.EarlyPort 8 u v a)
    (twelve : v=12) : u=17 ∧ a=1 := by
  unfold Terminal69SixSeventhColumnRefined.EarlyPort at selected
  omega

theorem early_eight_refined (u v a : Nat)
    (selected : Terminal69SixSeventhColumnRefined.EarlyPort 8 u v a)
    (not_twelve : v≠12) : u=16 ∧ v=11 ∧ a=0 := by
  unfold Terminal69SixSeventhColumnRefined.EarlyPort at selected
  omega

theorem late_eleven_values (v b c d w t u p : Nat)
    (selected : Terminal69SixSeventhFuturePorts.LatePort v b c d w t u p)
    (eleven : v=11) : p∈[7,8,9,10] := by
  unfold Terminal69SixSeventhFuturePorts.LatePort at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms normal_one_upper
#print axioms incoming_upper
#print axioms low69_normal
#print axioms low70_shifted
#print axioms twelve_excluded
#print axioms image67_nine
#print axioms image67_tenth
#print axioms image68_ninth
#print axioms image69_ninth
#print axioms image70_ninth
#print axioms image71_ninth
#print axioms image72_eighth
#print axioms scalar67_not_five
#print axioms source_seven_eight
#print axioms early_eight_twelve
#print axioms early_eight_refined
#print axioms late_eleven_values
end W20ScalarT240.Terminal69SixSeventhSevenNinth
