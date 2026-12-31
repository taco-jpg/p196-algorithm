import P196.W20ScalarT240.Terminal69EightSeventhHighCutAlgebra

namespace W20ScalarT240.Terminal69EightSeventhSeventeenFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def eighth71 (u a : Nat) : Nat := (u+1)%10+(18+(u+a)/10)%10
def eighth72 (v b : Nat) : Nat := v%10+(v+b)%10
def seventh73 (w c : Nat) : Nat := (w+1)%10+(17+(w+c)/10)%10
def seventh74 (t d : Nat) : Nat := (t+1)%10+(t+d)%10
def seventh75 (u e : Nat) : Nat := u%10+(6+(u+e)/10)%10
def seventh76 (v f : Nat) : Nat := v%10+(v+f)%10
def sixth77 (z g : Nat) : Nat := (z+1)%10+(18+(z+g)/10)%10

theorem first_ports (u v a b : Nat) (hu : u≤18) (ha : a≤1) (hb : b≤1)
    (image : v=eighth71 u a) (gate : (v+b)/10=0) :
    (u=0 ∧ v=9 ∧ b=0) ∨ (u=9 ∧ a=0 ∧ v=8) ∨
      (u=9 ∧ a=1 ∧ v=9 ∧ b=0) := by
  have upper : v≤9 := by omega
  have quotient : (u+a)/10=0 ∨ (u+a)/10=1 := by omega
  unfold eighth71 at image
  rcases quotient with zero | one
  · rw [zero] at image
    change v=(u+1)%10+8 at image
    have ub : u≤9 := by omega
    by_cases below : u<9
    · have small : u+1<10 := by omega
      rw [Nat.mod_eq_of_lt small] at image
      exact Or.inl ⟨by omega,by omega,by omega⟩
    · have u9 : u=9 := by omega
      have a0 : a=0 := by omega
      rw [u9] at image
      exact Or.inr (Or.inl ⟨u9,a0,by omega⟩)
  · rw [one] at image
    change v=(u+1)%10+9 at image
    have ub : 9≤u := by omega
    have residue : (u+1)%10=u-9 := by omega
    rw [residue] at image
    exact Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega⟩)

theorem image70 (u a : Nat) :
    (step 70 [5,1,3,5,2,9,18,u] a).getD 7 0=eighth71 u a := by
  rfl

theorem image71 (v b : Nat) :
    (step 71 [13,6,4,8,7,12,8,v] b).getD 7 0=eighth72 v b := by
  change (v+0)%10+(v+b)%10=v%10+(v+b)%10
  rw [Nat.add_zero]

theorem image72 (w c : Nat) :
    (step 72 [7,13,8,16,15,4,17,w] c).getD 6 0=seventh73 w c := by
  rfl

theorem image73 (t d : Nat) :
    (step 73 [11,12,15,13,10,12,t] d).getD 6 0=seventh74 t d := by
  rfl

theorem image74 (u e : Nat) :
    (step 74 [4,6,12,8,2,6,u] e).getD 6 0=seventh75 u e := by
  change (u+0)%10+(6+(u+e)/10)%10=u%10+(6+(u+e)/10)%10
  rw [Nat.add_zero]

theorem image75 (v f : Nat) :
    (step 75 [10,10,9,11,10,8,v] f).getD 6 0=seventh76 v f := by
  change (v+0)%10+(v+f)%10=v%10+(v+f)%10
  rw [Nat.add_zero]

theorem image76 (z g : Nat) :
    (step 76 [1,2,0,4,1,18,z] g).getD 5 0=sixth77 z g := by
  rfl

theorem flow_ten_zero (r s t z b c d : Nat) (ten : r=10)
    (old : Terminal76OneSixthNextFifth.Flow r s t z b c d) : b=0 := by
  unfold Terminal76OneSixthNextFifth.Flow at old
  rcases old with h | h | h | h
  · have r9 := h.1
    omega
  · exact h.2.2.1
  · have r11 := h.1
    omega
  · have r11 := h.1
    omega

theorem target_eighteen (c : Nat) (hc : c≤1) : seventh73 18 c=17 := by
  have quotient : (18+c)/10=1 := by omega
  unfold seventh73
  rw [quotient]

theorem target_seventeen (c : Nat) (hc : c≤1) : seventh73 17 c=16 := by
  have quotient : (17+c)/10=1 := by omega
  unfold seventh73
  rw [quotient]

theorem normal_seventeen (d : Nat) (hd : d≤1) : seventh74 17 d=15+d := by
  have residue : (17+d)%10=7+d := by omega
  unfold seventh74
  rw [residue]
  omega

theorem normal_sixteen (d : Nat) (hd : d≤1) : seventh74 16 d=13+d := by
  have residue : (16+d)%10=6+d := by omega
  unfold seventh74
  rw [residue]
  omega

theorem shifted_fifteen (d e : Nat) (hd : d≤1) (he : e≤1) :
    seventh75 (15+d) e=12+d := by
  have quotient : (15+d+e)/10=1 := by omega
  have residue : (15+d)%10=5+d := by omega
  unfold seventh75
  rw [quotient,residue]
  omega

theorem shifted_thirteen (d e : Nat) (hd : d≤1) (he : e≤1) :
    seventh75 (13+d) e=10+d := by
  have quotient : (13+d+e)/10=1 := by omega
  have residue : (13+d)%10=3+d := by omega
  unfold seventh75
  rw [quotient,residue]
  omega

theorem normal_twelve (d f : Nat) (hd : d≤1) (hf : f≤1) :
    seventh76 (12+d) f=4+2*d+f := by
  have first : (12+d)%10=2+d := by omega
  have second : (12+d+f)%10=2+d+f := by omega
  unfold seventh76
  rw [first,second]
  omega

theorem normal_ten (d f : Nat) (hd : d≤1) (hf : f≤1) :
    seventh76 (10+d) f=2*d+f := by
  have first : (10+d)%10=d := by omega
  have second : (10+d+f)%10=d+f := by omega
  unfold seventh76
  rw [first,second]
  omega

theorem moving_small (z g : Nat) (hz : z≤7) (hg : g≤1) :
    sixth77 z g=z+9 := by
  have small : z+1<10 := by omega
  have quotient : (z+g)/10=0 := by omega
  unfold sixth77
  rw [quotient,Nat.mod_eq_of_lt small]

theorem nine_late_impossible (d f g j : Nat)
    (hd : d≤1) (hf : f≤1) (hg : g≤1) (hj : j≤1)
    (gate : (sixth77 (4+2*d+f) g+j)/10=0) : False := by
  have bound : 4+2*d+f≤7 := by omega
  rw [moving_small _ _ bound hg] at gate
  omega

theorem sixteen_late_zero (d f g j : Nat)
    (hd : d≤1) (hf : f≤1) (hg : g≤1) (hj : j≤1)
    (gate : (sixth77 (2*d+f) g+j)/10=0) :
    d=0 ∧ f=0 ∧ j=0 := by
  have bound : 2*d+f≤7 := by omega
  rw [moving_small _ _ bound hg] at gate
  omega

theorem incoming_seventeen (x u v w r a c d C : Nat) (hC : C≤1)
    (image : x=Terminal72FourSeventhPreimage.sixth73 17 C)
    (selected : Terminal72FourSeventhPreimage.RefinedIncomingPort x u v w r a c d) :
    x=12 ∧ a=1 ∧ u=6 ∧ v=8 ∧ w=17+c ∧ r=9+c := by
  have quotient : (17+C)/10=1 := by omega
  have x12 : x=12 := by
    unfold Terminal72FourSeventhPreimage.sixth73 at image
    rw [quotient] at image
    exact image
  unfold Terminal72FourSeventhPreimage.RefinedIncomingPort at selected
  rcases selected with h | h | h | h
  · rcases h.1 with ⟨hx,ha,hu⟩ | ⟨hx,ha,hu⟩ <;> omega
  · exact h
  · have hx := h.1
    omega
  · have hx := h.1
    omega

theorem normal_nine_inverse (r a : Nat) (hr : r≤18) (ha : a≤1)
    (gate : (r+a)/10=1) (image : 9=r%10+(r+a)%10) :
    (r=9 ∨ r=14) ∧ a=1 := by
  have lower : 9≤r := by omega
  have high_residue : (r+a)%10=r+a-10 := by omega
  rw [high_residue] at image
  by_cases small : r<10
  · rw [Nat.mod_eq_of_lt small] at image
    exact ⟨Or.inl (by omega),by omega⟩
  · have residue : r%10=r-10 := by omega
    rw [residue] at image
    exact ⟨Or.inr (by omega),by omega⟩

theorem low70_eight (l : Nat) (hl : l≤1) :
    (norm [5,1,3,5,2,9,18,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

#print axioms first_ports
#print axioms image70
#print axioms image71
#print axioms image72
#print axioms image73
#print axioms image74
#print axioms image75
#print axioms image76
#print axioms flow_ten_zero
#print axioms target_eighteen
#print axioms target_seventeen
#print axioms normal_seventeen
#print axioms normal_sixteen
#print axioms shifted_fifteen
#print axioms shifted_thirteen
#print axioms normal_twelve
#print axioms normal_ten
#print axioms moving_small
#print axioms nine_late_impossible
#print axioms sixteen_late_zero
#print axioms incoming_seventeen
#print axioms normal_nine_inverse
#print axioms low70_eight
end W20ScalarT240.Terminal69EightSeventhSeventeenFuture
