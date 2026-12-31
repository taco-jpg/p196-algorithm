import P196.W20ScalarT240.Terminal69SixSeventhFuturePortsAlgebra
import P196.W20ScalarT240.Terminal69SixSeventhNinthAncestryAlgebra

namespace W20ScalarT240.Terminal69SixSeventhSevenEighthExcluded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev next70 := Terminal69EightSeventhSeventeenFuture.eighth72
def ninth71 (u x b : Nat) : Nat := (x+1)%10+(u+(x+b)/10)%10
def ninth72 (v x c : Nat) : Nat := (x+v/10)%10+(x+c)%10
def eighth73 (w x d : Nat) : Nat := x%10+(w+(x+d)/10)%10
def eighth74 (x e : Nat) : Nat := (x+1)%10+(x+e)%10
def eighth75 (u x f : Nat) : Nat := (x+u/10)%10+(u+(x+f)/10)%10
def ninth69 (x a : Nat) : Nat := x%10+(1+(x+a)/10)%10

theorem image68_ninth (x a : Nat) :
    (step 68 [3,18,1,0,11,18,0,6,1,x] a).getD 8 0=ninth69 x a := by
  change (x+0)%10+(1+(x+a)/10)%10=x%10+(1+(x+a)/10)%10
  rw [Nat.add_zero]

theorem image69_ninth (x a : Nat) :
    (step 69 [12,10,1,2,11,9,6,7,x] a).getD 8 0=next70 x a := by
  change (x+0)%10+(x+a)%10=x%10+(x+a)%10
  rw [Nat.add_zero]

theorem image70_ninth (u x b : Nat) (hu : u=14 ∨ u=15) :
    (step 70 [5,1,3,5,2,9,13,u,x] b).getD 8 0=ninth71 u x b := by
  rcases hu with rfl | rfl <;> rfl

theorem image71_ninth (v x c : Nat) (hv : v=9 ∨ v=10) :
    (step 71 [13,6,4,8,7,12,3,v,x] c).getD 8 0=ninth72 v x c := by
  rcases hv with rfl | rfl <;> rfl

theorem image72_eighth (w x d : Nat) (hw : w=9 ∨ w=1) :
    (step 72 [7,13,8,16,15,4,8,w,x] d).getD 7 0=eighth73 w x d := by
  rcases hw with rfl | rfl
  · change (x+0)%10+(9+(x+d)/10)%10=x%10+(9+(x+d)/10)%10
    rw [Nat.add_zero]
  · change (x+0)%10+(1+(x+d)/10)%10=x%10+(1+(x+d)/10)%10
    rw [Nat.add_zero]

theorem image73_eighth (t x e : Nat) (ht : t=18 ∨ t=9) :
    (step 73 [11,12,15,13,10,12,t,x] e).getD 7 0=eighth74 x e := by
  rcases ht with rfl | rfl <;> rfl

theorem image74_eighth (u x f : Nat) (hu : u=17 ∨ u=0) :
    (step 74 [4,6,12,8,2,6,u,x] f).getD 7 0=eighth75 u x f := by
  rcases hu with rfl | rfl <;> rfl

theorem scalar68_one_disjoint (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    1≠scalar (base+68) := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem ninth69_upper (x a : Nat) (hx : x≤18) (ha : a≤1) :
    ninth69 x a≤11 := by
  have q : (x+a)/10≤1 := by omega
  have hsmall : 1+(x+a)/10<10 := by omega
  have hmod := Nat.mod_lt x (by decide : 0<10)
  unfold ninth69
  rw [Nat.mod_eq_of_lt hsmall]
  omega

theorem fourteen_upper (x b : Nat) (hx : x≤18) (hb : b≤1) :
    ninth71 14 x b≤14 := by
  have q : (x+b)/10=0 ∨ (x+b)/10=1 := by omega
  have residue := Nat.mod_lt (x+1) (by decide : 0<10)
  unfold ninth71
  rcases q with zero | one
  · rw [zero]
    omega
  · rw [one]
    omega

theorem nine_middle (y c z d : Nat)
    (hy : 9≤y ∧ y≤14) (hc : c≤1) (hd : d≤1)
    (image : z=ninth72 9 y c) (source_gate : (y+c)/10=1)
    (gate : (z+d)/10=1) :
    z=9 ∧ c=1 ∧ d=1 := by
  have ys : y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases ys with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cs with rfl | rfl <;> simp [ninth72] at image <;> omega

theorem nine_impossible (x b y c z d t e u f v g : Nat)
    (hx : x≤18) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (he : e≤1) (hf : f≤1) (hg : g≤1)
    (image70 : y=ninth71 14 x b) (gate71 : (y+c)/10=1)
    (image71 : z=ninth72 9 y c) (gate72 : (z+d)/10=1)
    (image72 : t=eighth73 9 z d) (gate73 : (t+e)/10=0)
    (image73 : u=eighth74 t e)
    (image74 : v=eighth75 17 u f) (gate75 : (v+g)/10=1) : False := by
  have yupper : y≤14 := by rw [image70]; exact fourteen_upper x b hx hb
  have ylower : 9≤y := by omega
  obtain ⟨z9,c1,d1⟩ := nine_middle y c z d ⟨ylower,yupper⟩ hc hd image71 gate71 gate72
  have t9 : t=9 := by
    rw [z9,d1] at image72
    exact image72
  have e0 : e=0 := by omega
  have u9 : u=9 := by
    rw [t9,e0] at image73
    exact image73
  have vu : v≤8 := by
    have fs : f=0 ∨ f=1 := by omega
    rw [u9] at image74
    rcases fs with rfl | rfl <;> simp [eighth75] at image74 <;> omega
  omega

theorem fifteen_upper (x a b : Nat) (hx : x≤11)
    (ha : a≤1) (hb : b≤1) (gate69 : (x+a)/10=1) :
    ninth71 15 (next70 x a) b≤9 := by
  have xs : x=9 ∨ x=10 ∨ x=11 := by omega
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases xs with rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;>
    simp [ninth71,next70,Terminal69EightSeventhSeventeenFuture.eighth72] at *

theorem ten_impossible (x a u b y c z d j t e : Nat)
    (hx : x≤11) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (gate69 : (x+a)/10=1) (image69 : u=next70 x a)
    (image70 : y=ninth71 15 u b) (gate71 : (y+c)/10=1)
    (image71 : z=ninth72 10 y c) (link72 : j=(z+d)/10)
    (image72 : t=eighth73 1 z d) (gate73 : (t+e)/10=1) : False := by
  have yupper : y≤9 := by
    rw [image70,image69]
    exact fifteen_upper x a b hx ha hb gate69
  have y9 : y=9 := by omega
  have c1 : c=1 := by omega
  have z0 : z=0 := by rw [y9,c1] at image71; exact image71
  have dsmall : d<10 := by omega
  have qzero : d/10=0 := Nat.div_eq_of_lt dsmall
  have t1 : t=1 := by
    rw [z0] at image72
    simpa only [eighth73,Nat.zero_add,Nat.zero_mod,qzero,Nat.add_zero] using image72
  omega

theorem fourteen_high_bit (f g j z r : Nat)
    (shape : Terminal69SixSeventhFuturePorts.HighLateShape 14 f g j z r) : f=1 := by
  unfold Terminal69SixSeventhFuturePorts.HighLateShape at shape
  omega

#print axioms image68_ninth
#print axioms image69_ninth
#print axioms image70_ninth
#print axioms image71_ninth
#print axioms image72_eighth
#print axioms image73_eighth
#print axioms image74_eighth
#print axioms scalar68_one_disjoint
#print axioms ninth69_upper
#print axioms fourteen_upper
#print axioms nine_middle
#print axioms nine_impossible
#print axioms fifteen_upper
#print axioms ten_impossible
#print axioms fourteen_high_bit
end W20ScalarT240.Terminal69SixSeventhSevenEighthExcluded
