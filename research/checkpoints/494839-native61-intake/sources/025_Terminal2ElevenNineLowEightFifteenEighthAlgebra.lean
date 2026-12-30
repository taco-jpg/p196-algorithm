import P196.W20ScalarT240.Terminal2ElevenNineLowEightSeventhAlgebra
import P196.W20ScalarT240.Terminal5TenSixEightSeventhAlgebra

namespace W20ScalarT240.Terminal2ElevenNineLowEightFifteenEighth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def FifteenPort (z t p e f g b c r v : Nat) : Prop :=
  z=1 ∧
  (((t=1 ∨ t=10) ∧ f=1 ∧ g=0 ∧ b=1 ∧ c=0 ∧ r=9 ∧ v=9 ∧
    ((p=8 ∧ e=0) ∨ (p=17 ∧ e=1))) ∨
   ((t=6 ∨ t=15) ∧ f=0 ∧ g=1 ∧ b=0 ∧ r=9 ∧ v=18 ∧
    ((p=3 ∧ e=0) ∨ (p=12 ∧ e=1))))

theorem selected_fifteen (z t p e f g a b c r v q : Nat)
    (old : Terminal2ElevenNineLowEightSeventh.SevenPort
      z t p e f g a b c r v q)
    (fifteen : q=15) (not7 : p≠7) (not16 : p≠16) :
    FifteenPort z t p e f g b c r v := by
  unfold Terminal2ElevenNineLowEightSeventh.SevenPort at old
  unfold FifteenPort
  omega

theorem first_old_values (z t f x y k : Nat)
    (old : Terminal2ElevenNineLowEightSeventh.EightPort z t f x y k)
    (one : z=1) (high : f=1) : x=2 ∧ y=6 ∧ k=2 := by
  unfold Terminal2ElevenNineLowEightSeventh.EightPort at old
  omega

theorem second_old_values (z t f x y k : Nat)
    (old : Terminal2ElevenNineLowEightSeventh.EightPort z t f x y k)
    (one : z=1) (low : f=0) : x=7 ∧ y=15 ∧ k=2 := by
  unfold Terminal2ElevenNineLowEightSeventh.EightPort at old
  omega

def incoming3 (t p n a : Nat) : Nat :=
  (n+(p+t/10)/10)%10+(p+(n+a)/10)%10
def normal4 (r a : Nat) : Nat := r%10+(r+a)%10
def moving_nine (v b : Nat) : Nat := v%10+(9+(v+b)/10)%10
def moving_eighteen (v b : Nat) : Nat :=
  (v+1)%10+(18+(v+b)/10)%10

theorem image2_eighth (t p n a : Nat) :
    (step 2 [3,9,11,9,1,t,p,n] a).getD 7 0=incoming3 t p n a := by
  rfl

theorem first_image3 (r a : Nat) :
    (step 3 [9,13,1,1,11,2,9,r] a).getD 7 0=normal4 r a := by
  rfl

theorem second_image3 (r a : Nat) :
    (step 3 [9,13,1,1,11,7,9,r] a).getD 7 0=normal4 r a := by
  rfl

theorem first_image4 (v b : Nat) :
    (step 4 [0,7,3,3,2,6,9,v] b).getD 6 0=moving_nine v b := by
  rfl

theorem second_image4 (v b : Nat) :
    (step 4 [0,7,3,3,2,15,18,v] b).getD 6 0=moving_eighteen v b := by
  rfl

theorem first_ports (r a v b s d : Nat)
    (rb : r≤18) (ab : a≤1)
    (source : (r+a)/10=1) (middle : (v+b)/10=0)
    (vimage : v=normal4 r a) (simage : s=moving_nine v b)
    (target : (s+d)/10=0) :
    r=10 ∧ a=0 ∧ v=0 ∧ s=9 ∧ d=0 := by
  have vlt : v<10 := by omega
  have svalue : s=v+9 := by
    simpa only [moving_nine,middle,Nat.mod_eq_of_lt vlt] using simage
  have vzero : v=0 := by omega
  have snine : s=9 := by omega
  have rrem : r%10=0 := by
    unfold normal4 at vimage
    omega
  have rten : r=10 := by omega
  have azero : a=0 := by
    unfold normal4 at vimage
    omega
  exact ⟨rten,azero,vzero,snine,by omega⟩

theorem incoming_lower (t p n a e r : Nat)
    (ports : p=3 ∨ p=12) (eb : e≤1)
    (link : (n+a)/10=e) (image : r=incoming3 t p n a) :
    2≤r := by
  have delayed : 2≤(p+e)%10 := by
    rcases ports with rfl | rfl <;> omega
  unfold incoming3 at image
  rw [link] at image
  omega

theorem second_ports (r a v b s d k : Nat)
    (lower : 2≤r) (ab : a≤1) (bb : b≤1) (kb : k≤1)
    (source : (r+a)/10=0) (link : (v+b)/10=k)
    (vimage : v=normal4 r a) (simage : s=moving_eighteen v b)
    (target : (s+d)/10=0) :
    r=4 ∧ a=1 ∧ v=9 ∧ b=k ∧ s=8+k := by
  have rlt : r<10 := by omega
  have ralt : r+a<10 := by omega
  have linear : v=2*r+a := by
    unfold normal4 at vimage
    rw [Nat.mod_eq_of_lt rlt,Nat.mod_eq_of_lt ralt] at vimage
    omega
  have vb : v≤18 := by omega
  have vl : 4≤v := by omega
  have small : s≤9 := by omega
  have vnine : v=9 := by
    have cases : k=0 ∨ k=1 := by omega
    rcases cases with k0 | k1
    · have value := simage
      unfold moving_eighteen at value
      rw [link,k0] at value
      change s=(v+1)%10+8 at value
      omega
    · have value := simage
      unfold moving_eighteen at value
      rw [link,k1] at value
      change s=(v+1)%10+9 at value
      omega
  have rfour : r=4 := by omega
  have aone : a=1 := by omega
  have beq : b=k := by omega
  have rem : (18+k)%10=8+k := by omega
  have svalue : s=8+k := by
    unfold moving_eighteen at simage
    rw [link,vnine] at simage
    have low : (9+1)%10=0 := rfl
    simpa only [low,rem,Nat.zero_add] using simage
  exact ⟨rfour,aone,vnine,beq,svalue⟩

theorem incoming_ten (t p n a e : Nat)
    (ts : t=1 ∨ t=10) (ps : p=8 ∨ p=17)
    (nb : n≤18) (ab : a≤1) (eb : e≤1) (link : (n+a)/10=e)
    (image : incoming3 t p n a=10) :
    (n=2 ∧ e=0) ∨ (n=11 ∧ e=1) := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ts with rfl | rfl <;> rcases ps with rfl | rfl <;>
    rcases bits with rfl | rfl <;>
    simp only [incoming3,link] at image <;> omega

theorem incoming_four (t p n a e : Nat)
    (ts : t=6 ∨ t=15) (ps : p=3 ∨ p=12)
    (nb : n≤18) (ab : a≤1) (eb : e≤1) (link : (n+a)/10=e)
    (image : incoming3 t p n a=4) :
    (n=1 ∧ e=0) ∨ (n=10 ∧ e=1) := by
  have bits : e=0 ∨ e=1 := by omega
  rcases ts with rfl | rfl <;> rcases ps with rfl | rfl <;>
    rcases bits with rfl | rfl <;>
    simp only [incoming3,link] at image <;> omega

theorem phase5_cut_zero (s a b v : Nat)
    (ss : s=8 ∨ s=9) (ab : a≤1) (bb : b≤1)
    (gate : (s+a)/10=0)
    (image : v=Terminal5TenSixEightSeventh.seventh7 10
      (Terminal5TenSixEightSeventh.seventh6 15 s a) b)
    (bound : v≤9) : a=0 := by
  by_cases zero : a=0
  · exact zero
  · have one : a=1 := by omega
    rcases ss with eight | nine
    · rw [eight,one] at image
      change v=9+(10+(18+b)/10)%10 at image
      have quotient : (18+b)/10=1 := by omega
      rw [quotient] at image
      omega
    · omega

theorem physical_width_eight_impossible (base n r : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (port : ((n=2 ∨ n=11) ∧ r=10) ∨ ((n=1 ∨ n=10) ∧ r=4))
    (tail2 : n=scalar (base+2)) (tail3 : r=scalar (base+3)) : False := by
  rcases hb with rfl | rfl | rfl
  · change n=14 at tail2
    change r=10 at tail3
    omega
  · change n=2 at tail2
    change r=4 at tail3
    omega
  · change n=8 at tail2
    change r=16 at tail3
    omega

theorem phase4_low_exit (l : Nat) (hl : l≤1) :
    (norm [0,7,3,3,2,15,18,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

#print axioms selected_fifteen
#print axioms first_old_values
#print axioms second_old_values
#print axioms image2_eighth
#print axioms first_image3
#print axioms second_image3
#print axioms first_image4
#print axioms second_image4
#print axioms first_ports
#print axioms incoming_lower
#print axioms second_ports
#print axioms incoming_ten
#print axioms incoming_four
#print axioms phase5_cut_zero
#print axioms physical_width_eight_impossible
#print axioms phase4_low_exit
end W20ScalarT240.Terminal2ElevenNineLowEightFifteenEighth
