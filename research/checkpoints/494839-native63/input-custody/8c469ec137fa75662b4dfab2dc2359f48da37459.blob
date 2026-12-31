import P196.W20ScalarT240.Terminal65EightSeventhIncomingAlgebra

namespace W20ScalarT240.Terminal65EightSeventhRefined
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def eighth67 (q r b : Nat) : Nat := (r+(q+1)/10)%10+(q+b)%10
def eighth68 (p r a : Nat) : Nat := (r+p/10)%10+(r+a)%10
def seventh69 (s b : Nat) : Nat := (s+1)%10+(9+b)%10
def seventh70 (t c : Nat) : Nat := (t+1)%10+(t+c)%10

theorem image66_eighth (q r a : Nat) :
    (step 66 [11,15,4,5,9,18,q,r] a).getD 7 0=
      eighth67 q r ((r+a)/10) := by rfl

theorem image67_eighth (p r a : Nat) :
    (step 67 [11,8,10,9,15,8,p,r] a).getD 7 0=
      eighth68 p r a := by rfl

theorem image68_seventh (s a : Nat) :
    (step 68 [3,18,1,0,11,18,9,s] a).getD 6 0=
      seventh69 s ((s+a)/10) := by rfl

theorem image69_seventh (t c : Nat) :
    (step 69 [12,10,1,2,11,9,t] c).getD 6 0=
      seventh70 t c := by rfl

theorem low67_seven (p c : Nat) (hc : c≤1) :
    (norm [11,8,10,9,15,8,p] c).2=p/10 := by
  have cases : c=0 ∨ c=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem low68_seven (c : Nat) (hc : c≤1) :
    (norm [3,18,1,0,11,18,9] c).2=1 := by
  have cases : c=0 ∨ c=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem low69_six (c : Nat) (hc : c≤1) :
    (norm [12,10,1,2,11,9] c).2=1 := by
  have cases : c=0 ∨ c=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem incoming_nine_delay (p a q b r : Nat) (hb : b≤1)
    (port : Terminal65EightSeventhIncoming.IncomingPort p a q b r)
    (nine : r=9) : (q+b)%10≤1 := by
  unfold Terminal65EightSeventhIncoming.IncomingPort at port
  rcases port with h | h | h | h | h | h | h <;> omega

theorem incoming_fourteen_delay (p a q b r : Nat) (hb : b≤1)
    (port : Terminal65EightSeventhIncoming.IncomingPort p a q b r)
    (fourteen : r=14) : (q+b)%10≤6 := by
  unfold Terminal65EightSeventhIncoming.IncomingPort at port
  rcases port with h | h | h | h | h | h | h <;> omega

theorem incoming_delay_bound (p a q b r : Nat) (hb : b≤1)
    (port : Terminal65EightSeventhIncoming.IncomingPort p a q b r)
    (not_ten : r≠10) : (q+b)%10≤6 := by
  have cases : r=9 ∨ r=14 := by
    unfold Terminal65EightSeventhIncoming.IncomingPort at port
    omega
  rcases cases with nine | fourteen
  · have bound := incoming_nine_delay p a q b r hb port nine
    omega
  · exact incoming_fourteen_delay p a q b r hb port fourteen

theorem incoming_upper (q r b v : Nat)
    (delay : (q+b)%10≤6) (image : v=eighth67 q r b) : v≤15 := by
  have low := Nat.mod_lt (r+(q+1)/10) (by decide : 0<10)
  unfold eighth67 at image
  omega

theorem middle_upper (r delta a : Nat)
    (hr : r≤15) (hd : delta≤1) (ha : a≤1)
    (gate : (r+a)/10=1) : (r+delta)%10+(r+a)%10≤12 := by
  have lower : 9≤r := by omega
  by_cases small : r+delta<10
  · have rnine : r=9 := by omega
    have dzero : delta=0 := by omega
    have aone : a=1 := by omega
    subst r
    subst delta
    subst a
    decide
  · have first : (r+delta)%10=r+delta-10 := by omega
    have second : (r+a)%10=r+a-10 := by omega
    rw [first,second]
    omega

theorem tail_bounds (r delta a b c s t u : Nat)
    (hr : r≤15) (hd : delta≤1)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (gate67 : (r+a)/10=1)
    (image68 : s=(r+delta)%10+(r+a)%10)
    (gate68 : (s+b)/10=1)
    (image69 : t=(s+1)%10)
    (image70 : u=seventh70 t c) :
    9≤s ∧ s≤12 ∧ t≤3 ∧ u≤8 := by
  have sb : s≤12 := by
    rw [image68]
    exact middle_upper r delta a hr hd ha gate67
  have sl : 9≤s := by omega
  have tb : t≤3 := by omega
  have first : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
  have second : (t+c)%10=t+c := Nat.mod_eq_of_lt (by omega)
  unfold seventh70 at image70
  rw [first,second] at image70
  have ub : u≤8 := by omega
  exact ⟨sl,sb,tb,ub⟩

theorem bounded_tail_impossible (r delta a b c d s t u : Nat)
    (hr : r≤15) (hd : delta≤1)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (he : d≤1)
    (gate67 : (r+a)/10=1)
    (image68 : s=(r+delta)%10+(r+a)%10)
    (gate68 : (s+b)/10=1)
    (image69 : t=(s+1)%10)
    (image70 : u=seventh70 t c)
    (gate70 : (u+d)/10=1) : False := by
  have bounds := tail_bounds r delta a b c s t u
    hr hd ha hb hc gate67 image68 gate68 image69 image70
  have upper : u≤8 := bounds.2.2.2
  omega

theorem remaining_ports (p a q b r : Nat)
    (port : Terminal65EightSeventhIncoming.IncomingPort p a q b r)
    (ten : r=10) :
    (p=10 ∧ a=1 ∧ q=1) ∨ (p=15 ∧ a=0 ∧ q=10) := by
  unfold Terminal65EightSeventhIncoming.IncomingPort at port
  omega

theorem target_ten_ports (p a q b s : Nat)
    (port : Terminal67EightSeventhIncoming.IncomingPort p a q b s)
    (ten : p=10) : a=0 ∧ q=0 ∧ s=9 := by
  unfold Terminal67EightSeventhIncoming.IncomingPort at port
  omega

#print axioms image66_eighth
#print axioms image67_eighth
#print axioms image68_seventh
#print axioms image69_seventh
#print axioms low67_seven
#print axioms low68_seven
#print axioms low69_six
#print axioms incoming_nine_delay
#print axioms incoming_fourteen_delay
#print axioms incoming_delay_bound
#print axioms incoming_upper
#print axioms middle_upper
#print axioms tail_bounds
#print axioms bounded_tail_impossible
#print axioms remaining_ports
#print axioms target_ten_ports
end W20ScalarT240.Terminal65EightSeventhRefined
