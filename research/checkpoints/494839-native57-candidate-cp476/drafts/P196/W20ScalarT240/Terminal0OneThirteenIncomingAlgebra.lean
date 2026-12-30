import P196.W20ScalarT240.Terminal2ElevenPortsAlgebra

namespace W20ScalarT240.Terminal0OneThirteenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def v1 (z e : Nat) : Nat := (z+1)%10+3+(z+e)/10
def p2 (v a : Nat) : Nat := v%10+(v+a)%10

def IncomingPort (v a p : Nat) : Prop :=
  (v=9 ∧ a=1 ∧ p=9) ∨
  (v=10 ∧ a=0 ∧ p=0) ∨
  (v=12 ∧ a=0 ∧ p=4) ∨
  (v=12 ∧ a=1 ∧ p=5)

def SourcePort (z v : Nat) : Prop :=
  (v=9 ∧ (z=5 ∨ z=14)) ∨
  (v=10 ∧ (z=6 ∨ z=15)) ∨
  (v=12 ∧ (z=8 ∨ z=17))

theorem image0 (z e : Nat) (hz : z≤18) (he : e≤1) :
    step 0 [17,3,1,13,z] e=[11,4,5,v1 z e] := by
  have quotient : (z+e)/10≤1 := by omega
  change [4+(17+(3+(1+(13+(z+e)/10)/10)/10)/10)%10,
    1+(3+(1+(13+(z+e)/10)/10)/10)%10,
    3+(1+(13+(z+e)/10)/10)%10,
    (z+1)%10+(13+(z+e)/10)%10]=[11,4,5,v1 z e]
  have h0 : 4+(17+(3+(1+(13+(z+e)/10)/10)/10)/10)%10=11 := by omega
  have h1 : 1+(3+(1+(13+(z+e)/10)/10)/10)%10=4 := by omega
  have h2 : 3+(1+(13+(z+e)/10)/10)%10=5 := by omega
  have h3 : (z+1)%10+(13+(z+e)/10)%10=v1 z e := by unfold v1; omega
  rw [h0,h1,h2,h3]

theorem phase1_fourth_upper (z e : Nat) (hz : z≤18) (he : e≤1) :
    v1 z e≤13 := by
  have quotient : (z+e)/10≤1 := by omega
  unfold v1
  omega

theorem image1 (v a : Nat) (gate : (v+a)/10=1) :
    step 1 [11,4,5,v] a=[3,9,11,p2 v a] := by
  change [2+(11+(4+(5+(v+a)/10)/10)/10)%10,
    5+(4+(5+(v+a)/10)/10)%10,
    5+(5+(v+a)/10)%10,v%10+(v+a)%10]=[3,9,11,p2 v a]
  simp only [gate,p2]

theorem incoming_ports (v a p : Nat)
    (hv : v≤13) (ha : a≤1) (gate : (v+a)/10=1)
    (image : p=p2 v a) (values : p∈[0,4,5,9,13,14]) :
    IncomingPort v a p := by
  have vlo : 9≤v := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  by_cases nine : v=9
  · have aone : a=1 := by omega
    have pnine : p=9 := by rw [image,nine,aone]; rfl
    exact Or.inl ⟨nine,aone,pnine⟩
  · have ten : 10≤v := by omega
    have quotient : v/10=1 := by omega
    have remainder := Nat.mod_add_div v 10
    have total_remainder := Nat.mod_add_div (v+a) 10
    have linear : p+20=2*v+a := by
      unfold p2 at image
      omega
    unfold IncomingPort
    omega

theorem phase2_fourth_values (v a p : Nat) (selected : IncomingPort v a p) :
    p∈[0,4,5,9] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases selected with h | h | h | h <;> omega

theorem phase1_fourth_values (v a p : Nat) (selected : IncomingPort v a p) :
    v∈[9,10,12] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases selected with h | h | h | h <;> omega

theorem source_ports (z e : Nat) (hz : z≤18) (he : e≤1)
    (values : v1 z e∈[9,10,12]) : SourcePort z (v1 z e) := by
  have image : v1 z e=(z+1)%10+3+(z+e)/10 := rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  unfold SourcePort
  by_cases small : z≤8
  · have quotient : (z+e)/10=0 := by omega
    have remainder : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    have linear : v1 z e=z+4 := by omega
    omega
  · by_cases nine : z=9
    · have quotient : (z+e)/10≤1 := by omega
      have remainder : (z+1)%10=0 := by simpa only [nine]
      have upper : v1 z e≤4 := by omega
      omega
    · have ten : 10≤z := by omega
      have quotient : (z+e)/10=1 := by omega
      have shifted_quotient : (z+1)/10=1 := by omega
      have remainder := Nat.mod_add_div (z+1) 10
      have linear : v1 z e+5=z := by omega
      omega

theorem source_fifth_values (z v : Nat) (selected : SourcePort z v) :
    z∈[5,6,8,14,15,17] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases selected with h | h | h <;> omega

#print axioms image0
#print axioms phase1_fourth_upper
#print axioms image1
#print axioms incoming_ports
#print axioms phase2_fourth_values
#print axioms phase1_fourth_values
#print axioms source_ports
#print axioms source_fifth_values
end W20ScalarT240.Terminal0OneThirteenIncoming
