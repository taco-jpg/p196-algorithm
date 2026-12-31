import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Incoming source column for the retained next-one fourth-fifteen branch.
The later phase2 cover is an explicit premise of the symbolic join. -/
namespace W20ScalarT240.Terminal0OneFifteenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def v1 (z e : Nat) : Nat := (z+1)%10+5+(z+e)/10
def p2 (v a : Nat) : Nat := v%10+(v+a)%10

def IncomingPort (v a p : Nat) : Prop :=
  (v=12 ∧ a=0 ∧ p=4) ∨
  (v=12 ∧ a=1 ∧ p=5) ∨
  (v=13 ∧ a=0 ∧ p=6)

def SourcePort (z v : Nat) : Prop :=
  (v=12 ∧ (z=6 ∨ z=15)) ∨
  (v=13 ∧ (z=7 ∨ z=16))

theorem image0 (z e : Nat) (hz : z≤18) (he : e≤1) :
    step 0 [17,3,1,15,z] e=[11,4,7,v1 z e] := by
  have quotient : (z+e)/10≤1 := by omega
  change [4+(17+(3+(1+(15+(z+e)/10)/10)/10)/10)%10,
    1+(3+(1+(15+(z+e)/10)/10)/10)%10,
    5+(1+(15+(z+e)/10)/10)%10,
    (z+1)%10+(15+(z+e)/10)%10]=[11,4,7,v1 z e]
  have h0 : 4+(17+(3+(1+(15+(z+e)/10)/10)/10)/10)%10=11 := by omega
  have h1 : 1+(3+(1+(15+(z+e)/10)/10)/10)%10=4 := by omega
  have h2 : 5+(1+(15+(z+e)/10)/10)%10=7 := by omega
  have h3 : (z+1)%10+(15+(z+e)/10)%10=v1 z e := by unfold v1; omega
  rw [h0,h1,h2,h3]

theorem phase1_fourth_upper (z e : Nat) (hz : z≤18) (he : e≤1) :
    v1 z e≤15 := by
  have quotient : (z+e)/10≤1 := by omega
  unfold v1
  omega

theorem image1 (v a : Nat) (gate : (v+a)/10=1) :
    step 1 [11,4,7,v] a=[3,9,15,p2 v a] := by
  change [2+(11+(4+(7+(v+a)/10)/10)/10)%10,
    5+(4+(7+(v+a)/10)/10)%10,
    7+(7+(v+a)/10)%10,v%10+(v+a)%10]=[3,9,15,p2 v a]
  simp only [gate,p2]

theorem incoming_ports (v a p : Nat)
    (hv : v≤15) (ha : a≤1) (gate : (v+a)/10=1)
    (image : p=p2 v a) (values : p∈[4,5,6,13,14,15]) :
    IncomingPort v a p := by
  have vlo : 9≤v := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  by_cases nine : v=9
  · have aone : a=1 := by omega
    have pnine : p=9 := by rw [image,nine,aone]; rfl
    omega
  · have ten : 10≤v := by omega
    have vmod : v%10=v-10 := by omega
    have sumlow : 10≤v+a := by omega
    have sumhigh : v+a≤16 := by omega
    have summod : (v+a)%10=v+a-10 := by omega
    have linear : p+20=2*v+a := by
      unfold p2 at image
      rw [vmod,summod] at image
      omega
    unfold IncomingPort
    omega

theorem phase2_fourth_values (v a p : Nat) (selected : IncomingPort v a p) :
    p∈[4,5,6] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases selected with h | h | h <;> omega

theorem phase1_fourth_values (v a p : Nat) (selected : IncomingPort v a p) :
    v∈[12,13] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases selected with h | h | h <;> omega

theorem source_ports (z e : Nat) (hz : z≤18) (he : e≤1)
    (values : v1 z e∈[12,13]) : SourcePort z (v1 z e) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  unfold SourcePort
  by_cases small : z≤8
  · have quotient : (z+e)/10=0 := by omega
    have remainder : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    have linear : v1 z e=z+6 := by
      unfold v1
      rw [remainder,quotient]
      omega
    omega
  · by_cases nine : z=9
    · have quotient : (z+e)/10≤1 := by omega
      have remainder : (z+1)%10=0 := by rw [nine]; rfl
      have upper : v1 z e≤6 := by
        unfold v1
        rw [remainder]
        omega
      omega
    · have ten : 10≤z := by omega
      have quotient : (z+e)/10=1 := by omega
      have remainder : (z+1)%10=z-9 := by omega
      have linear : v1 z e+3=z := by
        unfold v1
        rw [remainder,quotient]
        omega
      omega

theorem source_fifth_values (z v : Nat) (selected : SourcePort z v) :
    z∈[6,7,15,16] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases selected with h | h <;> omega

#print axioms image0
#print axioms phase1_fourth_upper
#print axioms image1
#print axioms incoming_ports
#print axioms phase2_fourth_values
#print axioms phase1_fourth_values
#print axioms source_ports
#print axioms source_fifth_values
end W20ScalarT240.Terminal0OneFifteenIncoming
