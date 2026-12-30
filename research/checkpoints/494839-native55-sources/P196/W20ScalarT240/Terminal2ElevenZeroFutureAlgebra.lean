import P196.W20ScalarT240.Terminal5TenThirdAlgebra

namespace W20ScalarT240.Terminal2ElevenZeroFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def u8 (a c : Nat) : Nat := (9+a)%10+(9+a+c)%10
def v9 (u d : Nat) : Nat := (u+1)%10+7+(u+d)/10

theorem image5 (a : Nat) (ha : a≤1) :
    step 5 [7,10,8,5] a=[15,0,17,10+a] := by
  have bits : a=0 ∨ a=1 := by omega
  rcases bits with rfl | rfl <;> rfl

theorem image6 (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 6 [15,0,17,10+a] b=[10,6,8,9+a] := by
  have abits : a=0 ∨ a=1 := by omega
  have bbits : b=0 ∨ b=1 := by omega
  rcases abits with rfl | rfl <;> rcases bbits with rfl | rfl <;> rfl

theorem image7 (a c : Nat) (gate : (9+a+c)/10=1) :
    step 7 [10,6,8,9+a] c=[1,13,17,u8 a c] := by
  change [1+(10+(6+(8+(9+a+c)/10)/10)/10)%10,
    7+(6+(8+(9+a+c)/10)/10)%10,
    8+(8+(9+a+c)/10)%10,
    (9+a)%10+(9+a+c)%10]=[1,13,17,u8 a c]
  simp only [gate,u8]

theorem image8 (u d : Nat) (hu : u≤18) (hd : d≤1) :
    step 8 [1,13,17,u] d=[5,12,v9 u d] := by
  have quotient : (u+d)/10≤1 := by omega
  change [3+(1+(13+(17+(u+d)/10)/10)/10)%10,
    8+(13+(17+(u+d)/10)/10)%10,
    (u+1)%10+(17+(u+d)/10)%10]=[5,12,v9 u d]
  have first : 3+(1+(13+(17+(u+d)/10)/10)/10)%10=5 := by omega
  have second : 8+(13+(17+(u+d)/10)/10)%10=12 := by omega
  have third : (u+1)%10+(17+(u+d)/10)%10=v9 u d := by
    unfold v9
    omega
  rw [first,second,third]

theorem image9 : step 9 [5,12,9] 1=[11,5,0] := by rfl

theorem image10 (f : Nat) (hf : f≤1) :
    step 10 [11,5,0] f=[1,7,5] := by
  have bits : f=0 ∨ f=1 := by omega
  rcases bits with rfl | rfl <;> rfl

theorem middle_ports (a c : Nat) (ha : a≤1) (hc : c≤1)
    (gate : (9+a+c)/10=1) :
    (a=0 ∧ c=1 ∧ u8 a c=9) ∨
    (a=1 ∧ c=0 ∧ u8 a c=0) ∨
    (a=1 ∧ c=1 ∧ u8 a c=1) := by
  by_cases azero : a=0
  · have cone : c=1 := by omega
    exact Or.inl ⟨azero,cone,by simp only [u8,azero,cone]⟩
  · have aone : a=1 := by omega
    by_cases czero : c=0
    · exact Or.inr (Or.inl ⟨aone,czero,by simp only [u8,aone,czero]⟩)
    · have cone : c=1 := by omega
      exact Or.inr (Or.inr ⟨aone,cone,by simp only [u8,aone,cone]⟩)

theorem selected (a c d e : Nat)
    (ha : a≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (gate7 : (9+a+c)/10=1)
    (gate9 : (v9 (u8 a c) d+e)/10=1) :
    a=1 ∧ c=1 ∧ u8 a c=1 ∧ v9 (u8 a c) d=9 ∧ e=1 := by
  have ports := middle_ports a c ha hc gate7
  rcases ports with p | p | p
  · have upper : v9 (u8 a c) d≤8 := by
      rw [p.2.2]
      unfold v9
      omega
    omega
  · have value : v9 (u8 a c) d=8 := by
      rw [p.2.2]
      unfold v9
      omega
    omega
  · have value : v9 (u8 a c) d=9 := by
      rw [p.2.2]
      unfold v9
      omega
    exact ⟨p.1,p.2.1,p.2.2,value,by omega⟩

#print axioms image5
#print axioms image6
#print axioms image7
#print axioms image8
#print axioms image9
#print axioms image10
#print axioms middle_ports
#print axioms selected
end W20ScalarT240.Terminal2ElevenZeroFuture
