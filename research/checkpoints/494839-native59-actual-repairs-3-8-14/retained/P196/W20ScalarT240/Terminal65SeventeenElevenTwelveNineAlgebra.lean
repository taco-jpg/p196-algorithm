import P196.W20ScalarT240.Terminal69OneFourthAlgebra

namespace W20ScalarT240.Terminal65SeventeenElevenTwelveNine
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def fifth68 (b c : Nat) : Nat := 9+2*b+c
def fourth69 (b c d : Nat) : Nat := fifth68 b c%10+(fifth68 b c+d)/10

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

theorem image65 :
    (step 65 [5,17,11,12,9] 0).take 5=[11,15,4,5,9] := by
  rfl

theorem image66 (b : Nat) (hb : b≤1) :
    (step 66 [11,15,4,5,9] b).take 5=[11,8,10,9,14+b] := by
  rcases bit_cases b hb with rfl | rfl <;> rfl

theorem image67 (b c : Nat) (hb : b≤1) (hc : c≤1) :
    (step 67 [11,8,10,9,14+b] c).take 5=[3,18,1,0,fifth68 b c] := by
  rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> rfl

theorem image68 (b c d : Nat) (hb : b≤1) (hc : c≤1) (hd : d≤1) :
    (step 68 [3,18,1,0,fifth68 b c] d).take 4=[12,10,1,fourth69 b c d] := by
  rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    rcases bit_cases d hd with rfl | rfl <;> rfl

theorem selected (b c d x : Nat) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (image : x=fourth69 b c d)
    (allowed : x∈[0,1,2,3,5,6,7]) (not_three : x≠3) :
    (b=0 ∧ c=1 ∧ x=1) ∨ (b=1 ∧ c=0 ∧ x=2) := by
  rcases bit_cases b hb with rfl | rfl
  · rcases bit_cases c hc with rfl | rfl
    · have outside : x=9 ∨ x=10 := by
        unfold fourth69 fifth68 at image
        omega
      simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
      omega
    · have one : x=1 := by
        unfold fourth69 fifth68 at image
        omega
      exact Or.inl ⟨rfl,rfl,one⟩
  · rcases bit_cases c hc with rfl | rfl
    · have two : x=2 := by
        unfold fourth69 fifth68 at image
        omega
      exact Or.inr ⟨rfl,rfl,two⟩
    · have three : x=3 := by
        unfold fourth69 fifth68 at image
        omega
      exact False.elim (not_three three)

theorem three_future (z : Nat) (h : Terminal69OneFourth.Selected 3 z) : z=17 := by
  rcases h with h | h | h | h | h | h | h
  all_goals omega

theorem small_future (x z : Nat)
    (hx : x=1 ∨ x=2) (h : Terminal69OneFourth.Selected x z) :
    (x=1 ∧ z∈[9,10,11,12]) ∨ (x=2 ∧ z∈[13,14,15,16]) := by
  rcases h with h | h | h | h | h | h | h
  · omega
  · exact Or.inl h
  · exact Or.inr h
  · omega
  · omega
  · omega
  · omega

theorem incoming_one (r a z : Nat)
    (ports : (r,a,z)∈[(12,0,1),(12,1,3),(13,0,5),(13,1,7)])
    (one : z=1) : r=12 ∧ a=0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ports
  omega

#print axioms image65
#print axioms image66
#print axioms image67
#print axioms image68
#print axioms selected
#print axioms three_future
#print axioms small_future
#print axioms incoming_one
end W20ScalarT240.Terminal65SeventeenElevenTwelveNine
