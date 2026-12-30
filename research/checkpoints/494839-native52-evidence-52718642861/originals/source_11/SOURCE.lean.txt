import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal0SixEarly
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Choice (n : Nat) : Prop := n=0 ∨ n=1 ∨ n=2 ∨ n=10 ∨ n=11
def third1 (n : Nat) : Nat := n%10+6+n/10
def third2 (n a : Nat) : Nat := 2*third1 n+1+a
def third3 (n a : Nat) : Nat := third2 n a%10
def third4 (n a c : Nat) : Nat := 2*third3 n a+1+c
def second5 (n a c d : Nat) : Nat :=
  third4 n a c%10+7+(third4 n a c+d)/10

def Selected (n a c m : Nat) : Prop :=
  (n=0 ∧ a=0 ∧ c=0 ∧ m=14) ∨
  (n=1 ∧ a=0 ∧ c=0 ∧ m=9) ∨
  (n=1 ∧ a=0 ∧ c=1 ∧ m=10) ∨
  (n=2 ∧ a=0 ∧ c=1 ∧ m=14) ∨
  (n=10 ∧ a=0 ∧ c=0 ∧ m=9) ∨
  (n=10 ∧ a=0 ∧ c=1 ∧ m=10) ∨
  (n=11 ∧ a=0 ∧ c=1 ∧ m=14)

def RefinedSelected (n a c m : Nat) : Prop :=
  (n=0 ∧ a=0 ∧ c=0 ∧ m=14) ∨
  (n=1 ∧ a=0 ∧ c=1 ∧ m=10) ∨
  (n=2 ∧ a=0 ∧ c=1 ∧ m=14) ∨
  (n=10 ∧ a=0 ∧ c=1 ∧ m=10) ∨
  (n=11 ∧ a=0 ∧ c=1 ∧ m=14)

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

theorem image0 (n e : Nat) (hn : Choice n) (he : e≤1) :
    step 0 [17,3,6,n] e=[11,9,third1 n] := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
  rcases bit_cases e he with rfl | rfl <;> rfl

theorem image1 (n a : Nat) (hn : Choice n) (ha : a≤1) :
    step 1 [11,9,third1 n] a=[3,9,third2 n a] := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
  rcases bit_cases a ha with rfl | rfl <;> rfl

theorem image2 (n a b : Nat) (hn : Choice n) (ha : a≤1) (hb : b≤1) :
    step 2 [3,9,third2 n a] b=[9,13,third3 n a] := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
  rcases bit_cases a ha with rfl | rfl <;>
  rcases bit_cases b hb with rfl | rfl <;> rfl

theorem image3 (n a c : Nat) (hn : Choice n) (ha : a≤1) (hc : c≤1) :
    step 3 [9,13,third3 n a] c=[0,7,third4 n a c] := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
  rcases bit_cases a ha with rfl | rfl <;>
  rcases bit_cases c hc with rfl | rfl <;> rfl

theorem image4 (n a c d : Nat) (hn : Choice n)
    (ha : a≤1) (hc : c≤1) (hd : d≤1) :
    step 4 [0,7,third4 n a c] d=[7,second5 n a c d] := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
  rcases bit_cases a ha with rfl | rfl <;>
  rcases bit_cases c hc with rfl | rfl <;>
  rcases bit_cases d hd with rfl | rfl <;> rfl

theorem selected (n a c d : Nat) (hn : Choice n)
    (ha : a≤1) (hc : c≤1) (hd : d≤1)
    (hm : second5 n a c d=9 ∨ second5 n a c d=10 ∨ second5 n a c d=14) :
    Selected n a c (second5 n a c d) := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
  rcases bit_cases a ha with rfl | rfl <;>
  rcases bit_cases c hc with rfl | rfl <;>
  rcases bit_cases d hd with rfl | rfl <;>
    simp_all [Selected,second5,third4,third3,third2,third1]

theorem selected_carry (n a c m : Nat) (h : Selected n a c m) : a=0 := by
  rcases h with h | h | h | h | h | h | h <;> omega

theorem refined_selected (n a c m : Nat) (h : Selected n a c m)
    (notEleven : third4 n a c≠11) : RefinedSelected n a c m := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl h
  · rcases h with ⟨rfl,rfl,rfl,_⟩
    exact False.elim (notEleven rfl)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases h with ⟨rfl,rfl,rfl,_⟩
    exact False.elim (notEleven rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

#print axioms image0
#print axioms image1
#print axioms image2
#print axioms image3
#print axioms image4
#print axioms selected
#print axioms selected_carry
#print axioms refined_selected
end W20ScalarT240.Terminal0SixEarly
