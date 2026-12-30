import P196.W20ScalarT240.Terminal0SixTenFifthAlgebra

/-! The new incoming join uses symbolic equations only. The accepted
phase0 ten and phase1 images are reused without evaluating their proofs. -/
namespace W20ScalarT240.Terminal0SixFifteenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def fourth1 (n z E : Nat) : Nat :=
  if n=1 then z%10+1+(z+E)/10 else (z+1)%10+(z+E)/10

theorem image0_one (z E : Nat) (hz : z≤18) (hE : E≤1) :
    step 0 [17,3,6,1,z] E=[11,9,7,z%10+1+(z+E)/10] := by
  have q : (z+E)/10≤1 := by omega
  change [4+(17+(3+(6+(1+(z+E)/10)/10)/10)/10)%10,
    6+(3+(6+(1+(z+E)/10)/10)/10)%10,
    1+(6+(1+(z+E)/10)/10)%10,
    z%10+(1+(z+E)/10)%10]=[11,9,7,z%10+1+(z+E)/10]
  have h0 : 4+(17+(3+(6+(1+(z+E)/10)/10)/10)/10)%10=11 := by omega
  have h1 : 6+(3+(6+(1+(z+E)/10)/10)/10)%10=9 := by omega
  have h2 : 1+(6+(1+(z+E)/10)/10)%10=7 := by omega
  have h3 : z%10+(1+(z+E)/10)%10=z%10+1+(z+E)/10 := by omega
  rw [h0,h1,h2,h3]

theorem image0_five (n z E : Nat) (hn : n=1 ∨ n=10)
    (hz : z≤18) (hE : E≤1) :
    step 0 [17,3,6,n,z] E=[11,9,7,fourth1 n z E] := by
  rcases hn with rfl | rfl
  · simpa only [fourth1,ite_true] using image0_one z E hz hE
  · simpa only [fourth1,show ¬(10=1) from by decide,ite_false] using
      Terminal0SixTenFifth.step0_173610 z E hz hE

theorem image1_zero (v A : Nat) (hv : v≤18) (hA : A≤1)
    (gate : (v+A)/10=0) :
    step 1 [11,9,7,v] A=[3,9,15,v%10+(v+A)%10] := by
  simpa only [gate,Nat.add_zero] using
    Terminal0SixTenFifth.step1_1197 v A hv hA

def Selected (v A p b : Nat) : Prop :=
  (v=2 ∧ A=0 ∧ p=4 ∧ b=0) ∨
  (v=2 ∧ A=1 ∧ p=5 ∧ b=0) ∨
  (v=3 ∧ A=0 ∧ p=6 ∧ b=0) ∨
  (v=6 ∧ A=1 ∧ p=13 ∧ b=1) ∨
  (v=7 ∧ A=0 ∧ p=14 ∧ b=1) ∨
  (v=7 ∧ A=1 ∧ p=15 ∧ b=1)

theorem selected (v A p b B : Nat) (hA : A≤1) (hB : B≤1)
    (gate : (v+A)/10=0) (image : p=v%10+(v+A)%10)
    (link2 : b=(p+B)/10) (values : p∈[4,5,6,13,14,15]) :
    Selected v A p b := by
  have small : v+A<10 := by omega
  have vsmall : v<10 := by omega
  have linear : p=2*v+A := by
    rw [Nat.mod_eq_of_lt vsmall,Nat.mod_eq_of_lt small] at image
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,rfl,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,rfl,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,rfl,by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,rfl,by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,by omega⟩))))

theorem selected_bounds (v A p b : Nat) (h : Selected v A p b) :
    2≤v ∧ v≤7 ∧ v∈[2,3,6,7] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases h with h | h | h | h | h | h <;> omega

theorem source_relation (n z E e v : Nat) (hn : n=1 ∨ n=10)
    (hz : z≤18) (hE : E≤1) (he : e=(z+E)/10)
    (hv : v=fourth1 n z E) (lower : 2≤v) (upper : v≤7) :
    z+1=v+9*e := by
  have quotient : (z+E)/10≤1 := by omega
  have nine : z≠9 := by
    intro eq
    subst z
    rcases hn with rfl | rfl <;>
      simp only [fourth1,ite_true,show ¬(10=1) from by decide,ite_false] at hv <;> omega
  by_cases low : z≤8
  · have q : (z+E)/10=0 := by omega
    have m0 : z%10=z := Nat.mod_eq_of_lt (by omega)
    have m1 : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    have e0 : e=0 := he.trans q
    rcases hn with rfl | rfl <;>
      simp only [fourth1,ite_true,show ¬(10=1) from by decide,ite_false,
        q,m0,m1,Nat.add_zero] at hv <;> omega
  · have ten : 10≤z := by omega
    have q : (z+E)/10=1 := by omega
    have m0 : z%10=z-10 := by omega
    have m1 : (z+1)%10=z-9 := by omega
    have e1 : e=1 := he.trans q
    rcases hn with rfl | rfl <;>
      simp only [fourth1,ite_true,show ¬(10=1) from by decide,ite_false,
        q,m0,m1] at hv <;> omega

theorem source_values (z v e : Nat) (he : e≤1)
    (hv : v∈[2,3,6,7]) (relation : z+1=v+9*e) :
    z∈[1,2,5,6,10,11,14,15] := by
  have choices : e=0 ∨ e=1 := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
  rcases choices with h | h <;> rcases hv with h2 | h3 | h6 | h7 <;> omega

#print axioms image0_one
#print axioms image0_five
#print axioms image1_zero
#print axioms selected
#print axioms selected_bounds
#print axioms source_relation
#print axioms source_values
end W20ScalarT240.Terminal0SixFifteenIncoming
