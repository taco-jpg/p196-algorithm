import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSourceAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSource
open Terminal53IncomingBounds
open Terminal56SixSixteenSixteenSource
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwelveSourceHelper0" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenSourceAlgebra
    `W20ScalarT240.Terminal56SixSixteenSixteenSource.quotient_bound)
private abbrev quotient_bound := p196TwelveSourceHelper0

elab "p196TwelveSourceHelper1" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenSourceAlgebra
    `W20ScalarT240.Terminal56SixSixteenSixteenSource.large_low)
private abbrev large_low := p196TwelveSourceHelper1

theorem source_twelve (i x a : Nat)
    (selected : Terminal56SixSixteenSixthSource.Selection i x a 12) :
    (i=0 ∧ ((x=10 ∧ a=1) ∨ (x=15 ∧ a=0))) ∨
    (i=1 ∧ ((x=0 ∧ a=1) ∨ (x=5 ∧ a=0))) ∨
    (i=2 ∧ ((x=10 ∧ a=1) ∨ (x=15 ∧ a=0))) := by
  simp only [Terminal56SixSixteenSixthSource.Selection,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  omega

private theorem sixth_preimage (z f x : Nat)
    (hz : z≤18) (zero : (z+f)/10=0)
    (hx : x=10 ∨ x=15) (image : (z+1)%10+9=x) :
    (x=10 ∧ z=0) ∨ (x=15 ∧ z=5) := by
  have upper : z≤9 := by omega
  rcases hx with rfl | rfl
  · exact Or.inl ⟨rfl,by omega⟩
  · exact Or.inr ⟨rfl,by omega⟩

theorem incoming_sixth_coordinates (s t u v w z f x : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (entry : (row53wide s t u v w z f).take 5=[12,10,5,6,2] ∨
      (row53wide s t u v w z f).take 5=[12,14,10,11,6])
    (hx : x=10 ∨ x=15) (value : (row53wide s t u v w z f).getD 5 0=x) :
    (v=12 ∨ v=16) ∧ w=9 ∧ (z+f)/10=0 ∧
      ((x=10 ∧ z=0) ∨ (x=15 ∧ z=5)) := by
  have ports : (v=12 ∨ v=16) ∧ w=9 ∧ (z+f)/10=0 := by
    rcases entry with five | ten
    · obtain ⟨v12,w9,zero⟩ := five_two_ports s t u v w z f hsrc hu hv hw hz hf five
      exact ⟨Or.inl v12,w9,zero⟩
    · obtain ⟨v16,w9,zero⟩ := ten_six_ports s t u v w z f hsrc hu hv hw hz hf ten
      exact ⟨Or.inr v16,w9,zero⟩
  have hL := p196Sixteen52LowBound s t hsrc
  have low5 := large_low v ((u+low3 s t)/10) ports.1 (quotient_bound u _ hu hL)
  have image : (row53wide s t u v w z f).getD 5 0=(z+1)%10+9 := by
    simpa only [low5,ports.2.1,ports.2.2] using wide_sixth s t u v w z f
  exact ⟨ports.1,ports.2.1,ports.2.2,
    sixth_preimage z f x hz ports.2.2 hx (image.symm.trans value)⟩

theorem zero_tail_bounds (r d a k : Nat) (hr : r≤18) (hd : d≤1) (ha : a≤1)
    (image : k=r%10+(0+(r+d)/10)%10)
    (cut : (k+a)/10=1) : 9≤k ∧ k≤10 := by
  have qbound := quotient_bound r d hr hd
  have high : (0+(r+d)/10)%10=(r+d)/10 := by omega
  rw [high] at image
  have remainder : r%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt r (by decide : 0<10))
  omega

theorem five_tail_bounds (r d a k : Nat) (hr : r≤18) (hd : d≤1) (ha : a≤1)
    (image : k=r%10+(5+(r+d)/10)%10)
    (cut : (k+a)/10=0) : 5≤k ∧ k≤9 ∧ (k=9 → a=0) := by
  have qbound := quotient_bound r d hr hd
  have high : (5+(r+d)/10)%10=5+(r+d)/10 := by omega
  rw [high] at image
  omega

#print axioms source_twelve
#print axioms incoming_sixth_coordinates
#print axioms zero_tail_bounds
#print axioms five_tail_bounds
end W20ScalarT240.Terminal56SixSixteenTwelveSource
