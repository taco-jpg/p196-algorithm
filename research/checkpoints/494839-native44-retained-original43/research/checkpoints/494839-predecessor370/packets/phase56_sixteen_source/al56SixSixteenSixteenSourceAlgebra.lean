import Lean
import P196.W20ScalarT240.Terminal56SixFifteenThreeClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixthSourceAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenSource
open Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196Sixteen52FiveCoordinates" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixFifteenThreeClosedAlgebra
    `W20ScalarT240.Terminal56SixFifteenThreeClosed.five_coordinates)

elab "p196Sixteen52TenCoordinates" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixFifteenThreeClosedAlgebra
    `W20ScalarT240.Terminal56SixFifteenThreeClosed.ten_coordinates)

elab "p196Sixteen52LowBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixFifteenThreeClosedAlgebra
    `W20ScalarT240.Terminal56SixFifteenThreeClosed.low3_bound)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem quotient_bound (v c : Nat) (hv : v≤18) (hc : c≤1) :
    (v+c)/10≤1 := by omega

theorem source_sixteen (i x a : Nat)
    (selected : Terminal56SixSixteenSixthSource.Selection i x a 16) :
    (i=0 ∧ ((x=11 ∧ a=1) ∨ (x=16 ∧ a=0))) ∨
    (i=1 ∧ ((x=1 ∧ a=1) ∨ (x=6 ∧ a=0))) ∨
    (i=2 ∧ ((x=11 ∧ a=1) ∨ (x=16 ∧ a=0))) := by
  simp only [Terminal56SixSixteenSixthSource.Selection,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  omega

theorem reflected_zero (b v w L E : Nat)
    (hb : b≤6) (hv : v=b+1 ∨ v=b+10) (hw : w≤18)
    (hL : L≤1) (hE : E≤1)
    (image : (w+(v+L)/10)%10+(v+(w+E)/10)%10=b) :
    v=b+10 ∧ w=9 ∧ E=0 := by
  have qbound := quotient_bound w E hw hE
  rcases hv with small | large
  · rw [small] at image
    have low : (b+1+L)/10=0 := by omega
    have high : (b+1+(w+E)/10)%10=b+1+(w+E)/10 := by omega
    rw [low,Nat.add_zero,high] at image
    omega
  · rw [large] at image
    have low : (b+10+L)/10=1 := by omega
    have high : (b+10+(w+E)/10)%10=b+(w+E)/10 := by omega
    rw [low,high] at image
    have rem : (w+1)%10=0 := by omega
    have zero : (w+E)/10=0 := by omega
    have split : (w+1)%10+10*((w+1)/10)=w+1 := Nat.mod_add_div (w+1) 10
    have divBound : (w+1)/10≤1 := by omega
    have nine : w=9 := by omega
    refine ⟨large,nine,?_⟩
    rw [nine] at zero
    omega

theorem five_two_ports (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (entry : (row53wide s t u v w z f).take 5=[12,10,5,6,2]) :
    v=12 ∧ w=9 ∧ (z+f)/10=0 := by
  have four : (row53wide s t u v w z f).take 4=[12,10,5,6] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  obtain ⟨_,selectedV⟩ :=
    p196Sixteen52FiveCoordinates s t u v w z f hsrc hu hv hw hz hf four
  have hL := p196Sixteen52LowBound s t hsrc
  have hL4 := quotient_bound u (low3 s t) hu hL
  have hE := quotient_bound z f hz hf
  have fifth := take_value _ [12,10,5,6,2] 5 4 (by decide) entry
  change (row53wide s t u v w z f).getD 4 0=2 at fifth
  rw [wide_fifth] at fifth
  change (w+(v+(u+low3 s t)/10)/10)%10+
    (v+(w+(z+f)/10)/10)%10=2 at fifth
  exact reflected_zero 2 v w ((u+low3 s t)/10) ((z+f)/10)
    (by decide) selectedV hw hL4 hE fifth

theorem ten_six_ports (s t u v w z f : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (entry : (row53wide s t u v w z f).take 5=[12,14,10,11,6]) :
    v=16 ∧ w=9 ∧ (z+f)/10=0 := by
  have four : (row53wide s t u v w z f).take 4=[12,14,10,11] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  obtain ⟨_,selectedV⟩ :=
    p196Sixteen52TenCoordinates s t u v w z f hsrc hu hv hw hz hf four
  have hL := p196Sixteen52LowBound s t hsrc
  have hL4 := quotient_bound u (low3 s t) hu hL
  have hE := quotient_bound z f hz hf
  have fifth := take_value _ [12,14,10,11,6] 5 4 (by decide) entry
  change (row53wide s t u v w z f).getD 4 0=6 at fifth
  rw [wide_fifth] at fifth
  change (w+(v+(u+low3 s t)/10)/10)%10+
    (v+(w+(z+f)/10)/10)%10=6 at fifth
  exact reflected_zero 6 v w ((u+low3 s t)/10) ((z+f)/10)
    (by decide) selectedV hw hL4 hE fifth

private theorem large_low (v L : Nat) (hv : v=12 ∨ v=16) (hL : L≤1) :
    (v+L)/10=1 := by
  rcases hv with rfl | rfl <;> omega

private theorem sixth_preimage (z f x : Nat)
    (hz : z≤18) (zero : (z+f)/10=0)
    (hx : x=11 ∨ x=16) (image : (z+1)%10+9=x) :
    (x=11 ∧ z=1) ∨ (x=16 ∧ z=6) := by
  have upper : z≤9 := by omega
  rcases hx with rfl | rfl
  · exact Or.inl ⟨rfl,by omega⟩
  · exact Or.inr ⟨rfl,by omega⟩

theorem incoming_sixth_coordinates (s t u v w z f x : Nat)
    (hsrc : Source52 s t) (hu : u≤18) (hv : v≤18)
    (hw : w≤18) (hz : z≤18) (hf : f≤1)
    (entry : (row53wide s t u v w z f).take 5=[12,10,5,6,2] ∨
      (row53wide s t u v w z f).take 5=[12,14,10,11,6])
    (hx : x=11 ∨ x=16) (value : (row53wide s t u v w z f).getD 5 0=x) :
    (v=12 ∨ v=16) ∧ w=9 ∧ (z+f)/10=0 ∧
      ((x=11 ∧ z=1) ∨ (x=16 ∧ z=6)) := by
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

theorem one_tail_bounds (r d a k : Nat) (hr : r≤18) (hd : d≤1) (ha : a≤1)
    (image : k=r%10+(1+(r+d)/10)%10)
    (cut : (k+a)/10=1) : 9≤k ∧ k≤11 := by
  have qbound := quotient_bound r d hr hd
  have high : (1+(r+d)/10)%10=1+(r+d)/10 := by omega
  rw [high] at image
  have remainder : r%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt r (by decide : 0<10))
  omega

theorem six_tail_bounds (r d a k : Nat) (hr : r≤18) (hd : d≤1) (ha : a≤1)
    (image : k=r%10+(6+(r+d)/10)%10)
    (cut : (k+a)/10=0) : 6≤k ∧ k≤9 ∧ (k=9 → a=0) := by
  have qbound := quotient_bound r d hr hd
  have high : (6+(r+d)/10)%10=6+(r+d)/10 := by omega
  rw [high] at image
  omega

#print axioms source_sixteen
#print axioms reflected_zero
#print axioms five_two_ports
#print axioms ten_six_ports
#print axioms incoming_sixth_coordinates
#print axioms one_tail_bounds
#print axioms six_tail_bounds
end W20ScalarT240.Terminal56SixSixteenSixteenSource
