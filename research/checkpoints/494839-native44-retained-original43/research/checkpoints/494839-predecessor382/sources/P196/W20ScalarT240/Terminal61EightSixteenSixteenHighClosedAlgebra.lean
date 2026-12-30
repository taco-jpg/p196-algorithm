import P196.W20ScalarT240.Terminal61EightSixteenTwelveClosedAlgebra

namespace W20ScalarT240.Terminal61EightSixteenSixteenHighClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have bound := a.isLt
  have choice : a.val=0 ∨ a.val=1 := by omega
  rcases choice with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

theorem row62_sixteen_one :
    Terminal61EightHighFifth.row62 16 16 1=[15,12,17,13,14] := by rfl

theorem row63_sixteen_one (b : Fin 2) :
    Terminal61EightHighFifth.row63 16 16 1 b=[7,9,11,12,9] := by
  rcases bit_cases b with rfl | rfl <;> rfl

theorem row64_sixteen_one (b c : Fin 2) :
    Terminal61EightHighFifth.row64 16 16 1 b c=
      [15,9,3,5+(9+c.val)/10,(9+c.val)%10] := by
  rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> rfl

theorem row65_sixteen_one (b c d : Fin 2) :
    Terminal61EightHighFifth.row65 16 16 1 b c d=
      [5,13,8+(9+c.val)/10,
        ((9+c.val)%10)%10+5+(9+c.val)/10+((9+c.val)%10+d.val)/10] := by
  rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;> rfl

theorem coordinate62 (t b : Nat) (ht : t≤18) (hb : b≤1) :
    ((step 62 [15,12,17,13,14,t] b).take 6).getD 5 0=
      (t+1)%10+4+(t+b)/10 := by
  change (t+1)%10+(14+(t+b)/10)%10=(t+1)%10+4+(t+b)/10
  have quotient : (t+b)/10≤1 := by omega
  omega

theorem coordinate63_four (z c : Nat) :
    ((step 63 [7,9,11,12,9,4,z] c).take 7).getD 6 0=
      z%10+(z+c)%10 := by rfl

theorem sixth_joint (t z v x : Fin 19) (b c d : Fin 2)
    (image63 : z.val=(t.val+1)%10+4+(t.val+b.val)/10)
    (image64 : v.val=(z.val+1)%10+(z.val+c.val)%10)
    (image65 : x.val=v.val+9)
    (zero63 : (z.val+c.val)/10=0)
    (zero64 : (v.val+d.val)/10=0)
    (cover65 : x.val∈[16,17,18]) :
    (((t.val=4 ∨ t.val=13) ∧ z.val=9) ∨
      (t.val=9 ∧ b.val=0 ∧ z.val=4)) ∧
      c.val=0 ∧ v.val=9 ∧ d.val=0 ∧ x.val=18 := by
  have ht := t.isLt
  have hz := z.isLt
  have hv := v.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have zfour : 4≤z.val := by omega
  have znine : z.val≤9 := by omega
  have vnine : v.val≤9 := by omega
  have zcases : z.val=4 ∨ z.val=9 := by
    by_cases nine : z.val=9
    · exact Or.inr nine
    · have small : z.val≤8 := by omega
      have first : (z.val+1)%10=z.val+1 := Nat.mod_eq_of_lt (by omega)
      have second : (z.val+c.val)%10=z.val+c.val := Nat.mod_eq_of_lt (by omega)
      rw [first,second] at image64
      exact Or.inl (by omega)
  have cAndV : c.val=0 ∧ v.val=9 := by
    rcases zcases with four | nine
    · rw [four] at image64 zero63
      omega
    · rw [nine] at image64 zero63
      omega
  have dzero : d.val=0 := by omega
  have quotient : (t.val+b.val)/10≤1 := by omega
  have qcases : (t.val+b.val)/10=0 ∨ (t.val+b.val)/10=1 := by omega
  have source : ((t.val=4 ∨ t.val=13) ∧ z.val=9) ∨
      (t.val=9 ∧ b.val=0 ∧ z.val=4) := by
    rcases zcases with four | nine
    · right
      rw [four] at image63
      exact ⟨by omega,by omega,four⟩
    · left
      refine ⟨?_,nine⟩
      rw [nine] at image63
      rcases qcases with zero | one
      · rw [zero] at image63
        exact Or.inl (by omega)
      · rw [one] at image63
        exact Or.inr (by omega)
  exact ⟨source,cAndV.1,cAndV.2,dzero,by omega⟩

#print axioms sixth_joint
end W20ScalarT240.Terminal61EightSixteenSixteenHighClosed
