import Init

/-! Numeric implications for the actual phase-four third-eleven branch.
The physical consumer must supply every equation from the same rows. -/
namespace UniformCapLeftTailDynamics.OpeningElevenFifthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem third_inlet_one
    (k5 k6 a7 a8 w6 z7 z8 x9 : Nat)
    (hk5 : k5≤1) (hk6 : k6≤1) (ha7 : a7≤1) (ha8 : a8≤1)
    (hw6 : w6=(9+k5)%10+9)
    (hz7 : z7=3+k5+(w6+k6)/10+w6%10)
    (hz8 : z8=10+2*k5+(z7+a7)/10)
    (hx9 : x9=8+(z8+a8)/10+z8%10)
    (hdom : x9=12 ∨ x9=16) : k5=1 := by
  by_cases he : k5=1
  · exact he
  · have hk0 : k5=0 := by omega
    have hw : w6=18 := by omega
    have hz : z7=12 := by omega
    have hz' : z8=11 := by omega
    have hx : x9=10 := by omega
    omega

theorem late_fourth_nine
    (v6 k6 k7 k8 a9 w7 w8 z9 x10 : Nat)
    (hv6 : v6≤18) (hw7B : w7≤18)
    (hk6 : k6≤1) (hk7 : k7≤1) (hk8 : k8≤1) (ha9 : a9≤1)
    (hw7 : w7=(9+k6)%10+v6%10)
    (hw8 : w8=6+2*k6+(w7+k7)/10)
    (hz9 : z9=(13+(w8+k8)/10)%10+(w8+1)%10)
    (hx10 : x10=(12+(z9+a9)/10)%10+3)
    (hdom : x10=5 ∨ x10=14) : v6=9 := by
  have ha7 : (w7+k7)/10≤1 := by omega
  have hw8lo : 6≤w8 := by omega
  have hw8hi : w8≤9 := by omega
  have hnot : ¬ w8≤8 := by
    intro hs
    have ha8 : (w8+k8)/10=0 := by omega
    have hz : z9=w8+4 := by omega
    have hb9 : (z9+a9)/10=1 := by omega
    have hx : x10=6 := by omega
    omega
  have hw89 : w8=9 := by omega
  have hk61 : k6=1 := by omega
  have ha71 : (w7+k7)/10=1 := by omega
  have hw7hi : w7≤9 := by omega
  have hw79 : w7=9 := by omega
  omega

theorem previous_fourth_values (v5 b5 : Nat)
    (hv5 : v5≤18) (hb5 : b5≤1)
    (hin : (v5+b5)/10=1)
    (hout : (v5+b5)%10+v5%10=9) :
    (v5=9 ∨ v5=14) ∧ b5=1 := by
  by_cases hv : v5<10
  · have he : v5=9 := by omega
    have hb : b5=1 := by omega
    exact ⟨Or.inl he,hb⟩
  · have he : v5=14 := by omega
    have hb : b5=1 := by omega
    exact ⟨Or.inr he,hb⟩

theorem fifth_values (n v a v5 : Nat)
    (hn : n≤18) (ha : a≤1) (hv : v=7 ∨ v=16)
    (hout : v5=(v+(n+a)/10)%10+(n+(v+1)/10)%10)
    (hvalues : v5=9 ∨ v5=14) : n∈[2,7,11,16] := by
  have hf : ∀ nn vv : Fin 19, ∀ aa : Fin 2,
      (vv.val=7 ∨ vv.val=16) →
      ((vv.val+(nn.val+aa.val)/10)%10+(nn.val+(vv.val+1)/10)%10=9 ∨
       (vv.val+(nn.val+aa.val)/10)%10+(nn.val+(vv.val+1)/10)%10=14) →
      nn.val∈[2,7,11,16] := by
    decide +kernel
  have hvb : v<19 := by rcases hv with hv|hv <;> omega
  apply hf ⟨n,by omega⟩ ⟨v,hvb⟩ ⟨a,by omega⟩ hv
  change (v+(n+a)/10)%10+(n+(v+1)/10)%10=9 ∨
    (v+(n+a)/10)%10+(n+(v+1)/10)%10=14
  rw [←hout]
  exact hvalues

#print axioms third_inlet_one
#print axioms late_fourth_nine
#print axioms previous_fourth_values
#print axioms fifth_values
end UniformCapLeftTailDynamics.OpeningElevenFifthArithmetic
