import Init

/-! Conditional scalar consequences of the same phase2/3 fifth outputs.
The four tiny finite certificates only prove arithmetic implications.
They do not enumerate caps, trajectories, or temporal return graphs. -/
namespace UniformCapLeftTailDynamics.OpeningCommonSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem twelve_middle_checked :
    ∀ n : Fin 13, ∀ d : Fin 2,
      (6+(n.val+d.val)/10=7 ∨ 6+(n.val+d.val)/10=16) →
      (n.val+d.val)%10+n.val%10 ∈ [2,7,11,16] →
      n.val=11 ∧ d.val=0 ∧
        (n.val+d.val)%10+n.val%10=2 ∧ 6+(n.val+d.val)/10=7 := by
  decide +kernel

private theorem seventeen_middle_checked :
    ∀ n : Fin 19, ∀ d : Fin 2, 7≤n.val →
      (16+(n.val+d.val)/10=7 ∨ 16+(n.val+d.val)/10=16) →
      (n.val+d.val)%10+n.val%10 ∈ [2,7,11,16] →
      n.val=8 ∧ d.val=0 ∧
        (n.val+d.val)%10+n.val%10=16 ∧ 16+(n.val+d.val)/10=16 := by
  decide +kernel

private theorem twelve_preimage_checked :
    ∀ m : Fin 19, ∀ a : Fin 2,
      11=(12+(m.val+a.val)/10)%10+(m.val+1)%10 →
      m.val=8 ∨ m.val=17 := by
  decide +kernel

private theorem seventeen_preimage_checked :
    ∀ m : Fin 19, ∀ a : Fin 2,
      8=(17+(m.val+a.val)/10)%10+(m.val+1)%10 →
      m.val=0 ∨ (m.val=9 ∧ a.val=1) := by
  decide +kernel

theorem twelve_branch (m a n3 d3 n4 v4 : Nat)
    (hm : m≤18) (ha : a≤1) (hd3 : d3≤1)
    (hsource : n3=(12+(m+a)/10)%10+(m+1)%10)
    (hfour : v4=6+(n3+d3)/10) (hv : v4=7 ∨ v4=16)
    (hout : n4=(n3+d3)%10+n3%10) (hmask : n4∈[2,7,11,16]) :
    (m=8 ∨ m=17) ∧ n3=11 ∧ d3=0 ∧ n4=2 ∧ v4=7 := by
  have hb : (m+a)/10≤1 := by omega
  have hsmall : (12+(m+a)/10)%10=2+(m+a)/10 := by omega
  have hrem : (m+1)%10<10 := Nat.mod_lt _ (by decide)
  have hn3 : n3≤12 := by rw [hsmall] at hsource; omega
  have hf := twelve_middle_checked
    ⟨n3,Nat.lt_succ_of_le hn3⟩ ⟨d3,Nat.lt_succ_of_le hd3⟩
    (by simpa only [hfour] using hv)
    (by simpa only [hout] using hmask)
  have hi : 11=(12+(m+a)/10)%10+(m+1)%10 := by
    exact (show n3=11 from hf.1).symm.trans hsource
  have hp := twelve_preimage_checked
    ⟨m,Nat.lt_succ_of_le hm⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hi
  exact ⟨hp,hf.1,hf.2.1,hout.trans hf.2.2.1,hfour.trans hf.2.2.2⟩

theorem seventeen_branch (m a n3 d3 n4 v4 : Nat)
    (hm : m≤18) (ha : a≤1) (hn3 : n3≤18) (hd3 : d3≤1)
    (hsource : n3=(17+(m+a)/10)%10+(m+1)%10)
    (hfour : v4=16+(n3+d3)/10) (hv : v4=7 ∨ v4=16)
    (hout : n4=(n3+d3)%10+n3%10) (hmask : n4∈[2,7,11,16]) :
    (m=0 ∨ (m=9 ∧ a=1)) ∧ n3=8 ∧ d3=0 ∧ n4=16 ∧ v4=16 := by
  have hb : (m+a)/10≤1 := by omega
  have hsmall : (17+(m+a)/10)%10=7+(m+a)/10 := by omega
  have hn3lo : 7≤n3 := by rw [hsmall] at hsource; omega
  have hf := seventeen_middle_checked
    ⟨n3,Nat.lt_succ_of_le hn3⟩ ⟨d3,Nat.lt_succ_of_le hd3⟩ hn3lo
    (by simpa only [hfour] using hv)
    (by simpa only [hout] using hmask)
  have hi : 8=(17+(m+a)/10)%10+(m+1)%10 := by
    exact (show n3=8 from hf.1).symm.trans hsource
  have hp := seventeen_preimage_checked
    ⟨m,Nat.lt_succ_of_le hm⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hi
  exact ⟨hp,hf.1,hf.2.1,hout.trans hf.2.2.1,hfour.trans hf.2.2.2⟩

#print axioms twelve_branch
#print axioms seventeen_branch
end UniformCapLeftTailDynamics.OpeningCommonSixthArithmetic
