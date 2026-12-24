import Init

/-! Phase-two inward arithmetic for the actual sixth-root composition.
These implications reuse phase-four constraints supplied by the physical
continuation. They do not quantify over independent row coefficients. -/
namespace UniformCapLeftTailDynamics.OpeningSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem common_phase2_fifth_domain (n a b v3 w4 v4 : Nat)
    (hn : n≤18) (ha : a≤1) (hb : b≤1)
    (h3 : v3=(9+(n+a)/10)%10+(n+1)%10)
    (hw4 : w4=2*(4+(n+a)/10)+(v3+b)/10+1)
    (hv4 : v4=(v3+b)%10+v3%10)
    (h10 : w4=10 → v4=18)
    (h11 : w4=11 → v4=7 ∨ v4=16)
    (h12 : w4=12 → v4≠0 ∧ v4≠1 ∧ v4≠9) :
    n∈[9,12,17] := by
  have hbeta : (n+a)/10≤1 := by omega
  by_cases hb0 : (n+a)/10=0
  · have hn9 : n≤9 := by omega
    by_cases he : n=9
    · simp only [List.mem_cons,List.mem_nil_iff,or_false]
      omega
    · have hn8 : n≤8 := by omega
      have hv3 : v3=10+n := by omega
      have hk : (v3+b)/10=1 := by omega
      have hw : w4=10 := by omega
      have hv := h10 hw
      have hsmall : v4≤17 := by omega
      omega
  · have hb1 : (n+a)/10=1 := by omega
    have hv3 : v3=(n+1)%10 := by omega
    have hv3B : v3≤9 := by omega
    have hkB : (v3+b)/10≤1 := by omega
    by_cases hk0 : (v3+b)/10=0
    · have hw : w4=11 := by omega
      have hv := h11 hw
      have hm : v4=2*v3+b := by omega
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      omega
    · have hk1 : (v3+b)/10=1 := by omega
      have hw : w4=12 := by omega
      have hv := h12 hw
      have hv9 : v4=9 := by omega
      exact False.elim (hv.2.2 hv9)

theorem special_phase2_fifth_domain (n a b v3 w4 v4 : Nat)
    (hn : n≤18) (ha : a≤1) (hb : b≤1)
    (h3 : v3=(n+a)/10+n%10)
    (hw4 : w4=11+(v3+b)/10)
    (hv4 : v4=(v3+b)%10+v3%10)
    (h11 : w4=11 → v4=7 ∨ v4=16)
    (h12 : w4=12 → v4≠0 ∧ v4≠1 ∧ v4≠9) :
    n∈[3,8,12,17] := by
  have hbeta : (n+a)/10≤1 := by omega
  have hv3B : v3≤10 := by omega
  have hkB : (v3+b)/10≤1 := by omega
  by_cases hk0 : (v3+b)/10=0
  · have hw : w4=11 := by omega
    have hv := h11 hw
    have hm : v4=2*v3+b := by omega
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    omega
  · have hk1 : (v3+b)/10=1 := by omega
    have hw : w4=12 := by omega
    have hv := h12 hw
    have hsmall : v4=0 ∨ v4=1 ∨ v4=9 := by omega
    rcases hsmall with he|he|he
    · exact False.elim (hv.1 he)
    · exact False.elim (hv.2.1 he)
    · exact False.elim (hv.2.2 he)

#print axioms common_phase2_fifth_domain
#print axioms special_phase2_fifth_domain
end UniformCapLeftTailDynamics.OpeningSixthArithmetic
