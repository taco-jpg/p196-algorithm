import Init

/-! Phase-two inward arithmetic for the actual sixth-root composition.
These implications reuse phase-four constraints supplied by the physical
continuation. They do not quantify over independent row coefficients. -/
namespace UniformCapLeftTailDynamics.OpeningSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Closed 19*2*2 certificate for the displayed common arithmetic. -/
private theorem common_finite :
    ∀ (n : Fin 19) (a b : Fin 2),
      let v3 := (9+(n.val+a.val)/10)%10+(n.val+1)%10
      let w4 := 2*(4+(n.val+a.val)/10)+(v3+b.val)/10+1
      let v4 := (v3+b.val)%10+v3%10
      (w4=10 → v4=18) →
      (w4=11 → v4=7 ∨ v4=16) →
      (w4=12 → v4≠0 ∧ v4≠1 ∧ v4≠9) →
      n.val∈[9,12,17] := by
  decide

/-- Closed 19*2*2 certificate for the displayed special arithmetic. -/
private theorem special_finite :
    ∀ (n : Fin 19) (a b : Fin 2),
      let v3 := (n.val+a.val)/10+n.val%10
      let w4 := 11+(v3+b.val)/10
      let v4 := (v3+b.val)%10+v3%10
      (w4=11 → v4=7 ∨ v4=16) →
      (w4=12 → v4≠0 ∧ v4≠1 ∧ v4≠9) →
      n.val∈[3,8,12,17] := by
  decide

theorem common_phase2_fifth_domain (n a b v3 w4 v4 : Nat)
    (hn : n≤18) (ha : a≤1) (hb : b≤1)
    (h3 : v3=(9+(n+a)/10)%10+(n+1)%10)
    (hw4 : w4=2*(4+(n+a)/10)+(v3+b)/10+1)
    (hv4 : v4=(v3+b)%10+v3%10)
    (h10 : w4=10 → v4=18)
    (h11 : w4=11 → v4=7 ∨ v4=16)
    (h12 : w4=12 → v4≠0 ∧ v4≠1 ∧ v4≠9) :
    n∈[9,12,17] := by
  subst v3 w4 v4
  exact common_finite ⟨n,Nat.lt_succ_of_le hn⟩
    ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    h10 h11 h12

theorem special_phase2_fifth_domain (n a b v3 w4 v4 : Nat)
    (hn : n≤18) (ha : a≤1) (hb : b≤1)
    (h3 : v3=(n+a)/10+n%10)
    (hw4 : w4=11+(v3+b)/10)
    (hv4 : v4=(v3+b)%10+v3%10)
    (h11 : w4=11 → v4=7 ∨ v4=16)
    (h12 : w4=12 → v4≠0 ∧ v4≠1 ∧ v4≠9) :
    n∈[3,8,12,17] := by
  subst v3 w4 v4
  exact special_finite ⟨n,Nat.lt_succ_of_le hn⟩
    ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩ h11 h12

#print axioms common_phase2_fifth_domain
#print axioms special_phase2_fifth_domain
end UniformCapLeftTailDynamics.OpeningSixthArithmetic
