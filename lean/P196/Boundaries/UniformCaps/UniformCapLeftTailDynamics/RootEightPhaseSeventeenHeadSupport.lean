import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix

/-! A necessary head support for the SAME phase17 word. The full phase16
and phase18 word maps retain all boundary digits; every carry below comes
from an actual neighboring word. No return or existence claim is made. -/
namespace UniformCapLeftTailDynamics.PhaseSeventeenHead
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem phase16_head_lower (D : List Nat) :
    3≤(phase16Prefix D).headD 0 := by
  cases D with
  | nil =>
      simp [phase16Prefix,digits,exitCarry]
  | cons x T =>
      change 3≤(x+0)%10+(3+exitCarry (x::T).reverse 1)
      omega

private theorem head_support_scalar
    (e c d k u a : Nat)
    (he : 3≤e) (hc : c≤1) (hd : d≤1) (hk : k≤1)
    (hzero : (e+c)/10=0)
    (hu : u=(e+1)%10+(e+c)%10)
    (ha : a=u%10+(3+(u+d)/10))
    (hout : (a+k)/10=1) :
    e∈[3,4,7,8,9] := by
  have he9 : e≤9 := by omega
  by_cases h9 : e=9
  · simp [h9]
  · have he8 : e≤8 := by omega
    have hm0 : (e+c)%10=e+c := Nat.mod_eq_of_lt (by omega)
    have hm1 : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
    have huform : u=2*e+1+c := by
      rw [hm0,hm1] at hu
      omega
    have hu18 : u≤18 := by omega
    by_cases hlu : u<10
    · have hsmall : e=3 ∨ e=4 := by omega
      rcases hsmall with rfl|rfl <;> simp
    · have hq : (u+d)/10=1 := by omega
      have hm : u%10=u-10 := by omega
      have hu15 : 15≤u := by
        rw [hm,hq] at ha
        omega
      have hlarge : e=7 ∨ e=8 := by omega
      rcases hlarge with rfl|rfl <;> simp

/-- Both reverse guards refer to the actual words E and A, and U is
the aligned image of that SAME E. The complete terminal4 remains in hmap. -/
theorem phase16_eighteen_head_support
    (D E U A : List Nat)
    (hD : bounded D) (hE : bounded E) (hU : bounded U) (hA : bounded A)
    (hEform : E=phase16Prefix D)
    (hErev : exitCarry E.reverse 1=0)
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hmap : phase18Prefix U=A++[4])
    (hArev : exitCarry A.reverse 0=1) :
    E.headD 0∈[3,4,7,8,9] := by
  have _boundedD := hD
  cases E with
  | nil =>
      change (1 : Nat)=0 at hErev
      omega
  | cons e P =>
      cases A with
      | nil =>
          change (0 : Nat)=1 at hArev
          omega
      | cons a S =>
          let c := exitCarry P.reverse 1
          let R := N152CarrySeparation.NeutralRunInverse.aligned P ((e+1)/10) 1
          let u := (e+1)%10+(e+c)%10
          let d := exitCarry R.reverse 0
          let k := exitCarry S.reverse 0
          have hP : bounded P := by
            intro x hx
            exact hE x (List.mem_cons_of_mem e hx)
          have hS : bounded S := by
            intro x hx
            exact hA x (List.mem_cons_of_mem a hx)
          have hc : c≤1 :=
            exit_bound P.reverse 1 (by decide) (by simpa [bounded] using hP)
          have hk : k≤1 :=
            exit_bound S.reverse 0 (by decide) (by simpa [bounded] using hS)
          have hEzero : (e+c)/10=0 := by
            simpa only [List.reverse_cons,exit_append,exitCarry] using hErev
          have hAout : (a+k)/10=1 := by
            simpa only [List.reverse_cons,exit_append,exitCarry] using hArev
          have hUword : U=u::R := by
            simpa only [aligned_cons] using hUform
          have hR : bounded R := by
            intro x hx
            apply hU x
            rw [hUword]
            exact List.mem_cons_of_mem u hx
          have hd : d≤1 :=
            exit_bound R.reverse 0 (by decide) (by simpa [bounded] using hR)
          have hUrev : exitCarry (u::R).reverse 0=(u+d)/10 := by
            simp only [List.reverse_cons,exit_append,exitCarry,d]
          have hhead := congrArg (fun L : List Nat => L.headD 0) hmap
          rw [hUword] at hhead
          change u%10+(3+exitCarry (u::R).reverse 0)=a at hhead
          rw [hUrev] at hhead
          have he : 3≤e := by
            have hl := phase16_head_lower D
            rw [← hEform] at hl
            exact hl
          change e∈[3,4,7,8,9]
          exact head_support_scalar e c d k u a he hc hd hk hEzero rfl
            hhead.symm hAout

#print axioms phase16_eighteen_head_support
end UniformCapLeftTailDynamics.PhaseSeventeenHead
