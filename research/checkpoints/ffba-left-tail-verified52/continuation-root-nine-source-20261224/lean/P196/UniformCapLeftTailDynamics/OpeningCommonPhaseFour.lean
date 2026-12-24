import P196.UniformCapLeftTailDynamics.OpeningSixthContinuation
import P196.UniformCapLeftTailDynamics.OpeningSixthLate

/-! A direct two-edge reduction of the actual common row-two branch.
Only the existing phase-four inward constraints and eighteen-nine
obstruction are used; no fifth-domain classification is imported. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem common_phase4_arithmetic
    (n a b v3 w3 v4 w4 : Nat)
    (hn : n≤18) (ha : a≤1) (hb : b≤1)
    (hv3 : v3=(9+(n+a)/10)%10+(n+1)%10)
    (hw3 : w3=4+(n+a)/10)
    (hv4 : v4=(v3+b)%10+v3%10)
    (hw4 : w4=2*w3+(v3+b)/10+1)
    (h9 : v4=18 → w4=9 → False)
    (h10 : w4=10 → v4=18)
    (h11 : w4=11 → v4=7 ∨ v4=16)
    (h12 : w4=12 → v4≠9) : w4=11 := by
  have hc : (n+a)/10≤1 := by omega
  have hcases : (n+a)/10=0 ∨ (n+a)/10=1 := by omega
  rcases hcases with hc0|hc1
  · have hn9 : n≤9 := by omega
    have hw34 : w3=4 := by omega
    by_cases hn8 : n≤8
    · have hm : (n+1)%10=n+1 := by omega
      rw [hc0,hm] at hv3
      change v3=9+(n+1) at hv3
      have hv3eq : v3=n+10 := by omega
      have hk : (v3+b)/10=1 := by omega
      have hr1 : (v3+b)%10=n+b := by omega
      have hr2 : v3%10=n := by omega
      rw [hr1,hr2] at hv4
      have hw410 : w4=10 := by omega
      have he := h10 hw410
      omega
    · have hnexact : n=9 := by omega
      rw [hc0,hnexact] at hv3
      change v3=9 at hv3
      have hbcases : b=0 ∨ b=1 := by omega
      rcases hbcases with hb0|hb1
      · rw [hv3,hb0] at hv4 hw4
        change w4=2*w3+0+1 at hw4
        have hv418 : v4=18 := by simpa using hv4
        have hw49 : w4=9 := by omega
        exact False.elim (h9 hv418 hw49)
      · rw [hv3,hb1] at hv4 hw4
        change w4=2*w3+1+1 at hw4
        have hv49 : v4=9 := by simpa using hv4
        have hw410 : w4=10 := by omega
        have he := h10 hw410
        omega
  · have hw35 : w3=5 := by omega
    rw [hc1] at hv3
    change v3=0+(n+1)%10 at hv3
    have hv3le : v3≤9 := by
      have hh := Nat.mod_lt (n+1) (by decide : 0<10)
      omega
    by_cases hs : v3≤8
    · have hk : (v3+b)/10=0 := by omega
      omega
    · have hv39 : v3=9 := by omega
      have hbcases : b=0 ∨ b=1 := by omega
      rcases hbcases with hb0|hb1
      · rw [hv39,hb0] at hv4 hw4
        change w4=2*w3+0+1 at hw4
        have hv418 : v4=18 := by simpa using hv4
        have hw411 : w4=11 := by omega
        have he := h11 hw411
        omega
      · rw [hv39,hb1] at hv4 hw4
        change w4=2*w3+1+1 at hw4
        have hv49 : v4=9 := by simpa using hv4
        have hw412 : w4=12 := by omega
        exact False.elim (h12 hw412 hv49)

theorem returning_phase2_common_phase4
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (n : Nat) (hrow : Q 2=P++[n,9,14,4,17]) :
    tail2 (Q 4)=11 ∧ tail1 (Q 4)=9 ∧ tail0 (Q 4)=5 := by
  have hw2 : 5≤(Q 2).length := by rw [hrow]; simp
  have hw : 5≤(Q 0).length := by
    rw [returning_left_constant_width 0 Q h 2 (by decide)] at hw2
    exact hw2
  have hw3width : 5≤(Q 3).length := by
    rw [returning_left_constant_width 0 Q h 3 (by decide)]
    exact hw
  let a := exitCarry P (tableFrame 2).lowIn
  let b := exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn
  let v3 := tail3 (Q 3)
  let w3 := tail2 (Q 3)
  let z3 := tail1 (Q 3)
  let x3 := tail0 (Q 3)
  let v4 := tail3 (Q 4)
  let w4 := tail2 (Q 4)
  let z4 := tail1 (Q 4)
  let x4 := tail0 (Q 4)
  have hc2 := h 2 (by decide)
  change Accept (leftFrame (tableFrame 2) 0 8 16)
    (Q 2++[8,8]) (Q 3++[16,16]) at hc2
  have hn : n≤18 := hc2.1 n (by simp [hrow])
  have hp : bounded P := by
    intro x hx
    exact hc2.1 x (by simp [hrow,hx])
  have ha : a≤1 := exit_bound P (tableFrame 2).lowIn (by decide) hp
  have hc : (n+a)/10≤1 := by omega
  have hcarry9 : (9+(n+a)/10)/10=(n+a)/10 := by omega
  have hcarry14 : (14+(n+a)/10)/10=1 := by omega
  have htail :
      prefix5 (Q 2)=P ∧ tail4 (Q 2)=n ∧ tail3 (Q 2)=9 ∧
      tail2 (Q 2)=14 ∧ tail1 (Q 2)=4 ∧ tail0 (Q 2)=17 := by
    rw [hrow]
    simp [prefix5,prefix4,tail4,tail3,prefix3,tail0,tail1,tail2,
      List.getLastD_eq_getLast?,List.dropLast_append_cons]
  have hf2 := returning_four_tail 0 Q h hw 2 (by decide)
  change FourTailStep true false 8 (tail4 (Q 2)) (tail3 (Q 2))
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2))
    (exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn) v3 w3 z3 x3 at hf2
  rw [htail.1,htail.2.1,htail.2.2.1,htail.2.2.2.1,
    htail.2.2.2.2.1,htail.2.2.2.2.2] at hf2
  dsimp only [FourTailStep] at hf2
  rcases hf2 with ⟨_,_,hv3B,ht2,hv3⟩
  change v3=(9+(n+a)/10)%10+(n+1)%10 at hv3
  dsimp only [ThreeTailStep] at ht2
  rcases ht2 with ⟨_,_,_,hp2,hw3⟩
  change w3=(14+(9+(n+a)/10)/10)%10+0 at hw3
  rw [hcarry9] at hw3
  have hm14 : (14+(n+a)/10)%10=4+(n+a)/10 := by omega
  rw [hm14] at hw3
  have hw3form : w3=4+(n+a)/10 := by simpa only [Nat.add_zero] using hw3
  have hw3lo : 4≤w3 := by omega
  have hw3hi : w3≤5 := by omega
  dsimp only [TwoTailStep] at hp2
  rcases hp2 with ⟨_,_,_,_,_,_,_,_,hx3,hz3⟩
  have hx3' := hx3 rfl
  change x3=(17+(4+(14+(9+(n+a)/10)/10)/10)/10)%10+5 at hx3'
  change z3=(4+(14+(9+(n+a)/10)/10)/10)%10+4 at hz3
  rw [hcarry9,hcarry14] at hx3' hz3
  change x3=12 at hx3'
  change z3=9 at hz3
  have hpref3 := prefix4_exit (Q 3) hw3width (tableFrame 3).lowIn
  have hf3 := returning_four_tail 0 Q h hw 3 (by decide)
  change FourTailStep false false 16 (tail4 (Q 3)) v3 w3 z3 x3
    (exitCarry (prefix5 (Q 3)) (tableFrame 3).lowIn) v4 w4 z4 x4 at hf3
  rw [hz3,hx3'] at hf3
  dsimp only [FourTailStep] at hf3
  rw [←hpref3] at hf3
  rcases hf3 with ⟨_,_,_,ht3,hv4⟩
  change v4=(v3+b)%10+(v3+(w3+1)/10)%10 at hv4
  have hhigh3 : (w3+1)/10=0 := by omega
  rw [hhigh3,Nat.add_zero] at hv4
  dsimp only [ThreeTailStep] at ht3
  rcases ht3 with ⟨_,hb,_,hp3,hw4⟩
  change w4=(w3+(v3+b)/10)%10+(w3+1)%10 at hw4
  have hk3 : (v3+b)/10≤1 := by omega
  have hreset3 : (w3+(v3+b)/10)/10=0 := by omega
  have hmlo : (w3+(v3+b)/10)%10=w3+(v3+b)/10 := by omega
  have hmhi : (w3+1)%10=w3+1 := by omega
  rw [hmlo,hmhi] at hw4
  have hw4sum : w4=2*w3+(v3+b)/10+1 := by omega
  dsimp only [TwoTailStep] at hp3
  rcases hp3 with ⟨_,_,_,_,_,_,_,_,hx4,hz4⟩
  have hx4' := hx4 rfl
  change x4=(12+(9+(w3+(v3+b)/10)/10)/10)%10+3 at hx4'
  change z4=(9+(w3+(v3+b)/10)/10)%10+0 at hz4
  rw [hreset3] at hx4' hz4
  change x4=5 at hx4'
  change z4=9 at hz4
  have h9 (hv : v4=18) (hw49 : w4=9) : False :=
    returning_phase4_eighteen_nine_rejected Q h hw hv hw49 hz4 hx4'
  have h10 (he : w4=10) : v4=18 :=
    (returning_phase4_inward_domain Q h hw hz4 hx4'
      (by change 10≤w4; omega) (by change w4≤12; omega)).1 he
  have h11 (he : w4=11) : v4=7 ∨ v4=16 :=
    (returning_phase4_inward_domain Q h hw hz4 hx4'
      (by change 10≤w4; omega) (by change w4≤12; omega)).2.1 he
  have h12 (he : w4=12) : v4≠9 :=
    ((returning_phase4_inward_domain Q h hw hz4 hx4'
      (by change 10≤w4; omega) (by change w4≤12; omega)).2.2 he).2.2
  exact ⟨common_phase4_arithmetic n a b v3 w3 v4 w4
    hn ha hb hv3 hw3form hv4 hw4sum h9 h10 h11 h12,hz4,hx4'⟩

#print axioms returning_phase2_common_phase4
end UniformCapLeftTailDynamics
