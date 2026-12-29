import P196.Actual196TwoFourteenOuterDescent

/-! Exact surviving p=0 interface, extracted from the same seven-row frame. -/
namespace Actual196TwoFourteenOuterDescent

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterAncestry
open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def PZeroActualSource
    (t L J7 z r a b c n7 : Nat) (e7 : Nat → Nat) : Prop :=
  Canonical (orbit 196 (t-7)) e7 J7 ∧ J7+3 = L ∧ 5 ≤ J7 ∧
    z < 2 ∧ r < 2 ∧ FiveTwelveGrowingPorts (columnSum e7 J7) J7 a b c n7 ∧
    DecimalDigits.carry (columnSum e7 J7) 4 = c ∧
    wordPrefix (columnSum e7 J7) 4 = [12,7+9*a,4+2*z+9*b,2+3*z+2*r+9*c]

theorem seven_step_pzero_actual_source
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpzero : p = 0) : PZeroActualSource t L J7 z r a b c n7 e7 := by
  obtain ⟨_hp,_hL,hs1,hs2,hs3,hs4,hs5,hs6,hs7⟩ := history
  obtain ⟨_step1,hJ1,_pref1,_ports1⟩ := hs1
  obtain ⟨_step2,hJ2,_bound2,_ports2,_pref2,_center2⟩ := hs2
  obtain ⟨_step3,hJ3,_bound3,_pref3,_ports3⟩ := hs3
  obtain ⟨_step4,hJ4,_bound4,ports4,_carry4,_pref4,_small46,_small47,_small4⟩ := hs4
  obtain ⟨_step5,hJ5,_bound5,_pref5,_ports5⟩ := hs5
  obtain ⟨_step6,hJ6,_bound6,_pref6,_ports6⟩ := hs6
  obtain ⟨step7,hJ7,bound7,ports7,cases7⟩ := hs7
  have he7 : Canonical (orbit 196 (t-7)) e7 J7 := by
    simpa only [Nat.sub_sub] using step7.1
  have hsource : wordPrefix (columnSum e7 J7) 4 =
      [12,7+9*a,4+2*z+9*b,2+3*z+2*r+9*c] ∧
      DecimalDigits.carry (columnSum e7 J7) 4 = c := by
    rcases cases7 with h | h | h | h
    · exact h.2
    · have hpone := h.1
      omega
    · have hpone := h.1
      omega
    · have hpone := h.1
      omega
  exact ⟨he7,by omega,bound7,ports4.2.1,ports4.2.2.1,ports7,hsource.2,hsource.1⟩

theorem seven_step_pzero_preserves_frame
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpzero : p = 0) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
      PZeroActualSource t L J7 z r a b c n7 e7 := by
  exact ⟨history,seven_step_pzero_actual_source t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history hpzero⟩

#print axioms seven_step_pzero_actual_source
#print axioms seven_step_pzero_preserves_frame

end Actual196TwoFourteenOuterDescent
