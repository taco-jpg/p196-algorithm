import P196.UniformCapLeftTailDynamics.RootEightPhaseTenNineElevenSource
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneTwoFour

/-! The same B12 two-four trace determines the full phase10 predecessor.
The original phase11 remainder retains both actual inlet1 exits. The
empty residual source is excluded by its exact phase13 third coefficient. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseTenNineElevenSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Retain the existing witness and all its earlier/later constraints.
The new source tail A belongs to the original R; T is the same phase11
remainder, including its full z-dependent final cell. -/
theorem returning_phase10_twelve_one_two_four_source
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    PhaseTenTwelveOneTwoFourTrace Q V B ∧
      ∃ r s A T, bounded A ∧ A≠[] ∧ R=r::s::A ∧
        (r=3 ∨ r=12) ∧ (s=8 ∨ s=17) ∧
        bounded T ∧ T≠[] ∧ exitCarry T 1=1 ∧
        exitCarry T.reverse 1=1 ∧ T=residualImage A s z ∧
        Q 11=(9::11::T)++[10] ∧
        Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
        HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
          (exitCarry (Q 13).tail.tail.tail.reverse 0)
          ((Q 14).tail.tail.headD 0)
          (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) := by
  have hold := htrace
  rcases htrace with
    ⟨_,_,_,_,_,_,_,_,_,T,hT,hTne,hTr,h11,h12,hstates⟩
  obtain ⟨hR,h11actual,_,hSf,_,_,_,h13actual,_⟩ :=
    returning_phase10_two_sided_prefix Q h R z hz hrow10
  have hword : phase10Prefix R z=9::11::T :=
    List.append_cancel_right (h11actual.symm.trans h11)
  have hTf : exitCarry T 1=1 := by
    simpa only [hword,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf
  obtain ⟨r,s,A,hA,hRword,hr,hs,hTimage,hboundary⟩ :=
    phase10_nine_eleven_source R T z hz hR hword
  have hAne : A≠[] := by
    intro hnil
    have hT13 : T=[13] := hboundary hnil
    have hthird12 : (Q 13).tail.tail.headD 0=12 := by
      simp [h13actual,hword,hT13,
        N152CarrySeparation.NeutralRunInverse.aligned,
        phase12Prefix,digits,exitCarry]
    rcases hstates with ⟨hx,_,_,_,_⟩|⟨hx,_,_,_,_⟩|
      ⟨hx,_,_,_,_⟩|⟨hx,_,_,_,_⟩ <;> omega
  exact ⟨hold,r,s,A,T,hA,hAne,hRword,hr,hs,hT,hTne,
    hTf,hTr,hTimage,h11,h12,hstates⟩

#print axioms returning_phase10_twelve_one_two_four_source
end UniformCapLeftTailDynamics
