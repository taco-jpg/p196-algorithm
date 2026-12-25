import P196.UniformCapLeftTailDynamics.RootEightPhaseNineTwoCellSource
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveSeventeenExclusion

/-! The remaining B12 two-four trace pulls back through the complete
actual phase9 word. Original R,A,T,B and both full phase8/9 rows remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix PhaseTenNineElevenSource PhaseNineTwoCellSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- No new returning word is selected: D is exactly the original Q9
after its first two cells, and its whole aligned image is A++[z,14]. -/
theorem returning_phase10_twelve_one_phase9_source
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    PhaseTenTwelveOneTwoFourTrace Q V B ∧
      bounded (Q 8) ∧ bounded (Q 9) ∧
      phase8Prefix (Q 8) 8=Q 9++[16] ∧
      Q 10=N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1 ∧
      exitCarry (Q 9) 1=1 ∧ exitCarry (Q 9).reverse 1=1 ∧
      ∃ r s A T D, bounded A ∧ A≠[] ∧ R=r::s::A ∧
        bounded T ∧ T≠[] ∧ exitCarry T 1=1 ∧
        exitCarry T.reverse 1=1 ∧ T=residualImage A s z ∧
        Q 11=(9::11::T)++[10] ∧
        Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
        HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
          (exitCarry (Q 13).tail.tail.tail.reverse 0)
          ((Q 14).tail.tail.headD 0)
          (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) ∧
        bounded D ∧ D≠[] ∧ D=(Q 9).tail.tail ∧
        PhaseNineThreeSourceFronts (Q 9) (A++[z,14]) D r s := by
  obtain ⟨hold,r,s,A,T,hA,hAne,hRword,hfront,hT,hTne,
      hTf,hTr,hTimage,h11,h12,hstates⟩ :=
    returning_phase10_twelve_one_two_four_source_fronts
      Q h R z hz hrow10 V B htrace
  obtain ⟨hQ8,hQ9,hmap8,hmap9,hQ9f,hQ9r⟩ :=
    returning_phase8_nine_complete_prefix Q h
  have himage :
      N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1=
        r::s::(A++[z,14]) := by
    simpa only [hRword,List.cons_append] using hmap9.symm.trans hrow10
  obtain ⟨D,hD,hDid,hDstates⟩ :=
    aligned_three_fronts_preimage (Q 9) (A++[z,14]) r s
      hQ9 hQ9f hQ9r himage hfront
  have hDne : D≠[] := by
    intro hnil
    rcases hDstates with ⟨_,_,_,_,_,heq⟩|
      ⟨_,_,_,_,_,heq⟩|⟨_,_,_,_,_,heq⟩ <;>
      simp [hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits] at heq
  exact ⟨hold,hQ8,hQ9,hmap8,hmap9,hQ9f,hQ9r,
    r,s,A,T,D,hA,hAne,hRword,hT,hTne,hTf,hTr,hTimage,h11,h12,hstates,
    hD,hDne,hDid,hDstates⟩

#print axioms returning_phase10_twelve_one_phase9_source
end UniformCapLeftTailDynamics
