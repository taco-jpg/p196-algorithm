import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyNineTenSixSevenTenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyFortyFourThirteenWordPropagation

/-! The complete positive-thirteen actual continuation through Q45.
The preceding physical parent is retained verbatim. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseThirtyThirtySixTenSixWordPropagationActual
open PhaseThirtyThirtyEightTenSixCarryCoupling
open PhaseThirtyThirtyEightTenSixCarryCouplingActual
open PhaseThirtyThirtyEightTenSixPositiveCarry
open PhaseThirtyThirtyNineTenSixSevenTenActual
open PhaseFortyFortyFourThirteenWordPropagation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyThirtyNineTenSixPositiveLateActual

macro "positive_thirteen_four_before_terminal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightTenSixPositiveCarry
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyEightTenSixPositiveCarry.four_before_terminal))

abbrev PositiveSevenTenTrace (Q : Nat → List Nat) (R : List Nat) : Prop :=
    TenSixPositiveCarryTrace Q R ∧
    ∃ u B M C c D P,
      bounded B ∧ 2≤u ∧ u≤5 ∧ Q 35=7::5::2::11::16::7::u::B ∧
      M=aligned (u::B) 0 1 ∧ bounded M ∧ bounded C ∧
      C≠[] ∧ C.headD 0≠9 ∧ Q 37=8::6::6::8::7::10::C ∧
      C++[4]=paddedScan M 1 0 (5+exitCarry M.reverse 0) 2 ∧
      c=exitCarry C.reverse 0 ∧ c≤1 ∧ D=aligned C 1 0 ∧ bounded D ∧
      P=paddedScan D 0 0 (c+exitCarry D.reverse 0) 8 ∧ bounded P ∧
      Q 38=(12::12::16::15::c::D)++[8] ∧
      Q 39=11::6::10::13::(6+c)::P ∧
      exitCarry ((6+c)::P).reverse 1=0 ∧
      Q 40=2::14::1::7::aligned ((6+c)::P) 1 1

theorem ten_six_forward_complete_head
    (Q : Nat → List Nat) (R : List Nat) (hWords : TenSixForwardWords Q R) :
    Head12CompleteTrace Q := by
  rcases hWords with
    ⟨r,M,Z,d,a,N,V,g,L,T,t,U,E,hrdef,hr,hR,hMdef,hM,h30,
      hZdef,hZ,h31,hddef,hd,hadef,ha,hNdef,hN,h32,hV,h33,hVscan,
      hgdef,hg,hLdef,hL,h34,hT,h35,hTscan,htdef,ht,hUdef,hU,h36,
      hE,h37,hEscan,hHead,hFour⟩
  exact hHead

theorem returning_ten_six_positive_late_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (h29 : Q 29=10::6::5::4::5::6::6::12::R) :
    PositiveSevenTenTrace Q R ∧ Head12CompleteTrace Q ∧
    ∃ c P J b M F F1 G K k L A,
      c≤1 ∧ bounded P ∧ Q 39=11::6::10::13::(6+c)::P ∧
      J=aligned ((6+c)::P) 1 1 ∧ bounded J ∧
      b=exitCarry P.reverse 1 ∧ b≤1 ∧ M=aligned P 0 1 ∧ bounded M ∧
      J=(13+2*c+b)::M ∧ exitCarry J.reverse 1=1 ∧
      Q 40=2::14::1::7::J ∧ Q 41=10::7::6::8::F ∧ bounded F ∧
      F++[10]=paddedScan J 0 1 8 4 ∧
      F=(11+2*c+b)::F1 ∧ bounded F1 ∧
      F1++[10]=paddedScan M 1 1
        ((13+2*c+b+exitCarry M.reverse 1)%10) 4 ∧
      exitCarry F.reverse 1=1 ∧
      G=aligned F 0 1 ∧ bounded G ∧ Q 42=1::15::12::17::G ∧
      bounded K ∧ Q 43=6::7::9::11::K ∧
      K++[4]=paddedScan G 1 0 (7+exitCarry G.reverse 0) 2 ∧
      k=exitCarry K.reverse 0 ∧ k≤1 ∧ L=aligned K 1 0 ∧ bounded L ∧
      Q 44=12::15::9::(2+k)::L ∧ bounded A ∧
      Q 45=8::9::5::(12+k)::A ∧
      A++[16]=paddedScan L 0 0 (2+k+exitCarry L.reverse 0) 8 := by
  have hParent : PositiveSevenTenTrace Q R :=
    returning_ten_six_positive_seven_ten_complete Q h R h29
  have hSaved := hParent
  have hHead : Head12CompleteTrace Q :=
    ten_six_forward_complete_head Q R hParent.1.1.1.2.2.2
  rcases hParent.2 with
    ⟨u,B,M0,C,c,D,P,hB,hu0,hu1,h35,hM0def,hM0,hC,hCne,hCnine,h37,
      hCmap,hcdef,hc,hDdef,hD,hPdef,hP,h38,h39,hSr,h40old⟩
  let J := aligned ((6+c)::P) 1 1
  have h40 : Q 40=2::14::1::7::J := h40old
  have hForty := hHead.2.2.2.1
  have hb40 : bounded (Q 40) := hForty.1
  have hb41 : bounded (Q 41) := hForty.2.1
  have hJ : bounded J := by
    intro x hx
    apply hb40 x
    rw [h40]
    simp [hx]
  obtain ⟨b,M,hbdef,hb,hMdef,hM,hJshape,hJr⟩ :=
    positive_thirteen_aligned_suffix P J c hP hJ hc rfl
  have h41map : Q 41++[10]=10::7::6::8::paddedScan J 0 1 8 4 := by
    simpa only [h40,phase40_thirteen_scan_prefix J hJr] using hForty.2.2.1.symm
  obtain ⟨F,h41,hFmap⟩ := positive_thirteen_four_before_terminal
    (Q 41) (paddedScan J 0 1 8 4) 10 7 6 8 10 (by decide) h41map
  have hF : bounded F := by
    intro x hx
    apply hb41 x
    rw [h41]
    simp [hx]
  have hFcut : F++[10]=paddedScan ((13+2*c+b)::M) 0 1 8 4 := by
    simpa only [hJshape] using hFmap
  obtain ⟨F1,hFshape,hF1,hF1map,hFr⟩ :=
    phase40_thirteen_image_reverse_one M F c b hF hc hb hFcut
  have hLate := hHead.2.2.2.2.1
  obtain ⟨hEdges,U0,hb42,hb43,hb44,hb45,h41f,h42aligned,hmap42,
    h43f,h43r,h44aligned,hmap44,h45map,h45old,hU0,hU0ne,hU0r,
    h45r,h46old⟩ := hLate
  let G := aligned F 0 1
  have h42 : Q 42=1::15::12::17::G := by
    simpa only [h41,phase42_thirteen_aligned_prefix F hFr,G] using h42aligned
  have hG : bounded G := by
    intro x hx
    apply hb42 x
    rw [h42]
    simp [hx]
  have h43map : Q 43++[4]=6::7::9::11::
      paddedScan G 1 0 (7+exitCarry G.reverse 0) 2 := by
    simpa only [h42,phase42_thirteen_scan_prefix G hG] using hmap42.symm
  obtain ⟨K,h43,hKmap⟩ := positive_thirteen_four_before_terminal (Q 43)
    (paddedScan G 1 0 (7+exitCarry G.reverse 0) 2) 6 7 9 11 4 (by decide) h43map
  have hK : bounded K := by
    intro x hx
    apply hb43 x
    rw [h43]
    simp [hx]
  let k := exitCarry K.reverse 0
  have hk : k≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  let L := aligned K 1 0
  have h44 : Q 44=12::15::9::(2+k)::L := by
    simpa only [h43,phase44_thirteen_aligned_prefix K hK,k,L] using h44aligned
  have hL : bounded L := by
    intro x hx
    apply hb44 x
    rw [h44]
    simp [hx]
  have h45cut : Q 45++[16]=8::9::5::(12+k)::
      paddedScan L 0 0 (2+k+exitCarry L.reverse 0) 8 := by
    simpa only [h44,phase44_thirteen_scan_prefix L k hL hk] using hmap44.symm
  obtain ⟨A,h45,hAmap⟩ := positive_thirteen_four_before_terminal (Q 45)
    (paddedScan L 0 0 (2+k+exitCarry L.reverse 0) 8) 8 9 5 (12+k) 16
    (by omega) h45cut
  have hA : bounded A := by
    intro x hx
    apply hb45 x
    rw [h45]
    simp [hx]
  exact ⟨hSaved,hHead,c,P,J,b,M,F,F1,G,K,k,L,A,hc,hP,h39,rfl,hJ,
    hbdef,hb,hMdef,hM,hJshape,hJr,h40,h41,hF,hFmap,hFshape,hF1,hF1map,hFr,
    rfl,hG,h42,hK,h43,hKmap,rfl,hk,rfl,hL,h44,hA,h45,hAmap⟩

#print axioms ten_six_forward_complete_head
#print axioms returning_ten_six_positive_late_words
end PhaseThirtyThirtyNineTenSixPositiveLateActual
end UniformCapLeftTailDynamics
