import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenEarlier
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSameJ
import Lean.PrivateName

/-! The surviving K7 head7 arm has one literal phase50--53 suffix chain.
The two generic source classifications are reused on the same J.
Both complete maps, all bounds and all earlier physical predicates remain.
This source is pending independent review and native verification. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortySixFiftyComplete PhaseFiftyHeadExclusion
open PhaseFiftyOneFiftyThreeComplete PhaseFortyNineFiftyTwoHeadRows
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenFiveExclusion PhaseFortyThreeSevenSevenEarlier
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_seven_seven_fifteen_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeLater
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeLater.phase50_fifteen_sixteen_factor))

namespace PhaseFortyThreeSevenSevenSameJ

/-- Every carry is an outlet of the displayed actual word.
The two complete equations precede their shortened residual equations. -/
abbrev SevenSevenSameJTrace (Q : Nat → List Nat) : Prop :=
  ∃ (z : Nat) (R X J Y S : List Nat),
    Q 49=7::z::R ∧ Q 50=15::X ∧ Q 51=7::J ∧
    Q 52=15::Y ∧ Q 53=9::S ∧
    bounded R ∧ R≠[] ∧ bounded X ∧ bounded J ∧ J≠[] ∧
    bounded Y ∧ Y≠[] ∧ bounded S ∧ S≠[] ∧ 4≤z ∧
    exitCarry J 0=1 ∧ exitCarry J.reverse 1=1 ∧
    exitCarry S.reverse 1=0 ∧ exitCarry (z::R).reverse 0=0 ∧
    X=N152CarrySeparation.NeutralRunInverse.aligned (z::R) 0 0 ∧
    Y=N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
    phase50Prefix (15::X)=(7::J)++[16] ∧
    phase52Prefix (15::Y)=(9::S)++[10] ∧
    phase50SevenResidual X 15=J++[16] ∧
    phase52FifteenResidual Y=S++[10] ∧
    FifteenNineSourceRows (J.headD 0) (exitCarry J.tail.reverse 1)
      (Y.headD 0) (S.headD 0) (exitCarry Y.tail.reverse 1) ∧
    SevenTailSourceRows z (exitCarry R.reverse 0) (X.headD 0)
      (J.headD 0) (exitCarry J.tail.reverse 1) ∧
    (S.headD 0=9 → exitCarry S.tail.reverse 1=0)

/-- A generic join of the existing uniform records. The second-cell
bound and length refer to the literal Q49 tail. No K3 physical premise
is used by either reused raw source theorem. -/
theorem head_seven_same_j_sources
    (Q : Nat → List Nat)
    (h4952 : FortyNineFiftyTwoTrace Q)
    (h5153 : FiftyOneFiftyThreeTrace Q)
    (h7 : (Q 49).headD 0=7)
    (hSecond : 4≤(Q 49).tail.headD 0)
    (hLength : 2≤(Q 49).tail.length) :
    FortyNineFiftyTwoTrace Q ∧ FiftyOneFiftyThreeTrace Q ∧
      SevenSevenSameJTrace Q := by
  have hkeep49 := h4952
  have hkeep51 := h5153
  have hHeads :
      exitCarry (Q 49).tail.reverse 0=0 ∧
      (Q 50).headD 0=15 ∧ (Q 51).headD 0=7 ∧
      exitCarry (Q 51).tail.reverse 1=1 ∧ (Q 52).headD 0=15 := by
    rcases h4952.2 with h0 | h2 | h5 | h7row
    · have hbad := h0.1
      omega
    · have hbad := h2.1
      omega
    · have hbad := h5.1
      omega
    · exact h7row.2
  obtain ⟨h49,h50,h51,h49f,h49r,h50def,h50map,
    a,T,b,X,c,J,h49form,h50form,h51form,
    hT,hX,hJ,hXdef,hquot,hb,hc,hq,hu⟩ := h4952.1
  obtain ⟨hEdges,h51bound,h52,h53,h51f,h51r,h52def,h52map,
    h53map,h53r,h51rows,S,h53word,hS,hSne,hSr,h54word⟩ := h5153
  have ha : a=7 := by
    simpa only [h49form,List.headD_cons] using h7
  have hb15 : b=15 := by
    simpa only [h50form,List.headD_cons] using hHeads.2.1
  have hc7 : c=7 := by
    simpa only [h51form,List.headD_cons] using hHeads.2.2.1
  have h49base : Q 49=7::T := by
    simpa only [ha] using h49form
  have hT4 : 4≤T.headD 0 := by
    simpa only [h49base,List.tail_cons] using hSecond
  have hTlen : 2≤T.length := by
    simpa only [h49base,List.tail_cons] using hLength
  have hTne : T≠[] := by
    intro hn
    have hh := hTlen
    simp only [hn,List.length_nil] at hh
    omega
  obtain ⟨z,R,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hz4 : 4≤z := by
    simpa only [hTword,List.headD_cons] using hT4
  have hR : bounded R := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem z hx
  have hRne : R≠[] := by
    intro hn
    have hh := hTlen
    simp only [hTword,hn,List.length_cons,List.length_nil] at hh
    omega
  have h49word : Q 49=7::z::R := by
    simpa only [hTword] using h49base
  have h50word : Q 50=15::X := by
    simpa only [hb15] using h50form
  have h51word : Q 51=7::J := by
    simpa only [hc7] using h51form
  have hXword :
      X=N152CarrySeparation.NeutralRunInverse.aligned (z::R) 0 0 := by
    simpa only [ha,hTword,Nat.reduceAdd,Nat.reduceDiv] using hXdef
  have hzr : exitCarry (z::R).reverse 0=0 := by
    simpa only [h49word,List.tail_cons] using hHeads.1
  have hJf : exitCarry J 0=1 := by
    simpa only [h51word,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h51f
  have hJr : exitCarry J.reverse 1=1 := by
    simpa only [h51word,List.tail_cons] using hHeads.2.2.2.1
  have hfull50 : phase50Prefix (15::X)=(7::J)++[16] := by
    simpa only [h50word,h51word] using h50map
  have hfactor : phase50Prefix (15::X)=7::phase50SevenResidual X 15 := by
    simpa only [Nat.add_zero] using
      (ffba_seven_seven_fifteen_factor 0 X (by decide) hX)
  have hres50 : phase50SevenResidual X 15=J++[16] := by
    have hh : 7::phase50SevenResidual X 15=7::(J++[16]) := by
      simpa only [List.cons_append] using hfactor.symm.trans hfull50
    exact (List.cons.inj hh).2
  let Y := N152CarrySeparation.NeutralRunInverse.aligned J 0 1
  have h52word : Q 52=15::Y := by
    have hm :
        Q 52=N152CarrySeparation.NeutralRunInverse.aligned (7::J) 0 1 := by
      simpa only [h51word] using h52def
    have hh := hm.trans (aligned_cons 7 J 0 1)
    simpa only [Y,hJr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using hh
  have hY : bounded Y := by
    intro x hx
    apply h52 x
    rw [h52word]
    exact List.mem_cons_of_mem 15 hx
  have hfull52 : phase52Prefix (15::Y)=(9::S)++[10] := by
    simpa only [h52word,h53word] using h52map
  have hnew52 := phase52_fifteen_nine_sources J Y S hJ hY hS hJr rfl hfull52 hSr
  obtain ⟨hJne,hYne,hSne2,hres52,hrows52,hS9⟩ := hnew52
  have hrows50 := phase50_seven_suffix_rows z R X J Y S
    hR hX hJne hz4 hzr hXword hres50 hrows52
  have hnew : SevenSevenSameJTrace Q := by
    exact ⟨z,R,X,J,Y,S,h49word,h50word,h51word,h52word,h53word,
      hR,hRne,hX,hJ,hJne,hY,hYne,hS,hSne,hz4,hJf,hJr,hSr,hzr,
      hXword,rfl,hfull50,hfull52,hres50,hres52,hrows52,hrows50,hS9⟩
  exact ⟨hkeep49,hkeep51,hnew⟩

/-- The earlier actual producer supplies the second-cell lower bound and
the nonempty following suffix. Both whole producers are retained. -/
theorem seven_seven_same_j_sources
    (Q : Nat → List Nat)
    (hCont : SevenContinuationTrace Q)
    (hEarlier : SevenSevenEarlierTrace Q) :
    SevenContinuationTrace Q ∧ SevenSevenEarlierTrace Q ∧
      SevenSevenSameJTrace Q := by
  have hkeepCont := hCont
  have hkeepEarlier := hEarlier
  obtain ⟨hHead12,hSix,hRows,h50,h47,h5153,h4952,hActual⟩ := hCont
  obtain ⟨L,M,W,N,Z,Y,H,h43,h44,h45,h46,h47word,h48,h49,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZlen,hYlen,hHlen,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    h44map,h46map,h48map,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  have h7 : (Q 49).headD 0=7 := by
    simp only [h49,List.headD_cons]
  have hSecond : 4≤(Q 49).tail.headD 0 := by
    simpa only [h49,List.tail_cons] using hH4
  have hLength : 2≤(Q 49).tail.length := by
    simpa only [h49,List.tail_cons] using hHlen
  have hnew := head_seven_same_j_sources Q h4952 h5153 h7 hSecond hLength
  exact ⟨hkeepCont,hkeepEarlier,hnew.2.2⟩

theorem returning_phase43_seven_seven_same_j
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    (((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q := by
  have hkeep := returning_phase43_seven_seven_earlier Q h hsix hp hk7
  have hnew := seven_seven_same_j_sources Q hkeep.1.1.1 hkeep.2
  exact ⟨hkeep,hnew.2.2⟩

theorem returning_phase12_two_second9_seven_seven_same_j
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    (((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_seven_earlier Q h P hrow12 h9 hk7
  have hnew := seven_seven_same_j_sources Q hkeep.1.1.2.1 hkeep.2
  exact ⟨hkeep,hnew.2.2⟩

#print axioms head_seven_same_j_sources
#print axioms seven_seven_same_j_sources
#print axioms returning_phase43_seven_seven_same_j
#print axioms returning_phase12_two_second9_seven_seven_same_j
end PhaseFortyThreeSevenSevenSameJ
end UniformCapLeftTailDynamics
