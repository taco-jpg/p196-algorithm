import Lean
import P196.Actual196FourteenSevenEightReturn
import P196.Agent104P620Witness.ActualPrefix

/-! SOURCE_ONLY_UNCOMPILED. Attach the fifth coordinate to the SAME last two
accepted nongrowing steps of the 14781518 return. No inverse search is used.
The original TenEighteen and 1478 histories are retained by public refiners. -/
namespace P196.Actual196NongrowthAdjacency.FourteenSevenEightReturnFifths
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FiveFamilyFinalF
open Actual196ThreeFourNineEightReturn
open Actual196FourteenSevenEightReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem extend_four
    (q : Nat → Nat) (a b c u : Nat)
    (word : wordPrefix q 4=[a,b,c,u]) :
    wordPrefix q 5=[a,b,c,u,q 4] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  change q 3=u at h3
  change [q 0,q 1,q 2,q 3,q 4]=[a,b,c,u,q 4]
  rw [h0,h1,h2,h3]

def TerminalFifthCases (X b c : Nat) : Prop :=
  (X=11 ∧ b=1 ∧ c=0) ∨ (X=14 ∧ b=0 ∧ c=0)

private def TraceTest (X b c : Nat) : Prop :=
  let e := forwardPrefix [2,14,11,17,X] b
  let d := forwardPrefix e c
  e.take 4=[5,9,4,16] ∧ d=[10,18,9,12,9]

private theorem trace_sole :
    ∀ (X : Fin 19) (b c : Fin 2), TraceTest X.val b.val c.val →
      TerminalFifthCases X.val b.val c.val := by
  unfold TraceTest TerminalFifthCases
  decide

def TenEighteenFifthHistory
    (t L u : Nat) (d : Nat → Nat) : Prop :=
  u=1 ∧ 8≤L ∧
  ∃ e K, SameNongrowingFourStep t L d e K
      [10,18,9,12] [5,9,4,16] ∧
  ∃ f H, SameNongrowingFourStep (t-1) K e f H
      [5,9,4,16] [2,14,11,17] ∧
    TerminalFifthCases (columnSum f H 4)
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5))

theorem ten_eighteen_fifths_forgets
    (t L u : Nat) (d : Nat → Nat)
    (history : TenEighteenFifthHistory t L u d) :
    TenEighteenToFourteenHistory t L 1 u 1 d := by
  obtain ⟨rfl,wide,e,K,first,f,H,second,_alternatives⟩ := history
  exact ⟨rfl,rfl,wide,e,K,first,f,H,second⟩

theorem refine_supplied_ten_eighteen_fifths
    (t L u : Nat) (d : Nat → Nat)
    (word : wordPrefix (columnSum d L) 5=[10,18,9*u,12,9])
    (parent : TenEighteenToFourteenHistory t L 1 u 1 d) :
    TenEighteenToFourteenHistory t L 1 u 1 d ∧
      TenEighteenFifthHistory t L u d := by
  have original := parent
  obtain ⟨hu,_hv,wide,e,K,first,f,H,second⟩ := parent
  have first' : SameNongrowingFourStep t L d e K
      [10,18,9,12] [5,9,4,16] := by
    simpa only [hu] using first
  have second' : SameNongrowingFourStep (t-1) K e f H
      [5,9,4,16] [2,14,11,17] := by
    simpa only [hu] using second
  have firstKeep := first'
  have secondKeep := second'
  obtain ⟨eCan,eJoin,_eWidth,eMap,_eMode,_dFour,eFour,_eNo⟩ := first'
  obtain ⟨fCan,fJoin,_fWidth,fMap,_fMode,_eFour,fFour,_fNo⟩ := second'
  have eAd := canonical_admissible _ _ _ eCan
  have fAd := canonical_admissible _ _ _ fCan
  have eForward := (actual_forwardPrefix (columnSum e K) K 5 eAd (by omega)).trans
    (image_five (columnSum e K) K L d (by omega) eMap)
  have fForward := (actual_forwardPrefix (columnSum f H) H 5 fAd (by omega)).trans
    (image_five (columnSum f H) H K e (by omega) fMap)
  have eBit : DecimalDigits.carry (columnSum e K) (K-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K eAd.2.2.1
      (K-5) (by omega)
    omega
  have fBit : DecimalDigits.carry (columnSum f H) (H-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum f H) H fAd.2.2.1
      (H-5) (by omega)
    omega
  have fifthBound : columnSum f H 4<19 := by
    have bound := fAd.2.2.1 4 (by omega)
    omega
  have word' : wordPrefix (columnSum d L) 5=[10,18,9,12,9] := by
    simpa only [hu] using word
  have selected : TerminalFifthCases (columnSum f H 4)
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    apply trace_sole ⟨columnSum f H 4,fifthBound⟩
      ⟨DecimalDigits.carry (columnSum f H) (H-5),fBit⟩
      ⟨DecimalDigits.carry (columnSum e K) (K-5),eBit⟩
    unfold TraceTest
    dsimp only
    rw [← extend_four (columnSum f H) 2 14 11 17 fFour,fForward,eForward]
    change wordPrefix (columnSum e K) 4=[5,9,4,16] ∧
      wordPrefix (columnSum d L) 5=[10,18,9,12,9]
    exact ⟨eFour,word'⟩
  exact ⟨original,hu,wide,e,K,firstKeep,f,H,secondKeep,selected⟩

theorem ten_eighteen_fifths_terminal
    (t L u : Nat) (d : Nat → Nat)
    (history : TenEighteenFifthHistory t L u d) :
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧
      H=L ∧ 8≤H ∧
      wordPrefix (columnSum f H) 5 ∈
        [[2,14,11,17,11],[2,14,11,17,14]] := by
  obtain ⟨_hu,wide,e,K,first,f,H,second,alternatives⟩ := history
  have join1 := first.2.1
  have join2 := second.2.1
  have word := second.2.2.2.2.2.2.1
  have five := extend_four (columnSum f H) 2 14 11 17 word
  refine ⟨f,H,second.1,by omega,by omega,?_⟩
  rcases alternatives with ⟨hX,_hb,_hc⟩ | ⟨hX,_hb,_hc⟩
  · simp only [hX] at five
    simp [five]
  · simp only [hX] at five
    simp [five]

theorem refine_supplied_fourteen_seven_eight_return_fifths
    (t L : Nat) (d : Nat → Nat)
    (parent : FourteenSevenEightReturnHistory t L 1 18 d) :
    FourteenSevenEightReturnHistory t L 1 18 d ∧
    ∃ f H, Canonical (orbit 196 (t-12)) f H ∧ H+3=L ∧ 8≤H ∧
      wordPrefix (columnSum f H) 5 ∈
        [[2,14,11,17,11],[2,14,11,17,14]] := by
  have original := parent
  obtain ⟨_hd,_hL,_hc,_hp,_alternatives,_hc1,_hY18,
    e1,K1,step1,e2,K2,step2,
    e3,K3,_he3,join3,_room3,_width3,_map3,_mode3,_word3,_tail3,
    e4,K4,step4,e5,K5,step5,returned⟩ := parent
  have return5 : ThreeFourNineEightReturnHistory (t-5) K5 8 e5 := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using returned
  obtain ⟨_can5,_wide5,_low5,_high5,_word5,_fixed5,
    a1,A1,_can1,ajoin1,_room1,_width1,_map1,_mode1,_aword1,_atail1,
    a2,A2,astep2,a3,A3,astep3,a4,A4,astep4,
    a5,A5,_canA5,ajoin5,_roomA5,_widthA5,_mapA5,_modeA5,_tailA5,
    u,_uBit,aWord5,aHistory⟩ := return5
  have refined := (refine_supplied_ten_eighteen_fifths
    ((((((t-5)-1)-1)-1)-1)-1) A5 u a5 aWord5 aHistory).2
  obtain ⟨f,H,fCan,fJoin,fWide,fWord⟩ :=
    ten_eighteen_fifths_terminal ((((((t-5)-1)-1)-1)-1)-1) A5 u a5 refined
  have join1 := step1.2.1
  have join2 := step2.2.1
  have join4 := step4.2.1
  have join5 := step5.2.1
  have ajoin2 := astep2.2.1
  have ajoin3 := astep3.2.1
  have ajoin4 := astep4.2.1
  have time : ((((((((t-5)-1)-1)-1)-1)-1)-1)-1)=t-12 := by omega
  refine ⟨original,f,H,?_,by omega,fWide,fWord⟩
  simpa only [time] using fCan

theorem actual_fourteen_seven_eight_fifteen_eighteen_terminal_fifths
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[14,7,8,15,18]) :
    ∃ f H, Canonical (orbit 196 (t-12)) f H ∧ H+3=L ∧ 8≤H ∧
      wordPrefix (columnSum f H) 5 ∈
        [[2,14,11,17,11],[2,14,11,17,14]] := by
  have parent := actual_fourteen_seven_eight_return_history
    t L 1 18 d hL (by decide) can word (Or.inr ⟨rfl,rfl⟩)
  exact (refine_supplied_fourteen_seven_eight_return_fifths t L d parent).2

#print axioms ten_eighteen_fifths_forgets
#print axioms refine_supplied_ten_eighteen_fifths
#print axioms ten_eighteen_fifths_terminal
#print axioms refine_supplied_fourteen_seven_eight_return_fifths
#print axioms actual_fourteen_seven_eight_fifteen_eighteen_terminal_fifths
end P196.Actual196NongrowthAdjacency.FourteenSevenEightReturnFifths
