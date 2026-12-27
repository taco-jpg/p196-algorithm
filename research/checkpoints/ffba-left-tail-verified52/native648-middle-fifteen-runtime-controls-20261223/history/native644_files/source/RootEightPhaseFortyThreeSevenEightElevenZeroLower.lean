import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenZeroFollowing

/-! The same earlier phase48 map gives the complementary lower bound
on the r11/c0 inner source. Its exact next cut retains terminal4 and
the genuine d/10 forward inlet. This source is uncompiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenZeroLower

def eightElevenPhase48Tail (d : Nat) (E : List Nat) : List Nat :=
  List.zipWith (·+·) (digits E (d/10)++[2+exitCarry E (d/10)])
    (((d+exitCarry E.reverse 0)%10)::(digits E.reverse 0).reverse)

private theorem three_reverse_arithmetic (e : Nat) (he : e≤1) :
    (3+e)/10=0 ∧ (3+e)%10=3+e := by
  constructor <;> omega

private theorem eleven_source_rows (d e : Nat) (hd : d≤18) (he : e≤1)
    (h : d%10+3+(d+e)/10=11) :
    (d=8 ∨ d=17) ∧ 7≤(d+e)%10 := by
  have hset : d=8 ∨ d=17 := by
    have hdRows :
        d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨
        d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 := by omega
    rcases hdRows with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨hset,?_⟩
  rcases hset with rfl | rfl <;> omega

private theorem padded_lower (x p r : Nat) (hp : 7≤p) (hr : r=x+p) :
    7≤r := by omega

private theorem seven_following_source (t c b e a : Nat)
    (htlo : 7≤t) (hthi : t≤7) (hc : c≤1) (hb : b=2*t+1+c)
    (hrows : (b≤7 ∧ e=0 ∧ a=b+2) ∨
      (10≤b ∧ b≤16 ∧ e=1 ∧ a+7=b)) : t=7 ∧ a=8+c := by
  rcases hrows with ⟨hb7,he0,ha⟩ | ⟨hb10,hb16,he1,ha⟩
  all_goals constructor <;> omega

private theorem seven_to_late_lower (c a q g k v : Nat)
    (hc : c≤1) (hq : q≤1) (hk : k≤1)
    (ha : a=8+c) (har : (a+q)/10=0)
    (hg : g=(a+1)%10+(a+q)%10)
    (hv : v=g%10+1+(g+k)/10) : 9≤v := by
  have hac : a=8 ∨ a=9 := by omega
  rcases hac with rfl | rfl <;> omega

/-- Full factor, including the unchanged terminal2+exit and low d/10. -/
theorem phase48_three_complete_factor
    (d : Nat) (E : List Nat) (hD : bounded (d::E)) :
    sevenPhase48Residual (3::d::E) 14=
      8::(d%10+3+exitCarry (d::E).reverse 0)::eightElevenPhase48Tail d E := by
  have hr : exitCarry (d::E).reverse 0≤1 :=
    exit_bound (d::E).reverse 0 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
  have hs := three_reverse_arithmetic (exitCarry (d::E).reverse 0) hr
  have hwhole : exitCarry (3::d::E).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.1
  unfold sevenPhase48Residual eightElevenPhase48Tail
  rw [hwhole,ffba_seven_six_zero_reverse_digits_cons 3 (d::E) 0,
    ffba_seven_six_zero_reverse_digits_cons d E 0]
  simp only [digits,exitCarry,hs.2,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.add_assoc]

/-- Both following words are nonempty before their first actual cell is
read. The whole residual ending in4 is returned. -/
theorem phase48_eleven_following_lower
    (D T : List Nat) (hD : bounded D) (hDne : D≠[]) (hTne : T≠[])
    (hLen : D.length=T.length+1)
    (hmap : sevenPhase48Residual (3::D) 14=(8::11::T)++[4]) :
    7≤T.headD 0 ∧ ∃ (d : Nat) (E : List Nat),
      D=d::E ∧ bounded E ∧ E≠[] ∧ E.length=T.length ∧
      (d=8 ∨ d=17) ∧ eightElevenPhase48Tail d E=T++[4] := by
  obtain ⟨d,E,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have hE : bounded E := by
    intro a ha
    apply hD a
    rw [hDshape]
    exact List.mem_cons_of_mem d ha
  have hDactual : bounded (d::E) := by simpa only [hDshape] using hD
  have hELen : E.length=T.length := by
    have hh : E.length+1=T.length+1 := by
      simpa only [hDshape,List.length_cons] using hLen
    exact Nat.add_right_cancel hh
  have hEne : E≠[] := by
    intro hz
    have ht0 : T.length=0 := by
      simpa only [hz,List.length_nil] using hELen.symm
    exact hTne (List.length_eq_zero.mp ht0)
  have hactual : sevenPhase48Residual (3::d::E) 14=(8::11::T)++[4] := by
    simpa only [hDshape] using hmap
  have hfull :
      8::(d%10+3+exitCarry (d::E).reverse 0)::eightElevenPhase48Tail d E=
        8::11::(T++[4]) := by
    simpa only [List.cons_append] using
      (phase48_three_complete_factor d E hDactual).symm.trans hactual
  have hparts := List.cons.inj (List.cons.inj hfull).2
  have hd : d≤18 := hDactual d List.mem_cons_self
  have he : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun a ha => hE a (List.mem_reverse.mp ha))
  have hhead : d%10+3+(d+exitCarry E.reverse 0)/10=11 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hparts.1
  have hrows := eleven_source_rows d (exitCarry E.reverse 0) hd he hhead
  have hh := ffba_seven_even_padded_head E T (d/10) 0
    ((d+exitCarry E.reverse 0)%10) (2+exitCarry E (d/10)) 4 hEne hTne hparts.2
  have hlo := padded_lower ((E.headD 0+d/10)%10)
    ((d+exitCarry E.reverse 0)%10) (T.headD 0) hrows.2 hh.symm
  exact ⟨hlo,d,E,hDshape,hE,hEne,hELen,hrows.1,hparts.2⟩

/-- The lower phase49 head and the retained inner maps act on exactly
the same T/A/G/V witnesses. -/
theorem seven_eight_eleven_zero_phase53_lower
    (Q : Nat → List Nat) (hInner : SevenEightElevenZeroFollowingTrace Q)
    (hLower : 7≤(Q 49).tail.tail.tail.headD 0) :
    SevenEightElevenZeroFollowingTrace Q ∧
      (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0 := by
  have hKeep := hInner
  obtain ⟨t,b,T,E,B,D,A,G,V,hQ49,hQ50,hQ51,hQ52,hQ53,
    hTshape,hBshape,hBdef,hDdef,hGdef,hT,hE,hB,hD,hA,hG,hV,
    hTne,hEne,hBne,hDne,hAne,hGne,hVne,hTr,hTf,hEf,hAr,ht7,hbformula,
    hAlo,hAhi,hBRows,hGhead,hVhead,hVupper,hVf,hAB,hGA,hVG,hDE,
    hCut50actual,hTail50,hCut52actual,hTail52⟩ := hInner
  have htlo : 7≤t := by
    simpa only [hQ49,hTshape,List.tail_cons,List.headD_cons] using hLower
  have hc : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun a ha => hE a (List.mem_reverse.mp ha))
  have hselected := seven_following_source t (exitCarry E.reverse 0) b
    (exitCarry B.reverse 0) (A.headD 0) htlo ht7 hc hbformula hBRows
  have hq := ffba_seven_even_tail_bound A 1 hA (by decide)
  have hk := ffba_seven_even_tail_bound G 1 hG (by decide)
  have hAquot : (A.headD 0+exitCarry A.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head A 1 hAne).symm.trans hAr
  have hGrev := ffba_seven_even_reverse_head G 1 hGne
  have hv : V.headD 0=G.headD 0%10+1+
      (G.headD 0+exitCarry G.tail.reverse 1)/10 := by
    simpa only [hGrev] using hVhead
  have hVlo := seven_to_late_lower (exitCarry E.reverse 0) (A.headD 0)
    (exitCarry A.tail.reverse 1) (G.headD 0) (exitCarry G.tail.reverse 1)
    (V.headD 0) hc hq hk hselected.2 hAquot hGhead hv
  refine ⟨hKeep,?_,?_⟩
  · simpa only [hQ49,hTshape,List.tail_cons,List.headD_cons] using hselected.1
  · simpa only [hQ53,List.tail_cons,List.headD_cons] using hVlo

abbrev SevenEightElevenPhase48Trace (Q : Nat → List Nat) : Prop :=
  ∃ (d : Nat) (E : List Nat),
    Q 48=14::3::d::E ∧ bounded E ∧ E≠[] ∧
    E.length=(Q 49).tail.tail.tail.length ∧ (d=8 ∨ d=17) ∧
    eightElevenPhase48Tail d E=(Q 49).tail.tail.tail++[4]

/-- The complete earlier phase48 equation is transported using actual
Q48 and Q49 identities, before any lower-bound projection is taken. -/
theorem seven_eight_eleven_zero_earlier_sources
    (Q : Nat → List Nat) (hInner : SevenEightElevenZeroFollowingTrace Q)
    (hEven : SevenEvenOpeningTrace Q) (hEight : SevenEightOpeningFacts Q) :
    SevenEightElevenZeroFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q ∧
      (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0 := by
  have hInnerKeep := hInner
  have hEvenKeep := hEven
  have hEightKeep := hEight
  obtain ⟨t,b,T,E0,B,D0,A0,G,V,hQ49,hQ50,hQ51,hQ52,hQ53,
    hTshape,hBshape,hBdef,hDdef,hGdef,hT,hE0,hB,hD0,hA0,hG,hV,
    hTne,hE0ne,hBne,hD0ne,hA0ne,hGne,hVne,hTr,hTf,hEf,hAr,ht7,hbformula,
    hAlo,hAhi,hBRows,hGhead,hVhead,hVupper,hVf,hAB,hGA,hVG,hDE,
    hCut50actual,hTail50,hCut52actual,hTail52⟩ := hInner
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,
    h45,h46,h47,h48,h49,hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hPf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAP,hKP,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3Actual,hYr0,hRrActual⟩ := hEight
  have hQ49same : 7::h::R=7::8::11::T := h49.symm.trans hQ49
  have h49parts := List.cons.inj (List.cons.inj hQ49same).2
  have hh8 : h=8 := h49parts.1
  have hRshape : R=11::T := h49parts.2
  have hy3 : y=3 := by
    simpa only [h48,List.tail_cons,List.headD_cons] using hy3Actual
  have hDLen : D.length=T.length+1 := by
    have hh : D.length=R.length := hDK.trans hRK.symm
    simpa only [hRshape,List.length_cons] using hh
  have hMap : sevenPhase48Residual (3::D) 14=(8::11::T)++[4] := by
    simpa only [hy3,hh8,hRshape] using hMap48
  have hActual := phase48_eleven_following_lower D T hD hDne hTne hDLen hMap
  have hLower : 7≤(Q 49).tail.tail.tail.headD 0 := by
    simpa only [hQ49,List.tail_cons] using hActual.1
  have hLate := seven_eight_eleven_zero_phase53_lower Q hInnerKeep hLower
  obtain ⟨d,E,hDshape,hE,hEne,hELen,hdrows,hTail⟩ := hActual.2
  refine ⟨hInnerKeep,hEvenKeep,hEightKeep,?_,hLate.2.1,hLate.2.2⟩
  refine ⟨d,E,?_,hE,hEne,?_,hdrows,?_⟩
  · simpa only [hy3,hDshape] using h48
  · simpa only [hQ49,List.tail_cons] using hELen
  · simpa only [hQ49,List.tail_cons] using hTail


theorem returning_phase43_seven_eight_eleven_zero_lower
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0) := by
  have hKeep := returning_phase43_seven_eight_eleven_zero_following Q h hsix hp hk7 h8
  have hLeadingParent := hKeep.1.1.1.1
  have hOpeningParent := hLeadingParent.1.1
  have hEven : SevenEvenOpeningTrace Q := hOpeningParent.2.2.1
  have hEight : SevenEightOpeningFacts Q := hOpeningParent.2.2.2
  refine ⟨hKeep,?_⟩
  intro h11 hzero
  have hInner : SevenEightElevenZeroFollowingTrace Q := (hKeep.2 h11 hzero).1
  exact (seven_eight_eleven_zero_earlier_sources Q hInner hEven hEight).2.2.2

theorem returning_phase12_two_second9_seven_eight_eleven_zero_lower
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_zero_following Q h P hrow12 h9 hk7 h8
  have hLeadingParent := hKeep.1.1.1.1
  have hOpeningParent := hLeadingParent.1.1
  have hEven : SevenEvenOpeningTrace Q := hOpeningParent.2.2.1
  have hEight : SevenEightOpeningFacts Q := hOpeningParent.2.2.2
  refine ⟨hKeep,?_⟩
  intro h11 hzero
  have hInner : SevenEightElevenZeroFollowingTrace Q := (hKeep.2 h11 hzero).1
  exact (seven_eight_eleven_zero_earlier_sources Q hInner hEven hEight).2.2.2

end PhaseFortyThreeSevenEightElevenZeroLower
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroLower.phase48_three_complete_factor

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroLower.phase48_eleven_following_lower

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroLower.seven_eight_eleven_zero_phase53_lower

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroLower.seven_eight_eleven_zero_earlier_sources

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroLower.returning_phase43_seven_eight_eleven_zero_lower

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroLower.returning_phase12_two_second9_seven_eight_eleven_zero_lower
