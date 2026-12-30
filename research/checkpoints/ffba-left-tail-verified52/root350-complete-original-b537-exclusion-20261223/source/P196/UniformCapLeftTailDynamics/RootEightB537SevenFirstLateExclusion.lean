import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroOriginalTransport
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalPhaseEighteenTail
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalFirstLateClosing
import P196.UniformCapLeftTailDynamics.RootEightB537SevenHeadPositiveFollowingExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537LateFourSixFourTen
import P196.UniformCapLeftTailDynamics.RootEightB537SevenPositiveThirteenCut
import P196.UniformCapLeftTailDynamics.RootEightB537SevenPositiveTwoMapExclusion

/-! Compose the existing positive-head raw suppliers with the complete
original first-late record. No phase7/phase5 prefix is required.
The original terminal4 word and every phase12/14/16/18/20/22/24/26
map remain on their same canonical residuals.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources
open B537Q11ZeroOriginalTransport B537OriginalPhaseEighteenTail
open B537LateZeroCorrelation B537OriginalSixHeadLateClosing
open B537SevenHeadPositiveFollowingExclusion B537LateFourSixFourTen
open B537SevenPositiveThirteenCut B537SevenPositiveTwoMapExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537SevenFirstLateExclusion

theorem b537_zero_seven_first_late_impossible
    (Q : Nat → List Nat) (B R29 : List Nat)
    (hZero : B537ZeroOriginalResidualData Q B)
    (h18 : B537OriginalPhase18TailData Q)
    (hLate : B537LateZeroData (Q 19) (Q 21) (Q 23) (Q 25))
    (hClosing : B537FirstLateClosingData Q R29)
    (hPort : exitCarry ((Q 19).drop 9).reverse 0=0)
    (hTerminal : Terminal16State ((Q 11).drop 10++[10,13]) 4)
    (hSmall : ((Q 17).drop 9).headD 0≤7)
    (hHead : ((Q 11).drop 10).headD 0=7) : False := by
  have hFixed :
      exitCarry ((Q 11).drop 10).tail.reverse 1=1 ∧
      ((Q 13).drop 10).headD 0=6 ∧
      exitCarry ((Q 13).drop 10).tail.reverse 0=1 ∧
      (B.drop 9).headD 0=4 ∧
      exitCarry (B.drop 9).tail.reverse 1=1 ∧
      ((Q 17).drop 9).headD 0=6 := by
    have hCases := hZero.heads.2.2.2.2
    rcases hCases with h6|h7a|h7b|h8a|h8b
    · have hx := h6.1
      exact False.elim (by omega)
    · obtain ⟨_,_,_,_,_,_,he⟩ := h7a
      exact False.elim (by omega)
    · obtain ⟨_,hs,hy,hv,hb,hz,_,he⟩ := h7b
      exact ⟨hs,hy,hv,hb,hz,he⟩
    · have hx := h8a.1
      exact False.elim (by omega)
    · have hx := h8b.1
      exact False.elim (by omega)
  obtain ⟨hs,hy,hv,hb,hzOne,he⟩ := hFixed
  rcases hLate.correlations with hFirst|hSecond
  · obtain ⟨hSZero,hImageOne,hPZero,hPFirst,hXFirst,h22Tail,h24Tail⟩ := hFirst
    have h20Exact : paddedScan
        (aligned ((Q 19).drop 9) 0 0) 1 0
        (5+exitCarry (aligned ((Q 19).drop 9) 0 0).reverse 0) 8=
        (Q 21).drop 9++[16] := by
      simpa only [hSZero,Nat.add_zero] using hLate.phase20
    have hETail : bounded ((Q 17).drop 9).tail := fun x hx =>
      h18.source_bounded x (List.mem_of_mem_tail hx)
    have hBit : exitCarry ((Q 17).drop 9).tail.reverse 1≤1 :=
      exit_bound ((Q 17).drop 9).tail.reverse 1 (by decide)
        (fun x hx => hETail x (List.mem_reverse.mp hx))
    have hFollowingZero : exitCarry ((Q 17).drop 9).tail.reverse 1=0 := by
      by_cases hZeroPort : exitCarry ((Q 17).drop 9).tail.reverse 1=0
      · exact hZeroPort
      · have hOnePort : exitCarry ((Q 17).drop 9).tail.reverse 1=1 := by omega
        exact False.elim (b537_seven_head_positive_following_impossible
          (B.drop 9) ((Q 17).drop 9) ((Q 19).drop 9)
          ((Q 21).drop 9) ((Q 23).drop 8) ((Q 25).drop 8)
          hZero.b_bounded h18.source_bounded hLate.s_tail_bounded
          hLate.a_tail_bounded hLate.p_tail_bounded hClosing.phase26.source_bounded
          hZero.phase16_image_bounded h18.image_bounded
          hLate.s_image_bounded hLate.p_image_bounded
          hb hzOne he hOnePort hClosing.phase26.source_reverse_one
          hZero.phase16_complete h18.scan h20Exact h22Tail h24Tail)
    have hNineteenHead := b537_phase18_six_zero_following_head_four
      ((Q 17).drop 9) ((Q 19).drop 9)
      h18.image_bounded he hFollowingZero h18.scan
    have hCoupled := b537_late_four_six_four_ten_complete
      ((Q 19).drop 9) ((Q 21).drop 9) ((Q 23).drop 8)
      ((Q 25).drop 8) ((Q 27).drop 8)
      hLate.s_tail_bounded hLate.a_tail_bounded hLate.p_tail_bounded
      hClosing.phase26.source_bounded hClosing.phase26.target_bounded
      hLate.s_image_bounded hLate.a_image_bounded hLate.p_image_bounded
      hClosing.phase26.image_bounded hNineteenHead hLate.a_tail_reverse
      hClosing.phase26.source_reverse_one hClosing.phase28.source_reverse_zero
      h20Exact h22Tail h24Tail hClosing.phase26.scan
    obtain ⟨A,hRWord⟩ : ∃ A : List Nat, (Q 11).drop 10=7::A := by
      cases hWord : (Q 11).drop 10 with
      | nil =>
          simp only [hWord,List.headD_nil] at hHead
          omega
      | cons r A =>
          have hSevenHead : r=7 := by
            simpa only [hWord,List.headD_cons] using hHead
          exact ⟨A,by simpa only [hSevenHead] using hWord⟩
    obtain ⟨D,hCWord⟩ : ∃ D : List Nat, (Q 13).drop 10=6::D := by
      cases hWord : (Q 13).drop 10 with
      | nil =>
          simp only [hWord,List.headD_nil] at hy
          omega
      | cons c D =>
          have hSixHead : c=6 := by
            simpa only [hWord,List.headD_cons] using hy
          exact ⟨D,by simpa only [hSixHead] using hWord⟩
    obtain ⟨F,hTWord⟩ : ∃ F : List Nat, B.drop 9=4::F := by
      cases hWord : B.drop 9 with
      | nil =>
          simp only [hWord,List.headD_nil] at hb
          omega
      | cons b F =>
          have hFourHead : b=4 := by
            simpa only [hWord,List.headD_cons] using hb
          exact ⟨F,by simpa only [hFourHead] using hWord⟩
    obtain ⟨W,hEWord⟩ : ∃ W : List Nat, (Q 17).drop 9=6::W := by
      cases hWord : (Q 17).drop 9 with
      | nil =>
          simp only [hWord,List.headD_nil] at he
          omega
      | cons e W =>
          have hSixHead : e=6 := by
            simpa only [hWord,List.headD_cons] using he
          exact ⟨W,by simpa only [hSixHead] using hWord⟩
    obtain ⟨Y,Y21,Y23,Y25,Y27,h19Word,h21Word,h23Word,h25Word,h27Word,
        hY,hY21,hY23,hY25,hY27,hYImage,hY21Image,hY23Image,hY25Image,
        hYReverse,hYImageReverse,hY21Reverse,hY23Reverse,
        h20,h22,h24,h26,hY21State,hY23State,hY25State,hY27State⟩ := hCoupled
    have hA : bounded A := fun x hx => hZero.source_bounded x
      (by rw [hRWord]; exact List.mem_cons_of_mem 7 hx)
    have hD : bounded D := fun x hx => hZero.q13_bounded x
      (by rw [hCWord]; exact List.mem_cons_of_mem 6 hx)
    have hF : bounded F := fun x hx => hZero.b_bounded x
      (by rw [hTWord]; exact List.mem_cons_of_mem 4 hx)
    have hW : bounded W := fun x hx => h18.source_bounded x
      (by rw [hEWord]; exact List.mem_cons_of_mem 6 hx)
    have hImage12 : bounded (aligned (7::A) 1 1) := by
      simpa only [hRWord] using hZero.phase12_image_bounded
    have hImage14 : bounded (aligned (6::D) 1 0) := by
      simpa only [hCWord] using hZero.phase14_image_bounded
    have hImage16 : bounded (aligned (4::F) 1 1) := by
      simpa only [hTWord] using hZero.phase16_image_bounded
    have hImage18 : bounded (aligned (6::W) 0 1) := by
      simpa only [hEWord] using h18.image_bounded
    have hAReverse : exitCarry A.reverse 1=1 := by
      simpa only [hRWord,List.tail_cons] using hs
    have hDReverse : exitCarry D.reverse 0=1 := by
      simpa only [hCWord,List.tail_cons] using hv
    have hFReverse : exitCarry F.reverse 1=1 := by
      simpa only [hTWord,List.tail_cons] using hzOne
    have hWReverse : exitCarry W.reverse 1=0 := by
      simpa only [hEWord,List.tail_cons] using hFollowingZero
    have hInitial : Terminal16State (7::(A++[10,13])) 4 := by
      simpa only [hRWord,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10,13]) 3 :=
      terminal16_normal_step (A++[10,13]) 4 7 hInitial (by decide) (by decide)
    have h12 : paddedScan (aligned (7::A) 1 1) 0 0 0 2=(6::D)++[4] := by
      simpa only [hRWord,hCWord] using hZero.phase12_complete
    have h14 : paddedScan (aligned (6::D) 1 0) 0 0 0 8=(4::F)++[16] := by
      simpa only [hCWord,hTWord] using hZero.phase14_complete
    have h16 : paddedScan (aligned (4::F) 1 1) 0 1
        (5+exitCarry (aligned (4::F) 1 1).reverse 1) 4=6::W := by
      simpa only [hTWord,hEWord] using hZero.phase16_complete
    have h18Map : paddedScan (aligned (6::W) 0 1) 1 0
        (exitCarry (aligned (6::W) 0 1).reverse 0) 2=(4::Y)++[4] := by
      simpa only [hEWord,h19Word] using h18.scan
    obtain ⟨U,V,L,Z,hADeep,hDDeep,hFDeep,hWDeep,hU,hV,hL,hZ,hUImage,hVImage,
        hUReverse,hVReverse,hLReverse,hZReverse,hNext12,hNext14⟩ :=
      b537_seven_positive_thirteen_complete_cut A D F W Y
        hA hD hF hW hY hImage12 hImage14 hImage16 hImage18 hYImage
        hAReverse hDReverse hFReverse hWReverse hYReverse hYImageReverse
        hAState h12 h14 h16 h18Map
    exact low_one_six_two_zero_maps_impossible U V L hU hV hL hUImage hVImage
      hUReverse hVReverse hLReverse hNext12 hNext14
  · have hBad := hSecond.1
    omega

#print axioms b537_zero_seven_first_late_impossible
end B537SevenFirstLateExclusion
end UniformCapLeftTailDynamics
