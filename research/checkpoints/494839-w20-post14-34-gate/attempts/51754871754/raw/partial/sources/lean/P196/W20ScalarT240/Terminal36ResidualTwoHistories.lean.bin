import P196.W20ScalarT240.Terminal36ResidualThirtyThreeThreeCut
import P196.W20ScalarT240.Terminal31TwelveTwelveFifth
import P196.W20ScalarT240.Terminal31TwelveTwelveSixth
import P196.W20ScalarT240.Terminal31TenNineFifthHistory
import P196.W20ScalarT240.Terminal31TwelveSeventeenFourthCut
import P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenEarlier

/-! The original residual36 prefix has only two correlated remaining histories.
This combines existing actual-row APIs with the new whole fourth3 exclusion.
No physical existence, whole residual36 exclusion or ordinary196 entry is asserted.
Source only: native compilation and official replay pending. -/
namespace W20ScalarT240.Terminal36ResidualTwoHistories
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

/-- Only actual31 fourth9/fifth13 or fourth12/fifth10/sixth6 remains
under the original residual36 prefix; all displayed carries are physical. -/
theorem caps_phase36_residual_two_histories
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h36 : (rows.getD (b+36) []).take 5=[13,17,3,1,15]) :
    (((rows.getD (b+31) []).take 5=[8,10,10,9,13] ∧
      highCarry (b+31) (rows.getD (b+31) []) 5=0 ∧
      (rows.getD (b+32) []).take 5=[18,1,2,0,7] ∧
      (rows.getD (b+33) []).take 4=[10,3,2,7] ∧
      highCarry (b+33) (rows.getD (b+33) []) 4=1) ∨
     ((rows.getD (b+31) []).take 6=[8,10,12,12,10,6] ∧
      highCarry (b+31) (rows.getD (b+31) []) 6=0 ∧
      (rows.getD (b+33) []).take 5=[10,7,12,7,5] ∧
      highCarry (b+33) (rows.getD (b+33) []) 5=0)) := by
  have refined :=
    Terminal31TwelveSeventeenFourthCut.caps_phase36_seventeen_three_one_fifteen_fourth_refined
      width rows hc b hb h36
  rcases refined with hNine | hTwelve
  · have seven :
        (rows.getD (b+33) []).take 4=[10,3,2,7] ∧
        highCarry (b+33) (rows.getD (b+33) []) 4=1 := by
      rcases hNine.2.2.2 with hThree | hSeven
      · exact False.elim
          (Terminal36ResidualThirtyThreeThreeCut.caps_phase36_residual_thirty_three_three_excluded
            width rows hc b hb h36 hThree.1)
      · exact hSeven
    have fifth :=
      Terminal31TenNineFifthHistory.caps_phase31_ten_nine_fifth_profile
        width rows hc b hb 7 (Or.inr rfl) hNine.1 hNine.2.1 seven.1
    rcases fifth with bad | good
    · have impossible : (7 : Nat)=3 := bad.1
      omega
    · exact Or.inl ⟨good.2.1,good.2.2.1,good.2.2.2,seven.1,seven.2⟩
  · have earlier :=
      Terminal36SeventeenThreeOneFifteenEarlier.caps_phase36_seventeen_three_one_fifteen_earlier_history
        width rows hc b hb h36
    have domain34 : (rows.getD (b+34) []).getD 4 0=1 ∨
        (rows.getD (b+34) []).getD 4 0=10 := by
      rcases earlier.2.2 with hA | hB | hC | hD | hE
      · right
        have value := congrArg (fun P : List Nat => P.getD 4 0) hA
        change ((rows.getD (b+34) []).take 5).getD 4 0=10 at value
        simpa only [List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by decide : 4<5)] using value
      · left
        have value := congrArg (fun P : List Nat => P.getD 4 0) hB
        change ((rows.getD (b+34) []).take 5).getD 4 0=1 at value
        simpa only [List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by decide : 4<5)] using value
      · right
        have value := congrArg (fun P : List Nat => P.getD 4 0) hC
        change ((rows.getD (b+34) []).take 5).getD 4 0=10 at value
        simpa only [List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by decide : 4<5)] using value
      · left
        have value := congrArg (fun P : List Nat => P.getD 4 0) hD
        change ((rows.getD (b+34) []).take 5).getD 4 0=1 at value
        simpa only [List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by decide : 4<5)] using value
      · right
        have value := congrArg (fun P : List Nat => P.getD 4 0) hE
        change ((rows.getD (b+34) []).take 5).getD 4 0=10 at value
        simpa only [List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by decide : 4<5)] using value
    have fifth := Terminal31TwelveTwelveFifth.caps_phase31_twelve_twelve_fifth
      width rows hc b hb hTwelve.1 hTwelve.2.1 hTwelve.2.2.2.1
    have sixth := Terminal31TwelveTwelveSixth.caps_phase31_twelve_twelve_sixth
      width rows hc b hb hTwelve.1 hTwelve.2.1
        hTwelve.2.2.2.1 hTwelve.2.2.2.2 domain34
    have hw6 := caps_width_six width rows hc
    have length31 : (rows.getD (b+31) []).length=width :=
      (caps_head_data width rows hc (b+31) (by omega)).source_length
    have length33 : (rows.getD (b+33) []).length=width :=
      (caps_head_data width rows hc (b+33) (by omega)).source_length
    have p31five : (rows.getD (b+31) []).take 5=[8,10,12,12,10] := by
      rw [take_succ_getD (rows.getD (b+31) []) 4 (by omega),
        hTwelve.1,fifth.1] <;> rfl
    have p31six : (rows.getD (b+31) []).take 6=[8,10,12,12,10,6] := by
      rw [take_succ_getD (rows.getD (b+31) []) 5 (by omega),
        p31five,sixth.1] <;> rfl
    have p33five : (rows.getD (b+33) []).take 5=[10,7,12,7,5] := by
      rw [take_succ_getD (rows.getD (b+33) []) 4 (by omega),
        hTwelve.2.2.2.1,sixth.2.2.1] <;> rfl
    exact Or.inr ⟨p31six,sixth.2.1,p33five,sixth.2.2.2⟩

#print axioms caps_phase36_residual_two_histories
end W20ScalarT240.Terminal36ResidualTwoHistories
