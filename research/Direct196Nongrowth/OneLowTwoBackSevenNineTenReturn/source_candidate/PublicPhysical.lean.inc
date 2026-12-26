theorem physical_seven_four_nine_ten_links
    (e u : Nat → Nat) (E L start k selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFirst : u 0=1) (hkThree : 3≤k)
    (hStart : start≤k)
    (hReturn : SevenFourReturnProfile e u E L k)
    (hBefore : k+1<selected) (hSelectedL : selected<L)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hPrefix : ∀ j, start≤j → j<selected → MirroredThirdRow u L j=9) :
    SevenFourReturnProfile e u E L k ∧ SevenNineTenLinks e u E L k selected := by
  let ell := k+1
  let m := ell+1
  let s := m+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hReturnCopy := hReturn
  obtain ⟨hEZero,_hEllE,_hOldLower,_hFour,_hTNine,_hRNine,_hOldQNine,
    rawUB,rawTB,rawRB,rawUL,rawTL,rawRL,_hEThree,_hOldEMatch,rawEPrevious,rawELow⟩ := hReturnCopy
  have hUB : carry u (L-m)=1 := rawUB
  have hTB : carry T (L-m)=0 := rawTB
  have hRB : carry R (L-m)=0 := rawRB
  have hUL : carry u m=0 := rawUL
  have hTL : carry T m=1 := rawTL
  have hRL : carry R m=1 := rawRL
  have hEPrevious : e ell=1+9*carry e (E-ell) := rawEPrevious
  have hELow : carry e m=carry e (E-ell) := rawELow
  have hMLe : m≤selected := next_at_most_selected ell selected hBefore
  have hML : m<L := Nat.lt_of_le_of_lt hMLe hSelectedL
  have hMNextL := room_from_zero_low_one_back u L m hu hML hU0 hUL hUB
  have hME : m<E := inside_e_from_next E L m hEL hMNextL
  have hM0 : 0<m := Nat.zero_lt_succ ell
  have hMStart : start≤m := start_two start k hStart
  have hSStart : start≤s := start_three start k hStart
  have hPredM : m-1=ell := previous_successor ell
  have hPredS : s-1=m := previous_successor m
  have hInner : carry u (L-(m+1))≤1 :=
    carry_bounded u L hu.2.2.1 (L-(m+1)) (Nat.sub_le _ _)
  have hBack := back_equation u L m hu hML
  rw [hUB] at hBack
  have hLower : 9≤u m := one_back_lower (u m) (carry u (L-(m+1))) hInner hBack
  have hBeta : carry e (E-m)≤1 :=
    carry_bounded e E he.2.2.1 (E-m) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E m he heg hM0 hME
  rw [heu m hML,hPredM,hEPrevious] at hGrowth
  have hDigitLt : output e m<10 := Nat.mod_lt _ (by decide)
  have hUpper := one_growth_upper (u m) (output e m)
    (carry e (E-ell)) (carry e (E-m)) (Nat.le_of_lt_succ hDigitLt) hBeta hGrowth
  have hCover := same_selected_cover Q start m selected hMStart hMLe hExit hPrefix
  have hRows : SevenFourNextRows u L m :=
    ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero
      u L m hu hML hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hLower hUpper hCover
  have hPosition := strict_rows_position u L m selected hRows hMLe hExit
    (fun hStrict => hPrefix m hMStart hStrict)
  have hRank := rank_after_successor ell selected hBefore
  have hSix : 6≤L := six_width_from_selected k L selected hkThree hBefore hSelectedL
  have hGuards : u 1=7 → carry u 2=0 ∧ carry T 2=1 := by
    intro hSecond
    exact original_prefix_two_carry_guards u L hu hSix hU0 hFirst hSecond
  have hPreviousM : e (m-1)=1+9*carry e (E-(m-1)) := by
    rw [hPredM]
    exact hEPrevious
  have hLowM : carry e m=carry e (E-(m-1)) := by
    rw [hPredM]
    exact hELow
  refine ⟨hReturn,hME,hMLe,hRank,hLower,hUpper,hRows,hPosition,hGuards,?_,?_⟩
  · intro hNine
    have hFields := nine_fields u L m hRows hNine
    have hFieldsCopy := hFields
    obtain ⟨_hU9,_hT9,_hR9,hQ9,hUBS,hTBS,hRBS,hULS,hTLS,hRLS⟩ := hFieldsCopy
    have hStrict := same_nine_strict Q m selected hMLe hQ9 hExit
    have hOutput : nextColumns e E m=1+8 := (heu m hML).trans hNine
    have hE := matched_e_step e E m 1 8 he hM0 hME heg
      (by decide) (by decide) hPreviousM hLowM hOutput
    have hAliases := matched_aliases (e m) (carry e (E-m)) (carry e (m+1))
      8 hBeta hE.1 hE.2
    have hSLe : s≤selected := next_at_most_selected m selected hStrict
    have hSL : s<L := Nat.lt_of_le_of_lt hSLe hSelectedL
    have hSNextL := room_from_zero_low_one_back u L s hu hSL hU0 hULS hUBS
    have hSE : s<E := inside_e_from_next E L s hEL hSNextL
    have hS0 : 0<s := Nat.zero_lt_succ m
    have hSPrevious : e (s-1)=8+9*carry e (E-(s-1)) := by
      rw [hPredS]
      exact hE.1
    have hSLow : carry e s=carry e (E-(s-1)) := by
      rw [hPredS]
      exact hE.2
    have hShiftedPrefix : ∀ j, s≤j → j<selected → Q j=9 := by
      intro j hsj hjs
      exact hPrefix j (Nat.le_trans hSStart hsj) hjs
    have hKnown : carry T 2=1 → SevenKnownNineContinuation e u E L s selected := by
      intro hTTwo
      exact ElevenFiveFourMirroredZeroOneOneComplete.physical_eight_seventeen_zero_one_one_selected
        e u E L s selected he hu hEL heg heu hS0 hSE hSPrevious hSLow
        hU0 hT0 hR0 hULS hUBS hTLS hTBS hRLS hRBS hTTwo
        hSLe hSelectedL hExit hShiftedPrefix
    have hOriginal : u 1=7 → SevenKnownNineContinuation e u E L s selected := by
      intro hSecond
      exact hKnown (hGuards hSecond).2
    exact ⟨hFields,hStrict,hE.1,hE.2,hAliases,hSE,hSLe,
      rank_after_successor m selected hStrict,hKnown,hOriginal⟩
  · intro hTen
    have hOutput : nextColumns e E m=1+9 := (heu m hML).trans hTen
    have hE := matched_e_step_nine_limit e E m 1 9 he hM0 hME heg
      (by decide) (by decide) hPreviousM hLowM hOutput
    have hAliases := matched_aliases (e m) (carry e (E-m)) (carry e (m+1))
      9 hBeta hE.1 hE.2
    have hQCases : Q m=9 ∨ Q m=10 := ten_q_cases u L m hRows hTen
    refine ⟨hE.1,hE.2,hAliases,?_⟩
    by_cases hEqual : m=selected
    · have hExitAt : Q m=10 ∨ Q m=11 ∨ Q m=14 := by
        simpa only [hEqual] using hExit
      have hQTen : Q m=10 := ten_q_from_cover (Q m) hQCases hExitAt
      exact Or.inl ⟨hEqual,hQTen⟩
    · have hStrict : m<selected := strict_of_le_not_equal m selected hMLe hEqual
      have hQ9 : Q m=9 := hPrefix m hMStart hStrict
      have hFields := strict_ten_fields u L m hRows hTen hQ9
      have hFieldsCopy := hFields
      obtain ⟨_hU10,_hT1,_hR4,_hCurrentQ9,hUBS,hTBS,hRBS,hULS,hTLS,hRLS⟩ := hFieldsCopy
      have hSLe : s≤selected := next_at_most_selected m selected hStrict
      have hSL : s<L := Nat.lt_of_le_of_lt hSLe hSelectedL
      have hSE := one_back_room_from_first u E L s hEL hSL hFirst hUBS
      refine Or.inr ⟨hStrict,hFields,hSE,hSLe,rank_after_successor m selected hStrict,?_⟩
      by_cases hSEqual : s=selected
      · exact Or.inl ⟨hSEqual,by simpa only [hSEqual] using hExit⟩
      · have hSStrict : s<selected := strict_of_le_not_equal s selected hSLe hSEqual
        have hQS : Q s=9 := hPrefix s hSStart hSStrict
        have hPoint := actual_strict_one_zero_zero_fifteen u L s hu hSL hU0 hT0 hR0
          hULS hUBS hTLS hTBS hRLS hRBS hQS
        obtain ⟨hU15,hT12,hR4,hEta,hTheta,hPhi,hULNext,hTLNext,hRLNext⟩ := hPoint
        have hSPrevious : e (s-1)=9+9*carry e (E-(s-1)) := by
          rw [hPredS]
          exact hE.1
        have hSLow : carry e s=carry e (E-(s-1)) := by
          rw [hPredS]
          exact hE.2
        have hSOutput : nextColumns e E s=9+6 := (heu s hSL).trans hU15
        have hES := matched_e_step e E s 9 6 he (Nat.zero_lt_succ m) hSE heg
          (by decide) (by decide) hSPrevious hSLow hSOutput
        have hBetaS : carry e (E-s)≤1 :=
          carry_bounded e E he.2.2.1 (E-s) (Nat.sub_le _ _)
        have hAliasesS := matched_aliases (e s) (carry e (E-s)) (carry e (s+1))
          6 hBetaS hES.1 hES.2
        have hHistoricalBoundary := one_back_boundary_or_room u E L s hEL hSE hUBS
        have hNotTen : e s≠10 := six_alias_not_ten (e s) (carry e (E-s)) hES.1
        have hRoom := room_after_non_ten_e e E s he hSE hEZero hNotTen
        have hTwoRoom : carry T 2=1 → s+2<E := by
          intro hTTwo
          have hNext := next_room_from_t_zero T E L (s+1) hEL hRoom hTheta hTTwo
          have hIndex : (s+1)+1=s+2 := two_successors s
          simpa only [hIndex] using hNext
        have hOriginal : u 1=7 → carry u 2=0 ∧ carry T 2=1 ∧ s+2<E := by
          intro hSecond
          have hBoth := hGuards hSecond
          exact ⟨hBoth.1,hBoth.2,hTwoRoom hBoth.2⟩
        exact Or.inr ⟨hSStrict,hSE,hU15,hT12,hR4,hQS,hEta,hTheta,hPhi,
          hULNext,hTLNext,hRLNext,hES.1,hES.2,hAliasesS,
          next_at_most_selected s selected hSStrict,hHistoricalBoundary,hRoom,hTwoRoom,hOriginal⟩

