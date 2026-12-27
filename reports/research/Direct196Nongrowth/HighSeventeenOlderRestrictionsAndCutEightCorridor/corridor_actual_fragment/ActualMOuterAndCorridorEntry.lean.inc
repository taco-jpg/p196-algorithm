/- SOURCE_FRAGMENT_ONLY_UNCOMPILED. This is an additive proof fragment for the sole actual24 owner.
Required local context is recorded in CALLER_LEDGER.json. It does not replace or modify the f100 source.
The original matchedStop and all eight witnesses remain unchanged. -/

  have hN : 16≤N := by omega
  obtain ⟨z,Z,hz,_hLower,hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds t
  have hLZ : L=Z :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 t) d z L Z hd hz).1
  have ht : 8≤t := by omega
  have hmA : Admissible N (columnSum m N) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-8)) m N hm
  have hkA : Admissible (N+1) (columnSum k K) := by
    simpa only [hKN] using
      (NormalizationBridge.canonical_admissible (orbit 196 (t-7)) k K hk)
  have hjA : Admissible (N+1) (columnSum j J) := by
    simpa only [hJN] using
      (NormalizationBridge.canonical_admissible (orbit 196 (t-6)) j J hj)
  have hcA : Admissible (N+1) (columnSum c C) := by
    simpa only [hCN] using
      (NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c C hc)
  have hbA : Admissible (N+1) (columnSum b B) := by
    simpa only [hBN] using
      (NormalizationBridge.canonical_admissible (orbit 196 (t-4)) b B hb)

  have hKStep : Canonical (step (orbit 196 (t-8))) k K := by
    have hTime : orbit 196 (t-7)=step (orbit 196 (t-8)) :=
      same_actual_previous_step t 8 (by decide) (by omega)
    simpa only [hTime] using hk
  have hMKRaw := same_canonical_next_columns (orbit 196 (t-8))
    m k N K hm hKStep
  have hMK : ∀ i, i<N+1 → nextColumns (columnSum m N) N i=(columnSum k K) i := by
    intro i hi
    have hMap := hMKRaw i (by omega)
    simpa only [hKN] using hMap
  have hMGrowWidth : nextWidth (columnSum m N) N=N+1 := by
    have hWidth := same_canonical_next_width (orbit 196 (t-8))
      m k N K hm hKStep
    simpa only [hKN] using hWidth
  have hMGrow : carry (columnSum m N) N=1 :=
    growing_next_width_carry_one (columnSum m N) N hmA hMGrowWidth
  have hJStep : Canonical (step (orbit 196 (t-7))) j J := by
    have hTime : orbit 196 (t-6)=step (orbit 196 (t-7)) :=
      same_actual_previous_step t 7 (by decide) (by omega)
    simpa only [hTime] using hj
  have hKJRaw := same_canonical_next_columns (orbit 196 (t-7))
    k j K J hk hJStep
  have hKJ : ∀ i, i<N+1 → nextColumns (columnSum k K) (N+1) i=(columnSum j J) i := by
    intro i hi
    have hMap := hKJRaw i (by omega)
    simpa only [hKN,hJN] using hMap
  have hKNGWidth : nextWidth (columnSum k K) (N+1)=N+1 := by
    have hWidth := same_canonical_next_width (orbit 196 (t-7))
      k j K J hk hJStep
    simpa only [hKN,hJN] using hWidth
  have hKNG : carry (columnSum k K) (N+1)=0 :=
    equal_next_width_carry_zero (columnSum k K) (N+1) hKNGWidth
  have hCStep : Canonical (step (orbit 196 (t-6))) c C := by
    have hTime : orbit 196 (t-5)=step (orbit 196 (t-6)) :=
      same_actual_previous_step t 6 (by decide) (by omega)
    simpa only [hTime] using hc
  have hJCRaw := same_canonical_next_columns (orbit 196 (t-6))
    j c J C hj hCStep
  have hJC : ∀ i, i<N+1 → nextColumns (columnSum j J) (N+1) i=(columnSum c C) i := by
    intro i hi
    have hMap := hJCRaw i (by omega)
    simpa only [hJN,hCN] using hMap
  have hJNGWidth : nextWidth (columnSum j J) (N+1)=N+1 := by
    have hWidth := same_canonical_next_width (orbit 196 (t-6))
      j c J C hj hCStep
    simpa only [hJN,hCN] using hWidth
  have hJNG : carry (columnSum j J) (N+1)=0 :=
    equal_next_width_carry_zero (columnSum j J) (N+1) hJNGWidth
  have hBStep : Canonical (step (orbit 196 (t-5))) b B := by
    have hTime : orbit 196 (t-4)=step (orbit 196 (t-5)) :=
      same_actual_previous_step t 5 (by decide) (by omega)
    simpa only [hTime] using hb
  have hCBRaw := same_canonical_next_columns (orbit 196 (t-5))
    c b C B hc hBStep
  have hCB : ∀ i, i<N+1 → nextColumns (columnSum c C) (N+1) i=(columnSum b B) i := by
    intro i hi
    have hMap := hCBRaw i (by omega)
    simpa only [hCN,hBN] using hMap
  have hCNGWidth : nextWidth (columnSum c C) (N+1)=N+1 := by
    have hWidth := same_canonical_next_width (orbit 196 (t-5))
      c b C B hc hBStep
    simpa only [hCN,hBN] using hWidth
  have hCNG : carry (columnSum c C) (N+1)=0 :=
    equal_next_width_carry_zero (columnSum c C) (N+1) hCNGWidth
  have hFStep : Canonical (step (orbit 196 (t-4))) f U := by
    have hTime : orbit 196 (t-3)=step (orbit 196 (t-4)) :=
      same_actual_previous_step t 4 (by decide) (by omega)
    simpa only [hTime] using hf
  have hBFRaw := same_canonical_next_columns (orbit 196 (t-4))
    b f B U hb hFStep
  have hBF : ∀ i, i<N+1 → nextColumns (columnSum b B) (N+1) i=(columnSum f U) i := by
    intro i hi
    have hMap := hBFRaw i (by omega)
    simpa only [hBN,hUN] using hMap
  have hBNGWidth : nextWidth (columnSum b B) (N+1)=N+1 := by
    have hWidth := same_canonical_next_width (orbit 196 (t-4))
      b f B U hb hFStep
    simpa only [hBN,hUN] using hWidth
  have hBNG : carry (columnSum b B) (N+1)=0 :=
    equal_next_width_carry_zero (columnSum b B) (N+1) hBNGWidth

  -- hParent is the complete f100 result; this is its inherited OlderForks component.
  have hOldestForks := hParent.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hr6 hD5 hThird
  obtain ⟨_hAFifth,_hEFifth,j0,k0,J0,K0,_hOldJK,m0,N0,
    hm0,_hOldKN,_hOldLN,hOldN,_hOldL,hOldest0,_hOldTail⟩ := hOldestForks
  change [columnSum m0 N0 0,columnSum m0 N0 1,columnSum m0 N0 2,
    columnSum m0 N0 3,columnSum m0 N0 4] ∈
    [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] at hOldest0
  have hOldMOuter : columnSum m0 N0 0=10 := by
    simp only [List.mem_cons,List.mem_singleton] at hOldest0
    rcases hOldest0 with h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h
    all_goals
      simpa using congrArg (fun xs : List Nat => xs.getD 0 0) h
  obtain ⟨hSameMWidth,hSameMColumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t-8)) m0 m N0 N hm0 hm
  have hMOuter : columnSum m N 0=10 :=
    (hSameMColumns 0 (by omega)).symm.trans hOldMOuter

  have hEight := hExisting.1.1.1.2.2.2.2 hAtEight
  have hTen := hEight.2.2.2 hF8Ten
  obtain ⟨hKFive,_hMChoice,hMExact,_hNinePhase,hOldTight,hOldRemaining,_hOldEighteen⟩ := hTen
  obtain ⟨_hK8,_hJ8,_hC8,_hB8,hF8,
    hLK9,hLJ9,hLC9,hLB9,hBK9,hBJ9⟩ := hEight.1
  have hCBack9 : backCarry (columnSum c C) (N+1) 9=0 := by omega
  have hBBack9 : backCarry (columnSum b B) (N+1) 9=0 := by omega
  have hLow9 :
      carry (columnSum k K) 9=0 ∧ carry (columnSum j J) 9=1 ∧
      carry (columnSum c C) 9=0 ∧ carry (columnSum b B) 9=1 :=
    ⟨hLK9,hLJ9,hLC9,hLB9⟩
  have hBack9 :
      backCarry (columnSum k K) (N+1) 9=0 ∧
      backCarry (columnSum j J) (N+1) 9=1 ∧
      backCarry (columnSum c C) (N+1) 9=0 ∧
      backCarry (columnSum b B) (N+1) 9=0 :=
    ⟨hBK9,hBJ9,hCBack9,hBBack9⟩
  have hMatched :
      columnSum m N 9=columnSum k K 9+9*backCarry (columnSum m N) N 9 := by omega

  have hPorts :=
    GroupThreeCutEightMatchedFollowing.matched_seven_eight_following_ports
      (columnSum m N) (columnSum k K) (columnSum j J)
      (columnSum c C) (columnSum b B) (columnSum f U) N 9
      hmA hkA hjA hcA hbA (by omega)
      hMGrow hKNG hJNG hCNG hBNG (hMK 10 (by omega))
      hKJ hJC hCB (hBF 9 (by omega)) hLow9 hBack9 hKFive hMatched
      (hBF 10 (by omega)) (by omega) hMK
  have hSmall := hPorts.1.2.1 (by omega)
  obtain ⟨_hK10,_hM9,_hMBack9,hM10,_hMLow10,hMLow11,
    _hMBack10,hMBack11,_hUnmatched10⟩ := hSmall
  obtain ⟨_hJ10,hKLow11,hJLow11,hKBack11⟩ := hPorts.2.1 (by omega)
  obtain ⟨_hC10,_hB10,_hF10,hCLow11,hBLow11,
    hJBack11,hCBack11,hBBack11⟩ := hPorts.2.2.2 hF9Eight
  have hLow11 :
      carry (columnSum k K) 11=0 ∧ carry (columnSum j J) 11=1 ∧
      carry (columnSum c C) 11=0 ∧ carry (columnSum b B) 11=0 :=
    ⟨hKLow11,hJLow11,hCLow11,hBLow11⟩
  have hBack11 :
      backCarry (columnSum k K) (N+1) 11=1 ∧
      backCarry (columnSum j J) (N+1) 11=0 ∧
      backCarry (columnSum c C) (N+1) 11=1 ∧
      backCarry (columnSum b B) (N+1) 11=1 :=
    ⟨hKBack11,hJBack11,hCBack11,hBBack11⟩
  have hFinite :=
    GroupThreeSmallFollowingNineCorridor.small_following_nine_corridor_first_exit_of_nongrowth
      (columnSum m N) (columnSum k K) (columnSum j J)
      (columnSum c C) (columnSum b B) (columnSum f U) N 11
      hmA hkA hjA hcA hbA (by decide) (by omega)
      hMGrow hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF
      hM10 hMLow11 hMBack11 hLow11 hBack11
  -- hFinite contains the complete earlier six-row/carry interval and all five terminal families.
  -- Its new existential cut is a corridor exit, not the original matchedStop.
