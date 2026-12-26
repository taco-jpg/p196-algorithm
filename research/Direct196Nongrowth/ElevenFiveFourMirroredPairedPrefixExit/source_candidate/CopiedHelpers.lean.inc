private theorem exit_not_nine (v : Nat)
    (h : v=10 ∨ v=11 ∨ v=14) : v≠9 := by
  omega

private theorem rank_drops_two (selected k d : Nat)
    (hSize : selected-(k+1)=d) (hNext : k+3≤selected) :
    selected-((k+2)+1)<d := by
  omega

private theorem shifted_pair_index (k n : Nat) :
    k+2*(n+1)=(k+2)+2*n := by
  omega

private theorem advance_start (start k : Nat)
    (h : start≤k+1) : start≤(k+2)+1 := by
  omega

private theorem previous_pair_before_selected (k selected : Nat)
    (h : k+3≤selected) : k+2<selected := by
  omega

private theorem strictly_before (p selected : Nat)
    (h : p≤selected) (hne : p≠selected) : p<selected := by
  omega

private theorem beyond_two_columns (k j : Nat)
    (hj : k<j) (hFirst : j≠k+1) (hSecond : j≠k+2) :
    k+2<j := by
  omega

private theorem empty_initial_interval (k j : Nat)
    (hLower : k<j) (hUpper : j<k+1) : False := by
  omega

private theorem two_nine_columns_before_selected (Q : Nat → Nat)
    (p selected : Nat) (hBefore : p≤selected)
    (hExit : Q selected≠9) (hFirst : Q p=9)
    (hSecond : Q (p+1)=9) : p+2≤selected := by
  have hFirstNe : p≠selected := by
    intro hEqual
    apply hExit
    simpa only [hEqual] using hFirst
  have hSecondNe : p+1≠selected := by
    intro hEqual
    apply hExit
    simpa only [hEqual] using hSecond
  omega

private theorem pair_supplies_next_frame
    (e u : Nat → Nat) (E L k : Nat)
    (hPair : MirroredPairProfile e u E L k) :
    MirroredNinePoint u L (k+1) ∧ MirroredNinePoint u L (k+2) ∧
    MirroredPairFrame e u E L (k+2) := by
  have hFirst : MirroredNinePoint u L (k+1) := hPair.1
  obtain ⟨hSecond,_hPreviousBound,_hBackBound,_hInnerBound,_hLowBound,
    _hGrowth,_hBalance,hValue,hLow,_hCases⟩ := hPair.2.2
  have hSecondPoint : MirroredNinePoint u L (k+2) := hSecond
  obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := hSecond
  exact ⟨hFirst,hSecondPoint,hValue,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩

