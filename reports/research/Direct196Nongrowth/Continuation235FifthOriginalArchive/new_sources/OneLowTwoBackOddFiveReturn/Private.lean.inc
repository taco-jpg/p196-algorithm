private theorem five_ten_row (x t r q eta theta phi : Nat)
    (h : OddFiveTerminalRows x t r q eta theta phi) (hx : x=10) :
    t=1 ∧ r=4 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 := by
  rcases h with h | h | h | h
  · exact h.2
  all_goals omega

private theorem six_previous_upper (value digit alpha beta : Nat)
    (hDigit : digit≤9) (hBeta : beta≤1)
    (hGrowth : value+10*alpha=digit+(6+9*alpha)+beta) : value≤16 := by
  omega

private theorem six_sixteen_mismatch (a alpha back delta lowNext digit : Nat)
    (hA : a≤18) (hAlpha : alpha≤1) (hBackBound : back≤1)
    (hDelta : delta≤1) (hDigit : digit≤9)
    (hGrowth : 16+10*alpha=digit+(6+9*alpha)+back)
    (hColumn : digit+10*lowNext=a+alpha)
    (hBack : back=(a+delta)/10) :
    alpha=0 ∧ back=1 ∧ digit=9 ∧ a=9 ∧ lowNext=0 ∧ delta=1 := by
  have hAlphaZero : alpha=0 := by omega
  have hBackOne : back=1 := by omega
  have hDigitNine : digit=9 := by omega
  have hANine : a=9 := by omega
  have hLowZero : lowNext=0 := by omega
  rw [hANine] at hBack
  exact ⟨hAlphaZero,hBackOne,hDigitNine,hANine,hLowZero,by omega⟩

private theorem smaller_selected_distance (p n selected : Nat)
    (hPN : p<n) (hN : n≤selected) : selected-n<selected-p := by omega

private theorem following_five_of_successor
    (e u : Nat → Nat) (E L p selected : Nat)
    (h : OddTerminalSuccessor e u E L p selected) (hFive : u p=5) :
    OddFiveTerminalFollowing e u E L p selected := by
  obtain ⟨_hIncoming,_hStrict,_hLe,_hRoom,_hRank,hRows⟩ := h
  rcases hRows with hFour | hFiveRows | hSix
  · exact False.elim ((by decide : (5:Nat)≠4) (hFive.symm.trans hFour.1))
  · exact hFiveRows
  · exact False.elim ((by decide : (5:Nat)≠6) (hFive.symm.trans hSix.1))
