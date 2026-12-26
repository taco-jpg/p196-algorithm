private theorem successor_room (p selected E : Nat)
    (hStrict : p<selected) (hSelected : selected<E) :
    p+1≤selected ∧ p+1<E ∧ selected-(p+1)<selected-p := by omega

private theorem five_row_range (x t r q eta theta phi : Nat)
    (h : OddFiveTerminalRows x t r q eta theta phi) : 10≤x ∧ x≤11 := by
  rcases h with h | h | h | h <;> omega

private theorem five_row_strict (x t r q eta theta phi : Nat)
    (h : OddFiveTerminalRows x t r q eta theta phi) (hQ : q=9) : x=10 := by
  rcases h with h | h | h | h <;> omega

private theorem five_row_selected (x t r q eta theta phi : Nat)
    (h : OddFiveTerminalRows x t r q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) : x=11 := by
  rcases h with h | h | h | h
  · rcases hQ with hQ | hQ | hQ <;> omega
  · exact h.1
  · exact h.1
  · exact h.1

private theorem four_offset (x : Nat) (hLower : 10≤x) (hUpper : x≤11) :
    1≤x-4 ∧ x-4≤8 ∧ x=4+(x-4) := by omega

private theorem six_row_common (x t r q eta theta phi : Nat)
    (h : OddSixTerminalRows x t r q eta theta phi) :
    x=15 ∧ t=11 ∧ r=4 ∧ eta=1 ∧ theta=1 := by
  rcases h with h | h
  all_goals exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

private theorem six_row_selected (x t r q eta theta phi : Nat)
    (h : OddSixTerminalRows x t r q eta theta phi)
    (hExit : q=10 ∨ q=11 ∨ q=14) : q=10 ∧ phi=1 := by
  rcases h with h | h
  · rcases hExit with hExit | hExit | hExit <;> omega
  · exact ⟨h.2.2.2.1,h.2.2.2.2.2.2⟩

private theorem five_previous_upper (value digit alpha beta : Nat)
    (hDigit : digit≤9) (hBeta : beta≤1)
    (hGrowth : value+10*alpha=digit+(5+9*alpha)+beta) : value≤15 := by omega

private theorem five_fifteen_mismatch
    (a alpha beta delta low digit : Nat)
    (hA : a≤18) (hAlpha : alpha≤1) (hBeta : beta≤1)
    (hDelta : delta≤1) (hDigit : digit≤9)
    (hGrowth : 15+10*alpha=digit+(5+9*alpha)+beta)
    (hColumn : digit+10*low=a+alpha)
    (hBack : beta=(a+delta)/10) :
    alpha=0 ∧ beta=1 ∧ digit=9 ∧ a=9 ∧ low=0 ∧ delta=1 := by
  have ha0 : alpha=0 := by omega
  have hb1 : beta=1 := by omega
  have hd9 : digit=9 := by omega
  have hl0 : low=0 := by omega
  have hav9 : a=9 := by omega
  have hdel1 : delta=1 := by omega
  exact ⟨ha0,hb1,hd9,hav9,hl0,hdel1⟩

private theorem mismatch_nine_upper (value digit beta : Nat)
    (hDigit : digit≤9) (hBeta : beta≤1)
    (hGrowth : value+10=digit+9+beta) : value≤9 := by omega

private theorem fourteen_not_upper_nine (x : Nat) (hLower : 14≤x) (hUpper : x≤9) :
    False := by omega

private theorem stop_after_start (i b count : Nat) (hStart : i<b) :
    i≤(b+2*count)+1 := by omega

private theorem original_start_before_m (i : Nat) : i<((i+1)+1)+1 := by omega
