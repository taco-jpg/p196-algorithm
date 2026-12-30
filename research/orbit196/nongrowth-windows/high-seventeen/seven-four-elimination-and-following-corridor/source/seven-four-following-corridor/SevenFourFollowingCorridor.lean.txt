import P196.Direct196Nongrowth.OlderHighAdjacentBounds

/-!
SOURCE_ONLY_UNCOMPILED. Exact following corridor for the surviving seven/four branch. Two SAME nongrowing maps with lowerDU00/reflectedDUR100 force D10..12 and U<=4. Three SAME growing maps after F/A/E1/8/16 then force the correlated six F/A/E/D rows. The accepted matched-previous bound is reused directly for A<=11; no new guard, original196 occurrence or global closure is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.SevenFourFollowingCorridor

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)


private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he


private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he


private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

private theorem narrow_zero_back_small
    (u r un ub rb : Nat)
    (_hUB : ub≤1) (_hRB : rb≤1)
    (_hLo : 10*un≤u) (_hHi : u≤10*un+9)
    (_hUBack : u+ub≤9) (_hRBack : r+rb≤9)
    (_hEq : r+10*un=2*u+ub) :
    u≤4 ∧ un=0 ∧ r≤9 ∧ r=2*u+ub := by
  omega

private theorem narrow_high_to_four
    (d u dn db : Nat)
    (_hD : d≤18) (_hU : u≤4) (_hDN : dn≤1) (_hDB : db≤1)
    (_hLo : 10*dn≤d) (_hHi : d≤10*dn+9)
    (_hBack : 10≤d+db)
    (_hEq : u+10*(dn+1)=2*d+db) :
    10≤d ∧ d≤12 ∧ dn=1 ∧ u+20=2*d+db := by
  omega

private theorem narrow_a_e_lower_eight
    (a e an ab abn : Nat)
    (_hA : a≤11) (_hAN : an≤1) (_hAB : ab≤1)
    (_hLo : 10*an≤a) (_hHi : a≤10*an+9)
    (_hBackHi : a+abn≤10*ab+9)
    (_hEq : e+10*an=a+8+ab) :
    8≤e := by
  omega

private theorem narrow_e_ten_twelve
    (e d en eb ebn : Nat)
    (_hE : e≤18) (_hEL : 8≤e) (_hD : 10≤d ∧ d≤12)
    (_hEN : en≤1) (_hEB : eb≤1) (_hEBN : ebn≤1)
    (_hLo : 10*en≤e+1) (_hHi : e+1≤10*en+9)
    (_hBackLo : 10*eb≤e+ebn) (_hBackHi : e+ebn≤10*eb+9)
    (_hEq : d+10*(en+1)=e+16+1+eb) :
    en=1 ∧ eb=1 ∧ e=d+2 ∧ 12≤e ∧ e≤14 := by
  omega

private theorem narrow_a_four_six
    (a e an ab abn : Nat)
    (_hA : a≤11) (_hE : 12≤e ∧ e≤14)
    (_hAN : an≤1) (_hAB : ab≤1) (_hABN : abn≤1)
    (_hLo : 10*an≤a) (_hHi : a≤10*an+9)
    (_hBackLo : 10*ab≤a+abn) (_hBackHi : a+abn≤10*ab+9)
    (_hEq : e+10*an=a+8+ab) :
    an=0 ∧ ab=0 ∧ 4≤a ∧ a≤6 ∧ e=a+8 := by
  omega

private theorem narrow_f_three_five
    (f a fn fb fbn : Nat)
    (_hF : f≤18) (_hA : 4≤a ∧ a≤6)
    (_hFN : fn≤1) (_hFB : fb≤1) (_hFBN : fbn≤1)
    (_hLo : 10*fn≤f) (_hHi : f≤10*fn+9)
    (_hBackLo : 10*fb≤f+fbn) (_hBackHi : f+fbn≤10*fb+9)
    (_hEq : a+10*fn=f+1+fb) :
    fn=fb ∧ f+1=a+9*fb ∧
    ((3≤f ∧ f≤5 ∧ fb=0 ∧ fn=0) ∨
     (12≤f ∧ f≤14 ∧ fb=1 ∧ fn=1)) := by
  omega

private theorem narrow_shift_eight_two
    (a e d : Nat) (_hED : e=d+2) (_hEA : e=a+8) :
    a+6=d := by
  omega

theorem two_nongrowing_one_zero_zero_bounds
    (d u r : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hi : i<N) (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hLow : carry d i=0 ∧ carry u i=0)
    (hBack : backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=0) :
    10≤d i ∧ d i≤12 ∧ carry d (i+1)=1 ∧
    u i≤4 ∧ carry u (i+1)=0 ∧ r i≤9 ∧
    u i+20=2*d i+backCarry d N (i+1) ∧
    r i=2*u i+backCarry u N (i+1) := by
  rcases hLow with ⟨hDL,hUL⟩
  rcases hBack with ⟨hDB,hUB,hRB⟩
  have hDCol := column_constraints d N i hd hi
  have hUCol := column_constraints u N i hu hi
  have hRCol := column_constraints r N i hr hi
  have eD := nongrowing_balance d N i hd hi hDNG
  have eU := nongrowing_balance u N i hu hi hUNG
  rw [hDU,hDL,hDB] at eD
  rw [hUR,hUL,hUB] at eU
  have uLo : 10*carry u (i+1)≤u i := by
    simpa only [hUL,Nat.add_zero] using hUCol.2.2.2.2.2.1
  have uHi : u i≤10*carry u (i+1)+9 := by
    simpa only [hUL,Nat.add_zero] using hUCol.2.2.2.2.2.2.1
  have uBack : u i+backCarry u N (i+1)≤9 := by
    simpa only [hUB,Nat.mul_zero,Nat.zero_add] using hUCol.2.2.2.2.2.2.2.2
  have rBack : r i+backCarry r N (i+1)≤9 := by
    simpa only [hRB,Nat.mul_zero,Nat.zero_add] using hRCol.2.2.2.2.2.2.2.2
  have eU' : r i+10*carry u (i+1)=2*u i+backCarry u N (i+1) := by
    simpa only [Nat.add_zero] using eU
  have uRow := narrow_zero_back_small
    (u i) (r i) (carry u (i+1)) (backCarry u N (i+1)) (backCarry r N (i+1))
    hUCol.2.2.2.2.1 hRCol.2.2.2.2.1 uLo uHi uBack rBack eU'
  have dLo : 10*carry d (i+1)≤d i := by
    simpa only [hDL,Nat.add_zero] using hDCol.2.2.2.2.2.1
  have dHi : d i≤10*carry d (i+1)+9 := by
    simpa only [hDL,Nat.add_zero] using hDCol.2.2.2.2.2.2.1
  have dBack : 10≤d i+backCarry d N (i+1) := by
    simpa only [hDB,Nat.mul_one] using hDCol.2.2.2.2.2.2.2.1
  have eD' : u i+10*(carry d (i+1)+1)=2*d i+backCarry d N (i+1) := by
    simpa only [Nat.add_zero] using eD
  have dRow := narrow_high_to_four
    (d i) (u i) (carry d (i+1)) (backCarry d N (i+1))
    hDCol.1 uRow.1 hDCol.2.2.1 hDCol.2.2.2.2.1 dLo dHi dBack eD'
  exact ⟨dRow.1,dRow.2.1,dRow.2.2.1,uRow.1,uRow.2.1,uRow.2.2.1,
    dRow.2.2.2,uRow.2.2.2⟩

theorem three_growing_one_eight_sixteen_corridor
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a) (he : Admissible (N+2) e)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1) (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrevious : f (i-1)=1 ∧ a (i-1)=8 ∧ e (i-1)=16)
    (hLow : carry f i=0 ∧ carry a i=0 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=0 ∧
      backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1)
    (hD : 10≤d i ∧ d i≤12) :
    4≤a i ∧ a i≤6 ∧ a i+6=d i ∧ e i=d i+2 ∧
    backCarry a (N+1) i=0 ∧ carry a (i+1)=0 ∧
    backCarry e (N+2) i=1 ∧ carry e (i+1)=1 ∧
    carry f (i+1)=backCarry f N i ∧
    f i+1=a i+9*backCarry f N i ∧
    ((3≤f i ∧ f i≤5 ∧ backCarry f N i=0 ∧ carry f (i+1)=0) ∨
     (12≤f i ∧ f i≤14 ∧ backCarry f N i=1 ∧ carry f (i+1)=1)) := by
  rcases hPrevious with ⟨hFP,hAP,hEP⟩
  rcases hLow with ⟨hFL,hAL,hEL⟩
  rcases hBackPrevious with ⟨hFB,hAB,hEB⟩
  have hAN : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)
  have hEN : i<N+2 := Nat.lt_trans hAN (Nat.lt_succ_self (N+1))
  have hPrev : i-1+1=i := Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)
  have hMatched : f (i-1)≤1+9*backCarry f N (i-1) := by
    simpa only [hFP,hFB,Nat.mul_zero,Nat.add_zero] using (Nat.le_refl 1)
  have hNextA :=
    P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_next_bound_of_matched_previous
      f a N (i-1) 1 hf hFG
      (by simpa only [hPrev] using hFA)
      (by simpa only [hPrev] using hi) hMatched
  have aBound : a i≤11 := by
    simpa only [hPrev,hFB,Nat.add_zero] using hNextA
  have hFCol := column_constraints f N i hf hi
  have hACol := column_constraints a (N+1) i ha hAN
  have hECol := column_constraints e (N+2) i he hEN
  have eF := growing_balance f N i hf hi0 hi hFG
  have eA := growing_balance a (N+1) i ha hi0 hAN hAG
  have eE := growing_balance e (N+2) i he hi0 hEN hEG
  rw [hFA,hFP,hFL,hFB] at eF
  rw [hAE,hAP,hAL,hAB] at eA
  rw [hED,hEP,hEL,hEB] at eE
  have eF' : a i+10*carry f (i+1)=f i+1+backCarry f N i := by
    simpa only [Nat.add_zero] using eF
  have eA' : e i+10*carry a (i+1)=a i+8+backCarry a (N+1) i := by
    simpa only [Nat.add_zero] using eA
  have fLo : 10*carry f (i+1)≤f i := by
    simpa only [hFL,Nat.add_zero] using hFCol.2.2.2.2.2.1
  have fHi : f i≤10*carry f (i+1)+9 := by
    simpa only [hFL,Nat.add_zero] using hFCol.2.2.2.2.2.2.1
  have aLo : 10*carry a (i+1)≤a i := by
    simpa only [hAL,Nat.add_zero] using hACol.2.2.2.2.2.1
  have aHi : a i≤10*carry a (i+1)+9 := by
    simpa only [hAL,Nat.add_zero] using hACol.2.2.2.2.2.2.1
  have eLo : 10*carry e (i+1)≤e i+1 := by
    simpa only [hEL] using hECol.2.2.2.2.2.1
  have eHi : e i+1≤10*carry e (i+1)+9 := by
    simpa only [hEL] using hECol.2.2.2.2.2.2.1
  have eLower := narrow_a_e_lower_eight
    (a i) (e i) (carry a (i+1)) (backCarry a (N+1) i) (backCarry a (N+1) (i+1))
    aBound hACol.2.2.1 hACol.2.2.2.1 aLo aHi hACol.2.2.2.2.2.2.2.2 eA'
  have eRow := narrow_e_ten_twelve
    (e i) (d i) (carry e (i+1)) (backCarry e (N+2) i) (backCarry e (N+2) (i+1))
    hECol.1 eLower hD hECol.2.2.1 hECol.2.2.2.1 hECol.2.2.2.2.1
    eLo eHi hECol.2.2.2.2.2.2.2.1 hECol.2.2.2.2.2.2.2.2 eE
  have aRow := narrow_a_four_six
    (a i) (e i) (carry a (i+1)) (backCarry a (N+1) i) (backCarry a (N+1) (i+1))
    aBound ⟨eRow.2.2.2.1,eRow.2.2.2.2⟩
    hACol.2.2.1 hACol.2.2.2.1 hACol.2.2.2.2.1 aLo aHi
    hACol.2.2.2.2.2.2.2.1 hACol.2.2.2.2.2.2.2.2 eA'
  have fRow := narrow_f_three_five
    (f i) (a i) (carry f (i+1)) (backCarry f N i) (backCarry f N (i+1))
    hFCol.1 ⟨aRow.2.2.1,aRow.2.2.2.1⟩
    hFCol.2.2.1 hFCol.2.2.2.1 hFCol.2.2.2.2.1 fLo fHi
    hFCol.2.2.2.2.2.2.2.1 hFCol.2.2.2.2.2.2.2.2 eF'
  have aShift := narrow_shift_eight_two
    (a i) (e i) (d i) eRow.2.2.1 aRow.2.2.2.2
  exact ⟨aRow.2.2.1,aRow.2.2.2.1,aShift,eRow.2.2.1,aRow.2.1,aRow.1,
    eRow.2.1,eRow.1,fRow.1,fRow.2.1,fRow.2.2⟩

#print axioms two_nongrowing_one_zero_zero_bounds
#print axioms three_growing_one_eight_sixteen_corridor
end P196.Direct196Nongrowth.SevenFourFollowingCorridor
