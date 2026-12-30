import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Conditional current-column transport through three growing and two nongrowing SAME maps. No guard, Q/S frame, older K map, actual orbit, or global exclusion is assumed or asserted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.MatchedEightCurrentPorts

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

private theorem narrow_high_back
    (q qb qbn : Nat) (_hQ : q=17 ∨ q=18)
    (_hQB : qb≤1) (_hHi : q+qbn≤10*qb+9) :
    qb=1 := by
  rcases _hQ with hSeventeen | hEighteen <;> omega

private theorem matched_eight_lower
    (f a h fn fb : Nat)
    (_hF : f≤18) (_hA : a≤18) (_hH : h≤1)
    (_hFN : fn≤1) (_hFB : fb≤1)
    (_hLo : 10*fn≤f+h)
    (_hEq : a+10*(fn+h)=f+(8+9*h)+h+fb) :
    7≤a := by
  have hCases : h=0 ∨ h=1 := by omega
  rcases hCases with hZero | hOne <;> omega

private theorem eleven_after_large_current
    (a e an ab : Nat)
    (_hA : 7≤a ∧ a≤18) (_hE : e≤18)
    (_hAN : an≤1) (_hAB : ab≤1)
    (_hLo : 10*an≤a+1) (_hHi : a+1≤10*an+9)
    (_hEq : e+10*(an+1)=a+11+1+ab) :
    an=1 ∧ 1≤e ∧ e≤11 := by
  have hCases : an=0 ∨ an=1 := by omega
  rcases hCases with hZero | hOne <;> omega

private theorem six_after_small_current
    (e d en eb ebn : Nat)
    (_hE : 1≤e ∧ e≤11) (_hD : d≤18)
    (_hEN : en≤1) (_hEB : eb≤1) (_hEBN : ebn≤1)
    (_hLo : 10*en≤e) (_hHi : e≤10*en+9)
    (_hBackLo : 10*eb≤e+ebn) (_hBackHi : e+ebn≤10*eb+9)
    (_hEq : d+10*en=e+6+eb) :
    7≤d ∧ (d=9 → e=3 ∧ en=0 ∧ eb=0) := by
  have hENCases : en=0 ∨ en=1 := by omega
  have hEBCases : eb=0 ∨ eb=1 := by omega
  constructor
  · rcases hENCases with hENZero | hENOne <;>
      rcases hEBCases with hEBZero | hEBOne <;> omega
  · intro hNine
    rcases hENCases with hENZero | hENOne <;>
      rcases hEBCases with hEBZero | hEBOne <;> omega

private theorem zero_zero_after_seven_nines
    (d u dn dbn ubn : Nat)
    (_hD : 7≤d ∧ d≤18) (_hU : u≤18)
    (_hDN : dn≤1) (_hDBN : dbn≤1) (_hUBN : ubn≤1)
    (_hBackD : d+dbn≤9) (_hBackU : u+ubn≤9)
    (_hLo : 10*dn≤d+1) (_hHi : d+1≤10*dn+9)
    (_hEq : u+10*dn=2*d+1+dbn) :
    d=9 ∧ u=9 ∧ dn=1 ∧ dbn=0 := by
  have hCases : dn=0 ∨ dn=1 := by omega
  rcases hCases with hZero | hOne <;> omega

private theorem nine_zero_image
    (r un ubn : Nat)
    (_hR : r≤18) (_hUN : un≤1) (_hUBN : ubn≤1)
    (_hLo : 10*un≤9)
    (_hEq : r+10*un=18+ubn) :
    un=0 ∧ ubn=0 ∧ r=18 := by
  omega

theorem matched_eight_current_ports
    (f a e d u r : Nat → Nat) (N i h : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hu : Admissible (N+3) u) (hr : Admissible (N+3) r)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hDNG : carry d (N+3)=0) (hUNG : carry u (N+3)=0)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hDU : nextColumns d (N+3) i=u i)
    (hUR : nextColumns u (N+3) i=r i)
    (hPrev : f (i-1)=8+9*h ∧ a (i-1)=11 ∧ e (i-1)=6)
    (hGrowLow : carry f i=h ∧ carry a i=1 ∧ carry e i=0)
    (hGrowBackPrevious : backCarry f N (i-1)=h ∧
      backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=0)
    (hLow : carry d i=1 ∧ carry u i=0)
    (hBack : backCarry d (N+3) i=0 ∧ backCarry u (N+3) i=0) :
    e i=3 ∧ d i=9 ∧ u i=9 ∧ r i=18 ∧
    carry e (i+1)=0 ∧ backCarry e (N+2) i=0 ∧
    carry d (i+1)=1 ∧ carry u (i+1)=0 ∧
    backCarry d (N+3) (i+1)=0 ∧
    backCarry u (N+3) (i+1)=0 ∧ backCarry r (N+3) i=1 := by
  rcases hPrev with ⟨hFP,hAP,hEP⟩
  rcases hGrowLow with ⟨hFL,hAL,hEL⟩
  rcases hGrowBackPrevious with ⟨hFBP,hABP,hEBP⟩
  rcases hLow with ⟨hDL,hUL⟩
  rcases hBack with ⟨hDB,hUB⟩
  have hAi : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)
  have hEi : i<N+2 := Nat.lt_trans hAi (Nat.lt_succ_self (N+1))
  have hDi : i<N+3 := Nat.lt_trans hEi (Nat.lt_succ_self (N+2))
  have hFCol := column_constraints f N i hf hi
  have hACol := column_constraints a (N+1) i ha hAi
  have hECol := column_constraints e (N+2) i he hEi
  have hDCol := column_constraints d (N+3) i hd hDi
  have hUCol := column_constraints u (N+3) i hu hDi
  have hRCol := column_constraints r (N+3) i hr hDi
  have hFBalance := growing_balance f N i hf hi0 hi hFG
  have hABalance := growing_balance a (N+1) i ha hi0 hAi hAG
  have hEBalance := growing_balance e (N+2) i he hi0 hEi hEG
  have hDBalance := nongrowing_balance d (N+3) i hd hDi hDNG
  have hUBalance := nongrowing_balance u (N+3) i hu hDi hUNG
  have hH : h≤1 := by
    simpa only [hFL] using hFCol.2.1
  have hFLo : 10*carry f (i+1)≤f i+h := by
    simpa only [hFL] using hFCol.2.2.2.2.2.1
  have eF : a i+10*(carry f (i+1)+h)=f i+(8+9*h)+h+backCarry f N i := by
    simpa only [hFA,hFP,hFL,hFBP] using hFBalance
  have hALower := matched_eight_lower
    (f i) (a i) h (carry f (i+1)) (backCarry f N i)
    hFCol.1 hACol.1 hH hFCol.2.2.1 hFCol.2.2.2.1 hFLo eF
  have hARange : 7≤a i ∧ a i≤18 := ⟨hALower,hACol.1⟩
  have hALo : 10*carry a (i+1)≤a i+1 := by
    simpa only [hAL] using hACol.2.2.2.2.2.1
  have hAHi : a i+1≤10*carry a (i+1)+9 := by
    simpa only [hAL] using hACol.2.2.2.2.2.2.1
  have eA : e i+10*(carry a (i+1)+1)=a i+11+1+backCarry a (N+1) i := by
    simpa only [hAE,hAP,hAL,hABP] using hABalance
  have aRow := eleven_after_large_current
    (a i) (e i) (carry a (i+1)) (backCarry a (N+1) i)
    hARange hECol.1 hACol.2.2.1 hACol.2.2.2.1 hALo hAHi eA
  have hELo : 10*carry e (i+1)≤e i := by
    simpa only [hEL,Nat.add_zero] using hECol.2.2.2.2.2.1
  have hEHi : e i≤10*carry e (i+1)+9 := by
    simpa only [hEL,Nat.add_zero] using hECol.2.2.2.2.2.2.1
  have eE : d i+10*carry e (i+1)=e i+6+backCarry e (N+2) i := by
    simpa only [hED,hEP,hEL,hEBP,Nat.add_zero] using hEBalance
  have eRow := six_after_small_current
    (e i) (d i) (carry e (i+1)) (backCarry e (N+2) i)
    (backCarry e (N+2) (i+1))
    aRow.2 hDCol.1 hECol.2.2.1 hECol.2.2.2.1 hECol.2.2.2.2.1
    hELo hEHi hECol.2.2.2.2.2.2.2.1 hECol.2.2.2.2.2.2.2.2 eE
  have hDRange : 7≤d i ∧ d i≤18 := ⟨eRow.1,hDCol.1⟩
  have hDBackHi : d i+backCarry d (N+3) (i+1)≤9 := by
    simpa only [hDB,Nat.mul_zero,Nat.zero_add] using hDCol.2.2.2.2.2.2.2.2
  have hUBackHi : u i+backCarry u (N+3) (i+1)≤9 := by
    simpa only [hUB,Nat.mul_zero,Nat.zero_add] using hUCol.2.2.2.2.2.2.2.2
  have hDLo : 10*carry d (i+1)≤d i+1 := by
    simpa only [hDL] using hDCol.2.2.2.2.2.1
  have hDHi : d i+1≤10*carry d (i+1)+9 := by
    simpa only [hDL] using hDCol.2.2.2.2.2.2.1
  have eD : u i+10*carry d (i+1)=2*d i+1+backCarry d (N+3) (i+1) := by
    simpa only [hDU,hDL,hDB,Nat.add_zero] using hDBalance
  have dRow := zero_zero_after_seven_nines
    (d i) (u i) (carry d (i+1)) (backCarry d (N+3) (i+1))
    (backCarry u (N+3) (i+1))
    hDRange hUCol.1 hDCol.2.2.1 hDCol.2.2.2.2.1 hUCol.2.2.2.2.1
    hDBackHi hUBackHi hDLo hDHi eD
  have eExact := eRow.2 dRow.1
  have hULo : 10*carry u (i+1)≤9 := by
    simpa only [hUL,dRow.2.1,Nat.add_zero] using hUCol.2.2.2.2.2.1
  have eU : r i+10*carry u (i+1)=18+backCarry u (N+3) (i+1) := by
    simpa only [hUR,hUL,hUB,dRow.2.1,Nat.add_zero] using hUBalance
  have uRow := nine_zero_image
    (r i) (carry u (i+1)) (backCarry u (N+3) (i+1))
    hRCol.1 hUCol.2.2.1 hUCol.2.2.2.2.1 hULo eU
  have hRHigh : r i=17 ∨ r i=18 := Or.inr uRow.2.2
  have hRBack := narrow_high_back
    (r i) (backCarry r (N+3) i) (backCarry r (N+3) (i+1))
    hRHigh hRCol.2.2.2.1 hRCol.2.2.2.2.2.2.2.2
  exact ⟨eExact.1,dRow.1,dRow.2.1,uRow.2.2,eExact.2.1,eExact.2.2,
    dRow.2.2.1,uRow.1,dRow.2.2.2,uRow.2.1,hRBack⟩

#print axioms matched_eight_current_ports

end P196.Direct196Nongrowth.MatchedEightCurrentPorts
