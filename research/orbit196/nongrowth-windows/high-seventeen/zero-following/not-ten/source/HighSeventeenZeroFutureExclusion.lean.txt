import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
A zero column in the SAME three-nongrowth/growth future history cannot be
followed by column10 under the retained high17 predecessor and residue guard.
The proof uses the two next-column maps; no global orbit or zero-arm
impossibility is claimed. All arithmetic solvers receive small scalar inputs.
-/
namespace P196.Direct196Nongrowth.HighSeventeenZeroFutureExclusion

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_nongrowing_index (N i : Nat) :
    N-1-i=N-(i+1) := by omega

private theorem scalar_growing_index (N i : Nat)
    (hi : 0<i) (hIN : i<N) : N-i+1=N-(i-1) := by omega

private theorem back_bit (w : Nat → Nat) (N j : Nat)
    (hw : Admissible N w) : backCarry w N j≤1 :=
  carry_bounded w N hw.2.2.1 (N-j) (Nat.sub_le _ _)

private theorem nongrowing_balance (w : Nat → Nat) (N j : Nat)
    (hw : Admissible N w) (hj : j<N) (hNG : carry w N=0) :
    nextColumns w N j+10*(carry w (j+1)+backCarry w N j)=
      2*w j+carry w j+backCarry w N (j+1) := by
  have he := next_column_no_overflow w N j hj hw.2.2.2.1 hNG
  rw [scalar_nongrowing_index N j] at he
  exact he

private theorem growing_balance (w : Nat → Nat) (N j : Nat)
    (hw : Admissible N w) (hj0 : 0<j) (hj : j<N)
    (hG : carry w N=1) :
    nextColumns w N j+10*(carry w (j+1)+backCarry w N (j-1))=
      w j+w (j-1)+carry w j+backCarry w N j := by
  have he := next_column_overflow_interior w N j hj0 hj hw.2.2.2.1 hG
  rw [scalar_growing_index N j hj0 hj] at he
  exact he

private theorem scalar_back_zero (o b c : Nat)
    (hc : c≤1) (he : o+10*b=c) : b=0 := by omega

private theorem scalar_back_ten (o b c : Nat)
    (ho : o≤9) (hc : c≤1) (he : o+10*b=10+c) : b=1 := by omega

private theorem scalar_next_from_ten (x b : Nat)
    (hb : b≤1) (he : x+20=20+b) : x≤1 := by omega

private theorem scalar_back_small (o b x c : Nat)
    (hx : x≤1) (hc : c≤1) (he : o+10*b=x+c) : b=0 := by omega

private theorem scalar_q_low (o l q b : Nat)
    (ho : o≤9) (hb : b≤1) (hq : q=9+b)
    (he : o+10*l=q+1) : l=1 := by omega

private theorem scalar_back_seventeen (o b c : Nat)
    (ho : o≤9) (hc : c≤1) (he : o+10*b=17+c) : b=1 := by omega

private theorem scalar_residue_forces_r_back (s q bR bQ : Nat)
    (hR : bR≤1) (hQ : bQ≤1) (hq : q=9+bR)
    (hs : s+20=q+17+1+bQ)
    (hResidue : s%5≠2 ∧ s%5≠3) : bR=1 := by
  have hCases : s=7 ∨ s=8 ∨ s=9 := by omega
  rcases hCases with hSeven | hEight | hNine
  · exact False.elim (hResidue.1
      (by simpa only [hSeven] using (show (7 : Nat)%5=2 from rfl)))
  · exact False.elim (hResidue.2
      (by simpa only [hEight] using (show (8 : Nat)%5=3 from rfl)))
  · omega

private theorem scalar_small_next (x y b c : Nat)
    (hx : x≤1) (hb : b≤1) (he : y+10*c=2*x+b) : y≤3 := by omega

private theorem scalar_high_impossible (x c o : Nat)
    (hx : x≤3) (hc : c≤1) (he : o+10=x+c) : False := by omega

theorem high_seventeen_zero_next_not_ten
    (d u r q s : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u)
    (hr : Admissible N r) (hq : Admissible N q)
    (hi : 0<i) (hRoom : i+1<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hRNG : carry r N=0) (hQG : carry q N=1)
    (hDU : ∀ j, j<N → nextColumns d N j=u j)
    (hUR : ∀ j, j<N → nextColumns u N j=r j)
    (hRQ : ∀ j, j<N → nextColumns r N j=q j)
    (hQS : ∀ j, j<N → nextColumns q N j=s j)
    (hQPrev : q (i-1)=17) (hDi : d i=0)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry u N i=0 ∧ backCarry r N i=0)
    (hResidue : s i%5≠2 ∧ s i%5≠3) :
    d (i+1)≠10 := by
  intro hTen
  have hIN : i<N := Nat.lt_trans (Nat.lt_succ_self i) hRoom
  have hPrevN : i-1<N := Nat.lt_of_le_of_lt (Nat.sub_le i 1) hIN
  have hPred : i-1+1=i := Nat.sub_add_cancel (Nat.succ_le_of_lt hi)
  have hDLowNext : carry d (i+1)=0 := by
    change (d i+carry d i)/10=0
    rw [hDi,hLow.1]
  have hDLowSecond : carry d ((i+1)+1)=1 := by
    change (d (i+1)+carry d (i+1))/10=1
    rw [hTen,hDLowNext]
  have hDBack : backCarry d N i=0 :=
    scalar_back_zero (backOutput d N i) (backCarry d N i)
      (backCarry d N (i+1)) (back_bit d N (i+1) hd)
      (by simpa only [hDi,Nat.zero_add] using
        (back_column_equation d N i hd.2.2.2.1 hIN))
  have hDBackNext : backCarry d N (i+1)=1 :=
    scalar_back_ten (backOutput d N (i+1)) (backCarry d N (i+1))
      (backCarry d N ((i+1)+1))
      (output_bounded d (N-1-(i+1))) (back_bit d N ((i+1)+1) hd)
      (by simpa only [hTen] using
        (back_column_equation d N (i+1) hd.2.2.2.1 hRoom))
  have hDMap := nongrowing_balance d N i hd hIN hDNG
  rw [hDU i hIN] at hDMap
  have hUi : u i=2 := by
    simpa only [hDLowNext,hDBack,hDi,hLow.1,hDBackNext,
      Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hDMap
  have hULowNext : carry u (i+1)=0 := by
    change (u i+carry u i)/10=0
    rw [hUi,hLow.2.1]
  have hDNextMap := nongrowing_balance d N (i+1) hd hRoom hDNG
  rw [hDU (i+1) hRoom] at hDNextMap
  have hUNextSmall : u (i+1)≤1 :=
    scalar_next_from_ten (u (i+1)) (backCarry d N ((i+1)+1))
      (back_bit d N ((i+1)+1) hd)
      (by simpa only [hDLowSecond,hDBackNext,hTen,hDLowNext,
        Nat.add_zero,Nat.zero_add] using hDNextMap)
  have hUNextBack : backCarry u N (i+1)=0 :=
    scalar_back_small (backOutput u N (i+1)) (backCarry u N (i+1))
      (u (i+1)) (backCarry u N ((i+1)+1)) hUNextSmall
      (back_bit u N ((i+1)+1) hu)
      (back_column_equation u N (i+1) hu.2.2.2.1 hRoom)
  have hUMap := nongrowing_balance u N i hu hIN hUNG
  rw [hUR i hIN] at hUMap
  have hRi : r i=4 := by
    simpa only [hUi,hULowNext,hBack.1,hLow.2.1,hUNextBack,
      Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hUMap
  have hRLowNext : carry r (i+1)=0 := by
    change (r i+carry r i)/10=0
    rw [hRi,hLow.2.2.1]
  have hRMap := nongrowing_balance r N i hr hIN hRNG
  rw [hRQ i hIN] at hRMap
  have hQEquation : q i=9+backCarry r N (i+1) := by
    simpa only [hRi,hRLowNext,hBack.2,hLow.2.2.1,
      Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hRMap
  have hQLowNext : carry q (i+1)=1 :=
    scalar_q_low (output q i) (carry q (i+1)) (q i)
      (backCarry r N (i+1)) (output_bounded q i)
      (back_bit r N (i+1) hr) hQEquation
      (by simpa only [hLow.2.2.2] using (column_equation q i))
  have hQBackPrev : backCarry q N (i-1)=1 :=
    scalar_back_seventeen (backOutput q N (i-1)) (backCarry q N (i-1))
      (backCarry q N i) (output_bounded q (N-1-(i-1)))
      (back_bit q N i hq)
      (by simpa only [hQPrev,hPred] using
        (back_column_equation q N (i-1) hq.2.2.2.1 hPrevN))
  have hQSMap := growing_balance q N i hq hi hIN hQG
  rw [hQS i hIN] at hQSMap
  have hSEquation : s i+20=q i+17+1+backCarry q N i := by
    simpa only [hQLowNext,hQBackPrev,hQPrev,hLow.2.2.2] using hQSMap
  have hRNextBack : backCarry r N (i+1)=1 :=
    scalar_residue_forces_r_back (s i) (q i)
      (backCarry r N (i+1)) (backCarry q N i)
      (back_bit r N (i+1) hr) (back_bit q N i hq)
      hQEquation hSEquation hResidue
  have hUNextMap := nongrowing_balance u N (i+1) hu hRoom hUNG
  rw [hUR (i+1) hRoom] at hUNextMap
  have hRNextSmall : r (i+1)≤3 :=
    scalar_small_next (u (i+1)) (r (i+1))
      (backCarry u N ((i+1)+1)) (carry u ((i+1)+1))
      hUNextSmall (back_bit u N ((i+1)+1) hu)
      (by simpa only [hULowNext,hUNextBack,Nat.add_zero] using hUNextMap)
  exact scalar_high_impossible (r (i+1)) (backCarry r N ((i+1)+1))
    (backOutput r N (i+1)) hRNextSmall (back_bit r N ((i+1)+1) hr)
    (by simpa only [hRNextBack,Nat.mul_one] using
      (back_column_equation r N (i+1) hr.2.2.2.1 hRoom))

#print axioms high_seventeen_zero_next_not_ten

end P196.Direct196Nongrowth.HighSeventeenZeroFutureExclusion
