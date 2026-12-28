import P196.Direct196Nongrowth.SevenThreeForwardObstruction
import P196.Direct196Nongrowth.MatchedEightCurrentPorts

/-!
SOURCE_ONLY_UNCOMPILED. The matched-eight current profile, the SAME current S guard,
and three next-column maps are incompatible. Reuses the existing matched-three
lower bound and the literal D12 zero-back upper bound; no next S guard, actual
orbit realization, or global P196 conclusion is assumed or claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.MatchedEightFutureObstruction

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

private theorem narrow_low_one_to_four
    (d u dn db : Nat) (_hU : u≤4) (_hDN : dn≤1)
    (_hLo : 10*dn≤d+1) (_hBack : d+db≤9)
    (_hEq : u+10*dn=2*d+1+db) :
    d≤1 := by
  have hCases : dn=0 ∨ dn=1 := by omega
  rcases hCases with hZero | hOne <;> omega

private theorem two_nongrowing_zero_zero_zero_small
    (d u r : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hi : i<N) (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hLow : carry d i=1 ∧ carry u i=0)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=0 ∧ backCarry r N i=0) :
    d i≤1 := by
  rcases hLow with ⟨hDL,hUL⟩
  rcases hBack with ⟨hDB,hUB,hRB⟩
  have hDCol := column_constraints d N i hd hi
  have hUCol := column_constraints u N i hu hi
  have hRCol := column_constraints r N i hr hi
  have eD := nongrowing_balance d N i hd hi hDNG
  have eU := nongrowing_balance u N i hu hi hUNG
  have uLo : 10*carry u (i+1)≤u i := by
    simpa only [hUL,Nat.add_zero] using hUCol.2.2.2.2.2.1
  have uHi : u i≤10*carry u (i+1)+9 := by
    simpa only [hUL,Nat.add_zero] using hUCol.2.2.2.2.2.2.1
  have uBack : u i+backCarry u N (i+1)≤9 := by
    simpa only [hUB,Nat.mul_zero,Nat.zero_add] using hUCol.2.2.2.2.2.2.2.2
  have rBack : r i+backCarry r N (i+1)≤9 := by
    simpa only [hRB,Nat.mul_zero,Nat.zero_add] using hRCol.2.2.2.2.2.2.2.2
  have eU' : r i+10*carry u (i+1)=2*u i+backCarry u N (i+1) := by
    simpa only [hUR,hUL,hUB,Nat.add_zero] using eU
  have uRow := narrow_zero_back_small
    (u i) (r i) (carry u (i+1)) (backCarry u N (i+1)) (backCarry r N (i+1))
    hUCol.2.2.2.2.1 hRCol.2.2.2.2.1 uLo uHi uBack rBack eU'
  have dLo : 10*carry d (i+1)≤d i+1 := by
    simpa only [hDL] using hDCol.2.2.2.2.2.1
  have dBack : d i+backCarry d N (i+1)≤9 := by
    simpa only [hDB,Nat.mul_zero,Nat.zero_add] using hDCol.2.2.2.2.2.2.2.2
  have eD' : u i+10*carry d (i+1)=2*d i+1+backCarry d N (i+1) := by
    simpa only [hDU,hDL,hDB,Nat.add_zero] using eD
  exact narrow_low_one_to_four
    (d i) (u i) (carry d (i+1)) (backCarry d N (i+1))
    uRow.1 hDCol.2.2.1 dLo dBack eD'

private theorem narrow_high_carry
    (q qn : Nat) (_hQ : q=17 ∨ q=18)
    (_hLo : 10*qn≤q+1) (_hHi : q+1≤10*qn+9) :
    qn=1 := by
  rcases _hQ with hSeventeen | hEighteen <;> omega

private theorem narrow_high_back
    (q qb qbn : Nat) (_hQ : q=17 ∨ q=18)
    (_hQB : qb≤1) (_hHi : q+qbn≤10*qb+9) :
    qb=1 := by
  rcases _hQ with hSeventeen | hEighteen <;> omega

private theorem narrow_eighteen_output
    (s : Nat) (_hEq : s+20=37) : s=17 := by
  omega

private theorem narrow_seventeen_output
    (s rb : Nat) (_hR : 17=17+rb) (_hS : s+20=36) :
    rb=0 ∧ s=16 := by
  omega

private theorem narrow_index_room
    (i N : Nat) (_hRoom : i<N) :
    i<N+3 ∧ i+1<N+2 ∧ i+1<N+3 := by
  omega

private theorem eighteen_nongrowing_ports
    (q rn rb rbn : Nat)
    (_hRBN : rbn≤1) (_hRB : rb≤1)
    (_hLo : 10*rn≤19) (_hHi : 19≤10*rn+9)
    (_hBack : 18+rbn≤10*rb+9)
    (_hEq : q+10*(rn+rb)=37+rbn) :
    rn=1 ∧ rb=1 ∧ (q=17 ∨ q=18) ∧ q=17+rbn := by
  omega

private theorem matched_eight_expanded_guard_one_excludes_seven_eight_seventeen
    (a h t : Nat)
    (hGuard : ((a) % 5 = 0 ∨
        ((a) % 5 = 1 ∧ 2 * (1+h) + (t) ≤ 5) ∨
        ((a) % 5 = 2 ∧ (1+h) = 0 ∧ (t) ≤ 1) ∨
        ((a) % 5 = 4 ∧ ((1+h) = 2 ∨ ((1+h) = 1 ∧ 1 ≤ (t)))))) :
    a≠7 ∧ a≠8 ∧ a≠17 := by
  refine ⟨?_,?_,?_⟩
  · intro hSeven
    subst a
    have hMod : 7%5=2 := by decide
    rw [hMod] at hGuard
    omega
  · intro hEight
    subst a
    have hMod : 8%5=3 := by decide
    rw [hMod] at hGuard
    omega
  · intro hSeventeen
    subst a
    have hMod : 17%5=2 := by decide
    rw [hMod] at hGuard
    omega

theorem growing_three_and_zero_back_next_impossible
    (e d u r : Nat → Nat) (L i : Nat)
    (he : Admissible L e) (hd : Admissible (L+1) d)
    (hu : Admissible (L+1) u) (hr : Admissible (L+1) r)
    (hRoom : i+1<L)
    (hEG : carry e L=1)
    (hDNG : carry d (L+1)=0) (hUNG : carry u (L+1)=0)
    (hED : nextColumns e L (i+1)=d (i+1))
    (hDU : nextColumns d (L+1) (i+1)=u (i+1))
    (hUR : nextColumns u (L+1) (i+1)=r (i+1))
    (hFrame : e i=3 ∧ carry e (i+1)=0 ∧ backCarry e L i=0)
    (hNextLow : carry d (i+1)=1 ∧ carry u (i+1)=0)
    (hNextBack : backCarry d (L+1) (i+1)=0 ∧
      backCarry u (L+1) (i+1)=0 ∧ backCarry r (L+1) (i+1)=0) :
    False := by
  have hi0 : 0<i+1 := by omega
  have hDNextRoom : i+1<L+1 := Nat.lt_trans hRoom (Nat.lt_succ_self L)
  have hMatched : e ((i+1)-1)=3+9*0 ∧
      carry e (i+1)=0 ∧ backCarry e L ((i+1)-1)=0 := by
    simpa only [Nat.add_sub_cancel,Nat.mul_zero,Nat.add_zero] using hFrame
  have hLarge :=
    P196.Direct196Nongrowth.SevenThreeForwardObstruction.growing_matched_three_output_lower
      e d L (i+1) 0 he ⟨hi0,hRoom⟩ hEG hED hMatched
  have hSmall := two_nongrowing_zero_zero_zero_small
    d u r (L+1) (i+1) hd hu hr hDNextRoom hDNG hUNG hDU hUR hNextLow hNextBack
  exact (by decide : ¬ (2≤(1 : Nat))) (Nat.le_trans hLarge hSmall)

theorem eighteen_seventeen_guard_current_ports
    (r q s : Nat → Nat) (L i z : Nat)
    (hr : Admissible L r) (hq : Admissible L q)
    (hi0 : 0<i) (hi : i<L)
    (hRNG : carry r L=0) (hQG : carry q L=1)
    (hRQ : nextColumns r L i=q i)
    (hQS : nextColumns q L i=s i)
    (hR : r i=18) (hRLow : carry r i=1) (hQLow : carry q i=1)
    (hQPrevious : q (i-1)=17)
    (hQBackPrevious : backCarry q L (i-1)=1)
    (hSLow : carry s i=1)
    (hGuard : ((s i) % 5 = 0 ∨
        ((s i) % 5 = 1 ∧ 2 * (carry s i+backCarry s (L+1) (i+1)) + (z) ≤ 5) ∨
        ((s i) % 5 = 2 ∧ (carry s i+backCarry s (L+1) (i+1)) = 0 ∧ (z) ≤ 1) ∨
        ((s i) % 5 = 4 ∧ ((carry s i+backCarry s (L+1) (i+1)) = 2 ∨ ((carry s i+backCarry s (L+1) (i+1)) = 1 ∧ 1 ≤ (z)))))) :
    backCarry r L (i+1)=0 ∧ q i=17 ∧ s i=16 ∧
    backCarry q L i=1 ∧ carry q (i+1)=1 := by
  have hRCol := column_constraints r L i hr hi
  have hQCol := column_constraints q L i hq hi
  have eR := nongrowing_balance r L i hr hi hRNG
  have eQ := growing_balance q L i hq hi0 hi hQG
  have rLo : 10*carry r (i+1)≤19 := by
    simpa only [hR,hRLow] using hRCol.2.2.2.2.2.1
  have rHi : 19≤10*carry r (i+1)+9 := by
    simpa only [hR,hRLow] using hRCol.2.2.2.2.2.2.1
  have rBack : 18+backCarry r L (i+1)≤10*backCarry r L i+9 := by
    simpa only [hR] using hRCol.2.2.2.2.2.2.2.2
  have eR' : q i+10*(carry r (i+1)+backCarry r L i)=
      37+backCarry r L (i+1) := by
    simpa only [hRQ,hR,hRLow] using eR
  have rRow := eighteen_nongrowing_ports
    (q i) (carry r (i+1)) (backCarry r L i) (backCarry r L (i+1))
    hRCol.2.2.2.2.1 hRCol.2.2.2.1 rLo rHi rBack eR'
  have qLo : 10*carry q (i+1)≤q i+1 := by
    simpa only [hQLow] using hQCol.2.2.2.2.2.1
  have qHi : q i+1≤10*carry q (i+1)+9 := by
    simpa only [hQLow] using hQCol.2.2.2.2.2.2.1
  have hQNext := narrow_high_carry
    (q i) (carry q (i+1)) rRow.2.2.1 qLo qHi
  have hQBack := narrow_high_back
    (q i) (backCarry q L i) (backCarry q L (i+1))
    rRow.2.2.1 hQCol.2.2.2.1 hQCol.2.2.2.2.2.2.2.2
  rw [hQS,hQPrevious,hQLow,hQBackPrevious,hQNext,hQBack] at eQ
  have hGuard' : ((s i) % 5 = 0 ∨
        ((s i) % 5 = 1 ∧ 2 * (1+backCarry s (L+1) (i+1)) + (z) ≤ 5) ∨
        ((s i) % 5 = 2 ∧ (1+backCarry s (L+1) (i+1)) = 0 ∧ (z) ≤ 1) ∨
        ((s i) % 5 = 4 ∧ ((1+backCarry s (L+1) (i+1)) = 2 ∨ ((1+backCarry s (L+1) (i+1)) = 1 ∧ 1 ≤ (z))))) := by
    simpa only [hSLow] using hGuard
  have hExcluded :=
    matched_eight_expanded_guard_one_excludes_seven_eight_seventeen
      (s i) (backCarry s (L+1) (i+1)) z hGuard'
  have hQSeventeen : q i=17 := by
    rcases rRow.2.2.1 with hSeventeen | hEighteen
    · exact hSeventeen
    · have hSSeventeen := narrow_eighteen_output (s i)
        (by simpa only [hEighteen] using eQ)
      exact False.elim (hExcluded.2.2 hSSeventeen)
  have hRStep : 17=17+backCarry r L (i+1) := by
    simpa only [hQSeventeen] using rRow.2.2.2
  have hSStep : s i+20=36 := by
    simpa only [hQSeventeen] using eQ
  have hFinal := narrow_seventeen_output
    (s i) (backCarry r L (i+1)) hRStep hSStep
  exact ⟨hFinal.1,hQSeventeen,hFinal.2,hQBack,hQNext⟩

theorem matched_eight_future_impossible
    (f a e d u r q s : Nat → Nat) (N i h z : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hu : Admissible (N+3) u) (hr : Admissible (N+3) r)
    (hq : Admissible (N+3) q)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hDNG : carry d (N+3)=0) (hUNG : carry u (N+3)=0)
    (hRNG : carry r (N+3)=0) (hQG : carry q (N+3)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hDU : nextColumns d (N+3) i=u i)
    (hUR : nextColumns u (N+3) i=r i)
    (hRQ : nextColumns r (N+3) i=q i)
    (hQS : nextColumns q (N+3) i=s i)
    (hEDNext : nextColumns e (N+2) (i+1)=d (i+1))
    (hDUNext : nextColumns d (N+3) (i+1)=u (i+1))
    (hURNext : nextColumns u (N+3) (i+1)=r (i+1))
    (hPrev : f (i-1)=8+9*h ∧ a (i-1)=11 ∧ e (i-1)=6)
    (hGrowLow : carry f i=h ∧ carry a i=1 ∧ carry e i=0)
    (hGrowBackPrevious : backCarry f N (i-1)=h ∧
      backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=0)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d (N+3) i=0 ∧ backCarry u (N+3) i=0)
    (hQPrevious : q (i-1)=17)
    (hQBackPrevious : backCarry q (N+3) (i-1)=1)
    (hSLow : carry s i=1)
    (hGuard : ((s i) % 5 = 0 ∨
        ((s i) % 5 = 1 ∧ 2 * (carry s i+backCarry s (N+4) (i+1)) + (z) ≤ 5) ∨
        ((s i) % 5 = 2 ∧ (carry s i+backCarry s (N+4) (i+1)) = 0 ∧ (z) ≤ 1) ∨
        ((s i) % 5 = 4 ∧ ((carry s i+backCarry s (N+4) (i+1)) = 2 ∨ ((carry s i+backCarry s (N+4) (i+1)) = 1 ∧ 1 ≤ (z)))))) :
    False := by
  have hRoom := narrow_index_room i N hi
  have hCurrent :=
    P196.Direct196Nongrowth.MatchedEightCurrentPorts.matched_eight_current_ports
      f a e d u r N i h hf ha he hd hu hr hi0 hi hFG hAG hEG hDNG hUNG
      hFA hAE hED hDU hUR hPrev hGrowLow hGrowBackPrevious
      ⟨hLow.1,hLow.2.1⟩ hBack
  rcases hCurrent with
    ⟨hEThree,_hDNine,_hUNine,hREighteen,hELowNext,hEBack,
      hDLowNext,hULowNext,hDBackNext,hUBackNext,_hRBack⟩
  have hGuardPorts := eighteen_seventeen_guard_current_ports
    r q s (N+3) i z hr hq hi0 hRoom.1 hRNG hQG hRQ hQS
    hREighteen hLow.2.2.1 hLow.2.2.2 hQPrevious hQBackPrevious hSLow hGuard
  exact growing_three_and_zero_back_next_impossible
    e d u r (N+2) i he hd hu hr hRoom.2.1 hEG hDNG hUNG
    hEDNext hDUNext hURNext
    ⟨hEThree,hELowNext,hEBack⟩ ⟨hDLowNext,hULowNext⟩
    ⟨hDBackNext,hUBackNext,hGuardPorts.1⟩

end P196.Direct196Nongrowth.MatchedEightFutureObstruction
