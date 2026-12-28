import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. New SAME-word continuation for the F16six/seven S16four cases. Two growth equations with previous A/E seven/ten or eight/eleven give D<=9 or D<=11. Nongrowing reflected100 with low00 and D<=9 is impossible; reflected101 with low001 and D<=11 forces D9/U9/R18 and correlated Q17/18. Actual original24 attachment and native verification remain separate obligations. No additional palindrome guard or older-word hypothesis occurs here.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.TwoThreeFourFollowingRefinement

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


private theorem narrow_growing_bound
    (a e an ab p : Nat) (_hAB : ab≤1)
    (_hLow : 10*an≤a ∧ a≤10*an+9)
    (_hMap : e+10*an=a+p+ab) : e≤p+10 := by
  omega

private theorem narrow_last_seven
    (e d en eb ebn : Nat) (_hE : e≤17)
    (_hENext : 10*en≤e+1 ∧ e+1≤10*en+9)
    (_hEB : eb≤1) (_hEBN : ebn≤1)
    (_hEBack : 10*eb≤e+ebn)
    (_hMap : d+10*(en+1)=e+11+eb) : d≤9 := by
  omega

private theorem narrow_last_eight
    (e d en eb ebn : Nat) (_hE : e≤18)
    (_hENext : 10*en≤e+1 ∧ e+1≤10*en+9)
    (_hEB : eb≤1) (_hEBN : ebn≤1)
    (_hEBack : 10*eb≤e+ebn)
    (_hMap : d+10*(en+1)=e+12+eb) : d≤11 := by
  omega

private theorem narrow_one_zero_nine
    (d u dn un db ub : Nat)
    (_hD : d≤9) (_hDB : db≤1) (_hUB : ub≤1)
    (_hDLow : 10*dn≤d ∧ d≤10*dn+9)
    (_hULow : 10*un≤u ∧ u≤10*un+9)
    (_hDBack : 10≤d+db) (_hUBack : u+ub≤9)
    (_hMap : u+10*(dn+1)=2*d+db) :
    d=9 ∧ u=9 ∧ dn=0 ∧ un=0 ∧ db=1 ∧ ub=0 := by
  have hd : d=9 := by omega
  have hdn : dn=0 := by omega
  have hdb : db=1 := by omega
  have hu : u=9 := by omega
  have hun : un=0 := by omega
  have hub : ub=0 := by omega
  exact ⟨hd,hu,hdn,hun,hdb,hub⟩

private theorem narrow_one_zero_one
    (d u r dn un db ub rb : Nat)
    (_hD : d≤11) (_hDB : db≤1) (_hUB : ub≤1) (_hRB : rb≤1)
    (_hDLow : 10*dn≤d ∧ d≤10*dn+9)
    (_hULow : 10*un≤u ∧ u≤10*un+9)
    (_hDBack : 10≤d+db) (_hUBack : u+ub≤9)
    (_hRBack : 10≤r+rb)
    (_hDU : u+10*(dn+1)=2*d+db)
    (_hUR : r+10*un=2*u+ub) :
    d=9 ∧ u=9 ∧ r=18 ∧ dn=0 ∧ un=0 ∧ db=1 ∧ ub=0 := by
  have hSmall : d≤9 := by
    apply Classical.byContradiction
    intro h
    have hdn : dn=1 := by omega
    have hu : u≤3 := by omega
    have hun : un=0 := by omega
    have hr : r≤7 := by omega
    omega
  have hn := narrow_one_zero_nine d u dn un db ub hSmall _hDB _hUB
    _hDLow _hULow _hDBack _hUBack _hDU
  have hr : r=18 := by omega
  exact ⟨hn.1,hn.2.1,hr,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2.1,hn.2.2.2.2.2⟩

private theorem narrow_r_eighteen_q
    (r q rn rb : Nat) (_hR : r=18) (_hRB : rb≤1)
    (_hRLow : 10*rn≤r+1 ∧ r+1≤10*rn+9)
    (_hRQ : q+10*(rn+1)=2*r+1+rb) :
    rn=1 ∧ ((q=17 ∧ rb=0) ∨ (q=18 ∧ rb=1)) := by
  omega

private theorem narrow_nine_r
    (r un ub : Nat) (_hUN : un=0) (_hUB : ub=0)
    (_hMap : r+10*un=18+ub) : r=18 := by
  omega


theorem two_growing_seven_eight_following_bound
    (a e d : Nat → Nat) (N i : Nat)
    (ha : Admissible N a) (he : Admissible (N+1) e)
    (hi0 : 0<i) (hi : i<N)
    (hAG : carry a N=1) (hEG : carry e (N+1)=1)
    (hAE : nextColumns a N i=e i) (hED : nextColumns e (N+1) i=d i)
    (hPrev : (a (i-1)=7 ∧ e (i-1)=10) ∨
      (a (i-1)=8 ∧ e (i-1)=11))
    (hLow : carry a i=0 ∧ carry e i=1)
    (hBackPrev : backCarry a N (i-1)=0 ∧ backCarry e (N+1) (i-1)=1) :
    (a (i-1)=7 ∧ e (i-1)=10 ∧ d i≤9) ∨
    (a (i-1)=8 ∧ e (i-1)=11 ∧ d i≤11) := by
  have hEi : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)
  have hAC := column_constraints a N i ha hi
  have hEC := column_constraints e (N+1) i he hEi
  have hAM := growing_balance a N i ha hi0 hi hAG
  rw [hAE] at hAM
  have hEM := growing_balance e (N+1) i he hi0 hEi hEG
  rw [hED] at hEM
  have hALow : 10*carry a (i+1)≤a i ∧ a i≤10*carry a (i+1)+9 := by
    simpa only [hLow.1,Nat.add_zero] using
      And.intro hAC.2.2.2.2.2.1 hAC.2.2.2.2.2.2.1
  have hELow : 10*carry e (i+1)≤e i+1 ∧ e i+1≤10*carry e (i+1)+9 := by
    simpa only [hLow.2] using
      And.intro hEC.2.2.2.2.2.1 hEC.2.2.2.2.2.2.1
  rcases hPrev with hSeven | hEight
  · have hAEq : e i+10*carry a (i+1)=a i+7+backCarry a N i := by
      simpa only [hSeven.1,hLow.1,hBackPrev.1,Nat.add_zero] using hAM
    have hEBound := narrow_growing_bound (a i) (e i) (carry a (i+1))
      (backCarry a N i) 7 hAC.2.2.2.1 hALow hAEq
    have hEDq : d i+10*(carry e (i+1)+1)=e i+11+backCarry e (N+1) i := by
      simpa only [hSeven.2,hLow.2,hBackPrev.2] using hEM
    have hDBound := narrow_last_seven (e i) (d i) (carry e (i+1))
      (backCarry e (N+1) i) (backCarry e (N+1) (i+1)) hEBound hELow
      hEC.2.2.2.1 hEC.2.2.2.2.1 hEC.2.2.2.2.2.2.2.1 hEDq
    exact Or.inl ⟨hSeven.1,hSeven.2,hDBound⟩
  · have hAEq : e i+10*carry a (i+1)=a i+8+backCarry a N i := by
      simpa only [hEight.1,hLow.1,hBackPrev.1,Nat.add_zero] using hAM
    have hEBound := narrow_growing_bound (a i) (e i) (carry a (i+1))
      (backCarry a N i) 8 hAC.2.2.2.1 hALow hAEq
    have hEDq : d i+10*(carry e (i+1)+1)=e i+12+backCarry e (N+1) i := by
      simpa only [hEight.2,hLow.2,hBackPrev.2] using hEM
    have hDBound := narrow_last_eight (e i) (d i) (carry e (i+1))
      (backCarry e (N+1) i) (backCarry e (N+1) (i+1)) hEBound hELow
      hEC.2.2.2.1 hEC.2.2.2.2.1 hEC.2.2.2.2.2.2.2.1 hEDq
    exact Or.inr ⟨hEight.1,hEight.2,hDBound⟩


theorem bounded_one_zero_zero_impossible
    (d u r : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hi : i<N) (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hLow : carry d i=0 ∧ carry u i=0)
    (hBack : backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=0)
    (hBound : d i≤9) : False := by
  have hDC := column_constraints d N i hd hi
  have hUC := column_constraints u N i hu hi
  have hRC := column_constraints r N i hr hi
  have hDM := nongrowing_balance d N i hd hi hDNG
  rw [hDU] at hDM
  have hUM := nongrowing_balance u N i hu hi hUNG
  rw [hUR] at hUM
  have hDNine := narrow_one_zero_nine (d i) (u i)
    (carry d (i+1)) (carry u (i+1))
    (backCarry d N (i+1)) (backCarry u N (i+1)) hBound
    hDC.2.2.2.2.1 hUC.2.2.2.2.1
    (by simpa only [hLow.1,Nat.add_zero] using
      And.intro hDC.2.2.2.2.2.1 hDC.2.2.2.2.2.2.1)
    (by simpa only [hLow.2,Nat.add_zero] using
      And.intro hUC.2.2.2.2.2.1 hUC.2.2.2.2.2.2.1)
    (by simpa only [hBack.1] using hDC.2.2.2.2.2.2.2.1)
    (by simpa only [hBack.2.1,Nat.mul_zero,Nat.zero_add] using hUC.2.2.2.2.2.2.2.2)
    (by simpa only [hLow.1,hBack.1,Nat.add_zero] using hDM)
  have hREq : r i+10*carry u (i+1)=18+backCarry u N (i+1) := by
    simpa only [hDNine.2.1,hLow.2,hBack.2.1,Nat.add_zero] using hUM
  have hR : r i=18 := narrow_nine_r (r i) (carry u (i+1))
    (backCarry u N (i+1)) hDNine.2.2.2.1 hDNine.2.2.2.2.2 hREq
  have hRUpper : r i+backCarry r N (i+1)≤9 := by
    simpa only [hBack.2.2,Nat.mul_zero,Nat.zero_add] using hRC.2.2.2.2.2.2.2.2
  omega


theorem bounded_one_zero_one_ports
    (d u r q : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hi : i<N) (hDNG : carry d N=0) (hUNG : carry u N=0) (hRNG : carry r N=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hRQ : nextColumns r N i=q i)
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=1)
    (hBack : backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=1)
    (hBound : d i≤11) :
    d i=9 ∧ u i=9 ∧ r i=18 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=0 ∧ carry r (i+1)=1 ∧
    backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧
    ((q i=17 ∧ backCarry r N (i+1)=0) ∨
      (q i=18 ∧ backCarry r N (i+1)=1)) := by
  have hDC := column_constraints d N i hd hi
  have hUC := column_constraints u N i hu hi
  have hRC := column_constraints r N i hr hi
  have hDM := nongrowing_balance d N i hd hi hDNG
  rw [hDU] at hDM
  have hUM := nongrowing_balance u N i hu hi hUNG
  rw [hUR] at hUM
  have hRM := nongrowing_balance r N i hr hi hRNG
  rw [hRQ] at hRM
  have hPorts := narrow_one_zero_one (d i) (u i) (r i)
    (carry d (i+1)) (carry u (i+1))
    (backCarry d N (i+1)) (backCarry u N (i+1)) (backCarry r N (i+1)) hBound
    hDC.2.2.2.2.1 hUC.2.2.2.2.1 hRC.2.2.2.2.1
    (by simpa only [hLow.1,Nat.add_zero] using
      And.intro hDC.2.2.2.2.2.1 hDC.2.2.2.2.2.2.1)
    (by simpa only [hLow.2.1,Nat.add_zero] using
      And.intro hUC.2.2.2.2.2.1 hUC.2.2.2.2.2.2.1)
    (by simpa only [hBack.1] using hDC.2.2.2.2.2.2.2.1)
    (by simpa only [hBack.2.1,Nat.mul_zero,Nat.zero_add] using hUC.2.2.2.2.2.2.2.2)
    (by simpa only [hBack.2.2] using hRC.2.2.2.2.2.2.2.1)
    (by simpa only [hLow.1,hBack.1,Nat.add_zero] using hDM)
    (by simpa only [hLow.2.1,hBack.2.1,Nat.add_zero] using hUM)
  have hQPorts := narrow_r_eighteen_q (r i) (q i) (carry r (i+1))
    (backCarry r N (i+1)) hPorts.2.2.1 hRC.2.2.2.2.1
    (by simpa only [hLow.2.2] using
      And.intro hRC.2.2.2.2.2.1 hRC.2.2.2.2.2.2.1)
    (by simpa only [hLow.2.2,hBack.2.2] using hRM)
  exact ⟨hPorts.1,hPorts.2.1,hPorts.2.2.1,hPorts.2.2.2.1,
    hPorts.2.2.2.2.1,hQPorts.1,hPorts.2.2.2.2.2.1,hPorts.2.2.2.2.2.2,hQPorts.2⟩

#print axioms two_growing_seven_eight_following_bound
#print axioms bounded_one_zero_zero_impossible
#print axioms bounded_one_zero_one_ports
end P196.Direct196Nongrowth.TwoThreeFourFollowingRefinement
