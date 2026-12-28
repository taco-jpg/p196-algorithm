import P196.Direct196Nongrowth.SevenFourFollowingCorridor
import P196.Direct196Nongrowth.Double

/-!
SOURCE_ONLY_UNCOMPILED. The SAME current guard excludes the twelve arm of
the seven/four following corridor. No reflected-after bit is fixed at
entry. The proof derives the three zero reflected-after bits, compares
the SAME next D coefficient across the nongrowing and growing maps,
and retains both incoming F phases. No original196 occurrence, native
elaboration, or actual24 composition is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.SevenFourTwelveObstruction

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

private theorem narrow_four_and_zero
    (u db : Nat) (_hU : u≤4) (_hEq : u+20=24+db) :
    u=4 ∧ db=0 := by
  omega

private theorem narrow_eight_nine
    (r ub : Nat) (_hUB : ub≤1) (_hEq : r=8+ub) :
    r=8 ∨ r=9 := by
  omega

private theorem narrow_nine_carry
    (rn : Nat) (_hLo : 10*rn≤10) (_hHi : 10≤10*rn+9) :
    rn=1 := by
  omega

private theorem narrow_nine_back
    (rb : Nat) (_hHi : 9+rb≤9) : rb=0 := by
  omega

private theorem narrow_nine_image
    (q : Nat) (_hEq : q+10=19) : q=9 := by
  omega

private theorem narrow_seven_eight
    (s qb : Nat) (_hQB : qb≤1) (_hEq : s+20=27+qb) :
    s=7 ∨ s=8 := by
  omega

private theorem narrow_eight_back
    (ub : Nat) (_hEq : 8=8+ub) : ub=0 := by
  omega

private theorem narrow_eight_carry
    (rn : Nat) (_hLo : 10*rn≤9) : rn=0 := by
  omega

private theorem narrow_seventeen_eighteen
    (q rb : Nat) (_hRB : rb≤1) (_hEq : q=17+rb) :
    q=17 ∨ q=18 := by
  omega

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

private theorem narrow_low_one_to_four
    (d u dn db : Nat) (_hU : u≤4) (_hDN : dn≤1)
    (_hLo : 10*dn≤d+1) (_hBack : d+db≤9)
    (_hEq : u+10*dn=2*d+1+db) :
    d≤1 := by
  have hCases : dn=0 ∨ dn=1 := by omega
  rcases hCases with hZero | hOne <;> omega

private theorem narrow_fourteen_growing
    (e d en eb : Nat) (_hEN : en≤1)
    (_hLo : 10*en≤e+1)
    (_hEq : d+10*(en+1)=e+14+1+eb) :
    4≤d := by
  have hCases : en=0 ∨ en=1 := by omega
  rcases hCases with hZero | hOne <;> omega

private theorem narrow_index_room
    (i N : Nat) (_hRoom : i<N) :
    i<N+3 ∧ i+1<N+2 ∧ i+1<N+3 := by
  omega

private theorem narrow_incompatible_next
    (v : Nat) (_hSmall : v≤1) (_hLarge : 4≤v) : False := by
  omega

private theorem narrow_terminal_twelve
    (f a d fb : Nat) (_hA : 4≤a ∧ a≤6)
    (_hShift : a+6=d) (_hEq : f+1=a+9*fb)
    (_hF : f=5 ∨ f=14) :
    d=12 := by
  rcases _hF with hFive | hFourteen <;> omega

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

private theorem growing_fourteen_next_lower
    (e d : Nat → Nat) (L i : Nat) (he : Admissible L e)
    (hRoom : i+1<L) (hEG : carry e L=1)
    (hED : nextColumns e L (i+1)=d (i+1))
    (hFrame : e i=14 ∧ carry e (i+1)=1 ∧ backCarry e L i=1) :
    4≤d (i+1) := by
  have hCol := column_constraints e L (i+1) he hRoom
  have hEq := growing_balance e L (i+1) he (Nat.zero_lt_succ i) hRoom hEG
  have hLo : 10*carry e (i+2)≤e (i+1)+1 := by
    simpa only [hFrame.2.1] using hCol.2.2.2.2.2.1
  have hEq' : d (i+1)+10*(carry e (i+2)+1)=
      e (i+1)+14+1+backCarry e L (i+1) := by
    simpa only [Nat.add_sub_cancel,hED,hFrame.1,hFrame.2.1,hFrame.2.2] using hEq
  exact narrow_fourteen_growing
    (e (i+1)) (d (i+1)) (carry e (i+2)) (backCarry e L (i+1))
    hCol.2.2.1 hLo hEq'

/-- The first inlet is the actual lower-one inlet plus its reflected partner.
The second inlet remains unrestricted; no stronger two-layer guard is used. -/
theorem guard_one_excludes_seven_eight_seventeen
    (a h t : Nat)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard a (1+h) t) :
    a≠7 ∧ a≠8 ∧ a≠17 := by
  refine ⟨?_,?_,?_⟩
  · intro hSeven
    subst a
    have hMod : 7%5=2 := by decide
    unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
    rw [hMod] at hGuard
    omega
  · intro hEight
    subst a
    have hMod : 8%5=3 := by decide
    unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
    rw [hMod] at hGuard
    omega
  · intro hSeventeen
    subst a
    have hMod : 17%5=2 := by decide
    unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard
    rw [hMod] at hGuard
    omega

/-- The twelve arm fixes only the listed current and outgoing ports.
In particular, no reflected-after Q or S bit is prescribed. -/
theorem guarded_twelve_current_ports
    (d u r q s : Nat → Nat) (N i z : Nat)
    (hd : Admissible N d) (hu : Admissible N u)
    (hr : Admissible N r) (hq : Admissible N q)
    (hi0 : 0<i) (hi : i<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hRNG : carry r N=0) (hQG : carry q N=1)
    (hDU : nextColumns d N i=u i)
    (hUR : nextColumns u N i=r i)
    (hRQ : nextColumns r N i=q i)
    (hQS : nextColumns q N i=s i)
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=0)
    (hQPrevious : q (i-1)=17)
    (hQBackPrevious : backCarry q N (i-1)=1)
    (hSLow : carry s i=1)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s i)
      (carry s i+backCarry s (N+1) (i+1)) z)
    (hD : d i=12) :
    u i=4 ∧ r i=8 ∧ q i=17 ∧ s i=16 ∧
    carry d (i+1)=1 ∧ carry u (i+1)=0 ∧
    carry r (i+1)=0 ∧ carry q (i+1)=1 ∧
    backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧
    backCarry r N (i+1)=0 ∧ backCarry q N i=1 := by
  rcases hLow with ⟨hDL,hUL,hRL,hQL⟩
  rcases hBack with ⟨hDB,hUB,hRB⟩
  have hCorr :=
    SevenFourFollowingCorridor.two_nongrowing_one_zero_zero_bounds
      d u r N i hd hu hr hi hDNG hUNG hDU hUR
      ⟨hDL,hUL⟩ ⟨hDB,hUB,hRB⟩
  have hGuardOne : _root_.Direct196Nongrowth.DoubleLowGuard (s i)
      (1+backCarry s (N+1) (i+1)) z := by
    simpa only [hSLow] using hGuard
  have hExcluded := guard_one_excludes_seven_eight_seventeen
    (s i) (backCarry s (N+1) (i+1)) z hGuardOne
  have hDEq : u i+20=24+backCarry d N (i+1) := by
    simpa only [hD] using hCorr.2.2.2.2.2.2.1
  have hFour := narrow_four_and_zero
    (u i) (backCarry d N (i+1)) hCorr.2.2.2.1 hDEq
  have hREq : r i=8+backCarry u N (i+1) := by
    simpa only [hFour.1] using hCorr.2.2.2.2.2.2.2
  have hRCases := narrow_eight_nine
    (r i) (backCarry u N (i+1)) (back_bit u N (i+1) hu) hREq
  have hRCol := column_constraints r N i hr hi
  have hQCol := column_constraints q N i hq hi
  have rLo : 10*carry r (i+1)≤r i+1 := by
    simpa only [hRL] using hRCol.2.2.2.2.2.1
  have rHi : r i+1≤10*carry r (i+1)+9 := by
    simpa only [hRL] using hRCol.2.2.2.2.2.2.1
  have rBack : r i+backCarry r N (i+1)≤9 := by
    simpa only [hRB,Nat.mul_zero,Nat.zero_add] using hRCol.2.2.2.2.2.2.2.2
  have qLo : 10*carry q (i+1)≤q i+1 := by
    simpa only [hQL] using hQCol.2.2.2.2.2.1
  have qHi : q i+1≤10*carry q (i+1)+9 := by
    simpa only [hQL] using hQCol.2.2.2.2.2.2.1
  have eR : q i+10*carry r (i+1)=2*r i+1+backCarry r N (i+1) := by
    simpa only [hRQ,hRL,hRB,Nat.add_zero] using
      (nongrowing_balance r N i hr hi hRNG)
  have eQ : s i+10*(carry q (i+1)+1)=q i+17+1+backCarry q N i := by
    simpa only [hQS,hQPrevious,hQBackPrevious,hQL] using
      (growing_balance q N i hq hi0 hi hQG)
  have hNotNine : r i≠9 := by
    intro hNine
    have hRN := narrow_nine_carry (carry r (i+1))
      (by simpa only [hNine] using rLo)
      (by simpa only [hNine] using rHi)
    have hRBNext := narrow_nine_back (backCarry r N (i+1))
      (by simpa only [hNine] using rBack)
    have hQNine := narrow_nine_image (q i)
      (by simpa only [hNine,hRN,hRBNext,Nat.add_zero] using eR)
    have hQN := narrow_nine_carry (carry q (i+1))
      (by simpa only [hQNine] using qLo)
      (by simpa only [hQNine] using qHi)
    have hSBad := narrow_seven_eight (s i) (backCarry q N i)
      (back_bit q N i hq)
      (by simpa only [hQNine,hQN] using eQ)
    rcases hSBad with hSeven | hEight
    · exact hExcluded.1 hSeven
    · exact hExcluded.2.1 hEight
  have hREight : r i=8 := by
    rcases hRCases with hEight | hNine
    · exact hEight
    · exact False.elim (hNotNine hNine)
  have hUBNext := narrow_eight_back (backCarry u N (i+1))
    (by simpa only [hREight] using hREq)
  have hRN := narrow_eight_carry (carry r (i+1))
    (by simpa only [hREight] using rLo)
  have hQEq : q i=17+backCarry r N (i+1) := by
    simpa only [hREight,hRN,Nat.mul_zero,Nat.add_zero] using eR
  have hQCases := narrow_seventeen_eighteen
    (q i) (backCarry r N (i+1)) (back_bit r N (i+1) hr) hQEq
  have hQN := narrow_high_carry (q i) (carry q (i+1)) hQCases qLo qHi
  have hQB := narrow_high_back
    (q i) (backCarry q N i) (backCarry q N (i+1))
    hQCases (back_bit q N i hq) hQCol.2.2.2.2.2.2.2.2
  have hQSeventeen : q i=17 := by
    rcases hQCases with hSeventeen | hEighteen
    · exact hSeventeen
    · have hSSeventeen := narrow_eighteen_output (s i)
        (by simpa only [hEighteen,hQN,hQB] using eQ)
      exact False.elim (hExcluded.2.2 hSSeventeen)
  have hFinish := narrow_seventeen_output (s i) (backCarry r N (i+1))
    (by simpa only [hQSeventeen] using hQEq)
    (by simpa only [hQSeventeen,hQN,hQB] using eQ)
  exact ⟨hFour.1,hREight,hQSeventeen,hFinish.2,
    hCorr.2.2.1,hCorr.2.2.2.2.1,hRN,hQN,
    hFour.2,hUBNext,hFinish.1,hQB⟩

/-- The SAME next D coefficient would be at most one and at least four.
The strict E-next room is derived from the existing current F room.
The guard uses the actual S lower inlet and its next reflected inlet;
its second inlet z is unrestricted. No additional S-next guard is used. -/
theorem seven_four_twelve_and_five_fourteen_impossible
    (f a e d u r q s : Nat → Nat) (N i z : Nat)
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
    (hPrevious : f (i-1)=1 ∧ a (i-1)=8 ∧ e (i-1)=16)
    (hGrowLow : carry f i=0 ∧ carry a i=0 ∧ carry e i=1)
    (hGrowBackPrevious : backCarry f N (i-1)=0 ∧
      backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1)
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d (N+3) i=1 ∧
      backCarry u (N+3) i=0 ∧ backCarry r (N+3) i=0)
    (hQPrevious : q (i-1)=17)
    (hQBackPrevious : backCarry q (N+3) (i-1)=1)
    (hSLow : carry s i=1)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s i)
      (carry s i+backCarry s (N+4) (i+1)) z) :
    d i≠12 ∧ f i≠5 ∧ f i≠14 := by
  have hRoom := narrow_index_room i N hi
  have hCorr :=
    SevenFourFollowingCorridor.two_nongrowing_one_zero_zero_bounds
      d u r (N+3) i hd hu hr hRoom.1 hDNG hUNG hDU hUR
      ⟨hLow.1,hLow.2.1⟩ hBack
  have hGrowing :=
    SevenFourFollowingCorridor.three_growing_one_eight_sixteen_corridor
      f a e d N i hf ha he hi0 hi hFG hAG hEG hFA hAE hED
      hPrevious hGrowLow hGrowBackPrevious ⟨hCorr.1,hCorr.2.1⟩
  rcases hGrowing with
    ⟨hALower,hAUpper,hAD,hEDValue,hABack,hALowNext,
      hEBack,hELowNext,hFCarry,hFShift,hFCases⟩
  have hNotTwelve : d i≠12 := by
    intro hTwelve
    have hPorts := guarded_twelve_current_ports
      d u r q s (N+3) i z hd hu hr hq hi0 hRoom.1
      hDNG hUNG hRNG hQG hDU hUR hRQ hQS hLow hBack
      hQPrevious hQBackPrevious hSLow hGuard hTwelve
    rcases hPorts with
      ⟨hUFour,hREight,hQSeventeen,hSSixteen,hDLowNext,hULowNext,
        hRLowNext,hQLowNext,hDBackNext,hUBackNext,hRBackNext,hQBack⟩
    have hSmall := two_nongrowing_zero_zero_zero_small
      d u r (N+3) (i+1) hd hu hr hRoom.2.2 hDNG hUNG hDUNext hURNext
      ⟨hDLowNext,hULowNext⟩ ⟨hDBackNext,hUBackNext,hRBackNext⟩
    have hEFourteen : e i=14 := by
      simpa only [hTwelve] using hEDValue
    have hLarge := growing_fourteen_next_lower
      e d (N+2) i he hRoom.2.1 hEG hEDNext
      ⟨hEFourteen,hELowNext,hEBack⟩
    exact narrow_incompatible_next (d (i+1)) hSmall hLarge
  refine ⟨hNotTwelve,?_,?_⟩
  · intro hFive
    exact hNotTwelve (narrow_terminal_twelve
      (f i) (a i) (d i) (backCarry f N i)
      ⟨hALower,hAUpper⟩ hAD hFShift (Or.inl hFive))
  · intro hFourteen
    exact hNotTwelve (narrow_terminal_twelve
      (f i) (a i) (d i) (backCarry f N i)
      ⟨hALower,hAUpper⟩ hAD hFShift (Or.inr hFourteen))

#print axioms guard_one_excludes_seven_eight_seventeen
#print axioms guarded_twelve_current_ports
#print axioms seven_four_twelve_and_five_fourteen_impossible
end P196.Direct196Nongrowth.SevenFourTwelveObstruction
