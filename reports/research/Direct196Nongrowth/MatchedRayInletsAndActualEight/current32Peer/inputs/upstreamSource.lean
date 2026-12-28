import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Three conditional forward lemmas for the F18=3 obstruction. The matched M phase forces output at least2; four nongrowing maps with lower0110/reflected0000 force F=18; growers with previous3/4/12 force current D=10. No global P196 conclusion or actual orbit occurrence is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.SevenThreeForwardObstruction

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

private theorem matched_three_lower_scalar
    (m k h mn mb : Nat)
    (_hH : h≤1) (_hMN : mn≤1)
    (_hLo : 10*mn≤m+h)
    (_hEq : k+10*(mn+h)=m+(3+9*h)+h+mb) :
    2≤k := by
  omega

private theorem zero_back_k_lower
    (k j kn kb : Nat)
    (_hK : 2≤k) (_hKB : kb≤1)
    (_hBack : k+kb≤9)
    (_hLo : 10*kn≤k) (_hHi : k≤10*kn+9)
    (_hEq : j+10*kn=2*k+kb) :
    kn=0 ∧ 4≤j := by
  omega

private theorem zero_back_j_nine
    (j c jn jb cb : Nat)
    (_hJ : 4≤j) (_hJB : jb≤1) (_hCB : cb≤1)
    (_hJBack : j+jb≤9) (_hCBack : c+cb≤9)
    (_hLo : 10*jn≤j+1) (_hHi : j+1≤10*jn+9)
    (_hEq : c+10*jn=2*j+1+jb) :
    (j=4 ∨ j=9) ∧ jb=0 ∧ c=9 := by
  omega

private theorem zero_back_c_nine
    (c b cn cb : Nat)
    (_hC : c=9) (_hCB : cb≤1) (_hBack : c+cb≤9)
    (_hLo : 10*cn≤c+1) (_hHi : c+1≤10*cn+9)
    (_hEq : b+10*cn=2*c+1+cb) :
    cn=1 ∧ cb=0 ∧ b=9 := by
  omega

private theorem zero_back_b_eighteen
    (b f bn bb : Nat)
    (_hB : b=9) (_hBack : b+bb≤9)
    (_hLo : 10*bn≤b) (_hHi : b≤10*bn+9)
    (_hEq : f+10*bn=2*b+bb) :
    bn=0 ∧ bb=0 ∧ f=18 := by
  omega

private theorem three_previous_f_twelve
    (f a fn fb fbn : Nat)
    (_hF : f=18) (_hFB : fb≤1)
    (_hBack : f+fbn≤10*fb+9)
    (_hLo : 10*fn≤f) (_hHi : f≤10*fn+9)
    (_hEq : a+10*fn=f+3+fb) :
    fn=1 ∧ fb=1 ∧ a=12 := by
  omega

private theorem four_previous_a_seven
    (a e an ab abn : Nat)
    (_hA : a=12) (_hAB : ab≤1)
    (_hBack : a+abn≤10*ab+9)
    (_hLo : 10*an≤a) (_hHi : a≤10*an+9)
    (_hEq : e+10*an=a+4+ab) :
    an=1 ∧ ab=1 ∧ e=7 := by
  omega

private theorem twelve_previous_e_ten
    (e d en eb ebn : Nat)
    (_hE : e=7) (_hEB : eb≤1) (_hEBN : ebn≤1)
    (_hBack : 10*eb≤e+ebn)
    (_hLo : 10*en≤e+1) (_hHi : e+1≤10*en+9)
    (_hEq : d+10*(en+1)=e+12+1+eb) :
    en=0 ∧ eb=0 ∧ d=10 := by
  omega

theorem growing_matched_three_output_lower
    (q w : Nat → Nat) (L i h : Nat)
    (hq : Admissible L q)
    (hRoom : 0<i ∧ i<L)
    (hGrow : carry q L=1)
    (hMap : nextColumns q L i=w i)
    (hMatched : q (i-1)=3+9*h ∧ carry q i=h ∧ backCarry q L (i-1)=h) :
    2≤w i := by
  rcases hMatched with ⟨hPrev,hLow,hPrevBack⟩
  have hCol := column_constraints q L i hq hRoom.2
  have hEq := growing_balance q L i hq hRoom.1 hRoom.2 hGrow
  rw [hMap,hPrev,hLow,hPrevBack] at hEq
  have hH : h≤1 := by
    simpa only [hLow] using hCol.2.1
  have hLo : 10*carry q (i+1)≤q i+h := by
    simpa only [hLow] using hCol.2.2.2.2.2.1
  exact matched_three_lower_scalar
    (q i) (w i) h (carry q (i+1)) (backCarry q L i)
    hH hCol.2.2.1 hLo hEq

theorem four_nongrowing_zero_backs_eighteen
    (k j c b f : Nat → Nat) (N i : Nat)
    (hk : Admissible N k) (hj : Admissible N j)
    (hc : Admissible N c) (hb : Admissible N b)
    (hi : i<N)
    (hKNG : carry k N=0) (hJNG : carry j N=0)
    (hCNG : carry c N=0) (hBNG : carry b N=0)
    (hKJ : nextColumns k N i=j i)
    (hJC : nextColumns j N i=c i)
    (hCB : nextColumns c N i=b i)
    (hBF : nextColumns b N i=f i)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k N i=0 ∧ backCarry j N i=0 ∧ backCarry c N i=0 ∧ backCarry b N i=0)
    (hK : 2≤k i) :
    f i=18 := by
  rcases hLow with ⟨hKL,hJL,hCL,hBL⟩
  rcases hBack with ⟨hKB,hJB,hCBk,hBB⟩
  have hKCol := column_constraints k N i hk hi
  have hJCol := column_constraints j N i hj hi
  have hCCol := column_constraints c N i hc hi
  have hBCol := column_constraints b N i hb hi
  have eK := nongrowing_balance k N i hk hi hKNG
  have eJ := nongrowing_balance j N i hj hi hJNG
  have eC := nongrowing_balance c N i hc hi hCNG
  have eB := nongrowing_balance b N i hb hi hBNG
  rw [hKJ,hKL,hKB] at eK
  rw [hJC,hJL,hJB] at eJ
  rw [hCB,hCL,hCBk] at eC
  rw [hBF,hBL,hBB] at eB
  have kLo : 10*carry k (i+1)≤k i := by
    simpa only [hKL, Nat.add_zero] using hKCol.2.2.2.2.2.1
  have kHi : k i≤10*carry k (i+1)+9 := by
    simpa only [hKL, Nat.add_zero] using hKCol.2.2.2.2.2.2.1
  have kBack : k i+backCarry k N (i+1)≤9 := by
    simpa only [hKB, Nat.mul_zero, Nat.zero_add] using hKCol.2.2.2.2.2.2.2.2
  have eK' : j i+10*carry k (i+1)=2*k i+backCarry k N (i+1) := by
    simpa only [Nat.add_zero] using eK
  have kRow := zero_back_k_lower
    (k i) (j i) (carry k (i+1)) (backCarry k N (i+1))
    hK hKCol.2.2.2.2.1 kBack kLo kHi eK'
  have jLo : 10*carry j (i+1)≤j i+1 := by
    simpa only [hJL] using hJCol.2.2.2.2.2.1
  have jHi : j i+1≤10*carry j (i+1)+9 := by
    simpa only [hJL] using hJCol.2.2.2.2.2.2.1
  have jBack : j i+backCarry j N (i+1)≤9 := by
    simpa only [hJB, Nat.mul_zero, Nat.zero_add] using hJCol.2.2.2.2.2.2.2.2
  have cBack : c i+backCarry c N (i+1)≤9 := by
    simpa only [hCBk, Nat.mul_zero, Nat.zero_add] using hCCol.2.2.2.2.2.2.2.2
  have eJ' : c i+10*carry j (i+1)=2*j i+1+backCarry j N (i+1) := by
    simpa only [Nat.add_zero] using eJ
  have jRow := zero_back_j_nine
    (j i) (c i) (carry j (i+1)) (backCarry j N (i+1)) (backCarry c N (i+1))
    kRow.2 hJCol.2.2.2.2.1 hCCol.2.2.2.2.1 jBack cBack jLo jHi eJ'
  have cLo : 10*carry c (i+1)≤c i+1 := by
    simpa only [hCL] using hCCol.2.2.2.2.2.1
  have cHi : c i+1≤10*carry c (i+1)+9 := by
    simpa only [hCL] using hCCol.2.2.2.2.2.2.1
  have eC' : b i+10*carry c (i+1)=2*c i+1+backCarry c N (i+1) := by
    simpa only [Nat.add_zero] using eC
  have cRow := zero_back_c_nine
    (c i) (b i) (carry c (i+1)) (backCarry c N (i+1))
    jRow.2.2 hCCol.2.2.2.2.1 cBack cLo cHi eC'
  have bLo : 10*carry b (i+1)≤b i := by
    simpa only [hBL, Nat.add_zero] using hBCol.2.2.2.2.2.1
  have bHi : b i≤10*carry b (i+1)+9 := by
    simpa only [hBL, Nat.add_zero] using hBCol.2.2.2.2.2.2.1
  have bBack : b i+backCarry b N (i+1)≤9 := by
    simpa only [hBB, Nat.mul_zero, Nat.zero_add] using hBCol.2.2.2.2.2.2.2.2
  have eB' : f i+10*carry b (i+1)=2*b i+backCarry b N (i+1) := by
    simpa only [Nat.add_zero] using eB
  have bRow := zero_back_b_eighteen
    (b i) (f i) (carry b (i+1)) (backCarry b N (i+1))
    cRow.2.2 bBack bLo bHi eB'
  exact bRow.2.2

theorem three_growing_three_four_twelve_to_ten
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrev : f (i-1)=3 ∧ a (i-1)=4 ∧ e (i-1)=12)
    (hLow : carry f i=0 ∧ carry a i=0 ∧ carry e i=1)
    (hBackPrev : backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1)
    (hF : f i=18) :
    a i=12 ∧ e i=7 ∧ d i=10 ∧
    backCarry f N i=1 ∧ carry f (i+1)=1 ∧
    backCarry a (N+1) i=1 ∧ carry a (i+1)=1 ∧
    backCarry e (N+2) i=0 ∧ carry e (i+1)=0 := by
  rcases hPrev with ⟨hFP,hAP,hEP⟩
  rcases hLow with ⟨hFL,hAL,hEL⟩
  rcases hBackPrev with ⟨hFBP,hABP,hEBP⟩
  have hiA : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)
  have hiE : i<N+2 := Nat.lt_trans hiA (Nat.lt_succ_self (N+1))
  have hFCol := column_constraints f N i hf hi
  have hACol := column_constraints a (N+1) i ha hiA
  have hECol := column_constraints e (N+2) i he hiE
  have eF := growing_balance f N i hf hi0 hi hFG
  have eA := growing_balance a (N+1) i ha hi0 hiA hAG
  have eE := growing_balance e (N+2) i he hi0 hiE hEG
  rw [hFA,hFP,hFL,hFBP] at eF
  rw [hAE,hAP,hAL,hABP] at eA
  rw [hED,hEP,hEL,hEBP] at eE
  have fLo : 10*carry f (i+1)≤f i := by
    simpa only [hFL, Nat.add_zero] using hFCol.2.2.2.2.2.1
  have fHi : f i≤10*carry f (i+1)+9 := by
    simpa only [hFL, Nat.add_zero] using hFCol.2.2.2.2.2.2.1
  have eF' : a i+10*carry f (i+1)=f i+3+backCarry f N i := by
    simpa only [Nat.add_zero] using eF
  have fRow := three_previous_f_twelve
    (f i) (a i) (carry f (i+1)) (backCarry f N i) (backCarry f N (i+1))
    hF hFCol.2.2.2.1 hFCol.2.2.2.2.2.2.2.2 fLo fHi eF'
  have aLo : 10*carry a (i+1)≤a i := by
    simpa only [hAL, Nat.add_zero] using hACol.2.2.2.2.2.1
  have aHi : a i≤10*carry a (i+1)+9 := by
    simpa only [hAL, Nat.add_zero] using hACol.2.2.2.2.2.2.1
  have eA' : e i+10*carry a (i+1)=a i+4+backCarry a (N+1) i := by
    simpa only [Nat.add_zero] using eA
  have aRow := four_previous_a_seven
    (a i) (e i) (carry a (i+1)) (backCarry a (N+1) i) (backCarry a (N+1) (i+1))
    fRow.2.2 hACol.2.2.2.1 hACol.2.2.2.2.2.2.2.2 aLo aHi eA'
  have eLo : 10*carry e (i+1)≤e i+1 := by
    simpa only [hEL] using hECol.2.2.2.2.2.1
  have eHi : e i+1≤10*carry e (i+1)+9 := by
    simpa only [hEL] using hECol.2.2.2.2.2.2.1
  have eRow := twelve_previous_e_ten
    (e i) (d i) (carry e (i+1)) (backCarry e (N+2) i) (backCarry e (N+2) (i+1))
    aRow.2.2 hECol.2.2.2.1 hECol.2.2.2.2.1
    hECol.2.2.2.2.2.2.2.1 eLo eHi eE
  exact ⟨fRow.2.2,aRow.2.2,eRow.2.2,fRow.2.1,fRow.1,
    aRow.2.1,aRow.1,eRow.2.1,eRow.1⟩

#print axioms growing_matched_three_output_lower
#print axioms four_nongrowing_zero_backs_eighteen
#print axioms three_growing_three_four_twelve_to_ten
end P196.Direct196Nongrowth.SevenThreeForwardObstruction
