import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Exact inverse profiles for the existing seven/S4 continuation. The three-growth D9 output forces F1/9/10, with the F9 reflected boundary retained. The prior four nongrowing edges then have exact correlated rows and K13; a genuine preceding M18 growing column makes current M4/13 with matched carries. These are SAME-word implications; no actual196 occurrence or global exclusion is asserted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.SevenFourInverseProfiles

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

private theorem narrow_first_seven_bounds
    (f a fn fb : Nat) (_hFB : fb≤1)
    (_hLow : 10*fn≤f ∧ f≤10*fn+9)
    (_hMap : a+10*fn=f+7+fb) : 7≤a ∧ a≤17 := by
  omega

private theorem narrow_second_eight_lower
    (a e an ab abn : Nat) (_hA : 7≤a ∧ a≤17)
    (_hAB : ab≤1) (_hABN : abn≤1)
    (_hLow : 10*an≤a ∧ a≤10*an+9)
    (_hBack : 10*ab≤a+abn ∧ a+abn≤10*ab+9)
    (_hMap : e+10*an=a+8+ab) : 9≤e := by
  have hNextBit : an≤1 := by omega
  omega

private theorem narrow_eleven_nine_inverse
    (e en eb ebn : Nat) (_hE : 9≤e ∧ e≤18)
    (_hEB : eb≤1) (_hEBN : ebn≤1)
    (_hLow : 10*en≤e+1 ∧ e+1≤10*en+9)
    (_hBack : 10*eb≤e+ebn ∧ e+ebn≤10*eb+9)
    (_hMap : 9+10*(en+1)=e+12+eb) :
    e=16 ∧ en=1 ∧ eb=1 := by
  have hNextBit : en≤1 := by omega
  omega

private theorem narrow_eight_sixteen_inverse
    (a an ab abn : Nat) (_hA : 7≤a ∧ a≤17)
    (_hAB : ab≤1) (_hABN : abn≤1)
    (_hLow : 10*an≤a ∧ a≤10*an+9)
    (_hBack : 10*ab≤a+abn ∧ a+abn≤10*ab+9)
    (_hMap : 16+10*an=a+8+ab) :
    (a=8 ∧ an=0 ∧ ab=0) ∨ (a=17 ∧ an=1 ∧ ab=1) := by
  have hNextBit : an≤1 := by omega
  omega

private theorem narrow_seven_first_inverse
    (f a fn fb fbn : Nat) (_hF : f≤18)
    (_hA : a=8 ∨ a=17) (_hFB : fb≤1) (_hFBN : fbn≤1)
    (_hLow : 10*fn≤f ∧ f≤10*fn+9)
    (_hBack : 10*fb≤f+fbn ∧ f+fbn≤10*fb+9)
    (_hMap : a+10*fn=f+7+fb) :
    (f=1 ∧ a=8 ∧ fn=0 ∧ fb=0) ∨
    (f=9 ∧ a=17 ∧ fn=0 ∧ fb=1 ∧ fbn=1) ∨
    (f=10 ∧ a=8 ∧ fn=1 ∧ fb=1) := by
  have hNextBit : fn≤1 := by omega
  omega

private theorem narrow_b_inverse
    (b f bn bbn : Nat) (_hB : b≤18) (_hBBN : bbn≤1)
    (_hF : f=1 ∨ f=9 ∨ f=10)
    (_hLow : 10*bn≤b+1 ∧ b+1≤10*bn+9)
    (_hBack : 10≤b+bbn)
    (_hMap : f+10*(bn+1)=2*b+1+bbn) :
    bn=1 ∧ ((f=1 ∧ b=10 ∧ bbn=0) ∨
      (f=9 ∧ b=14 ∧ bbn=0) ∨ (f=10 ∧ b=14 ∧ bbn=1)) := by
  have hNextBit : bn≤1 := by omega
  omega

private theorem narrow_c_inverse
    (c b cn cbn : Nat) (_hC : c≤18) (_hCBN : cbn≤1)
    (_hB : b=10 ∨ b=14)
    (_hLow : 10*cn≤c+1 ∧ c+1≤10*cn+9)
    (_hBack : 10≤c+cbn)
    (_hMap : b+10*(cn+1)=2*c+1+cbn) :
    cn=1 ∧ cbn=1 ∧ ((b=10 ∧ c=14) ∨ (b=14 ∧ c=16)) := by
  have hNextBit : cn≤1 := by omega
  omega

private theorem narrow_j_inverse
    (j c jn jbn : Nat) (_hJBN : jbn≤1)
    (_hC : c=14 ∨ c=16)
    (_hLow : 10*jn≤j+1 ∧ j+1≤10*jn+9)
    (_hBack : j+jbn≤9)
    (_hMap : c+10*jn=2*j+1+jbn) :
    jn=0 ∧ jbn=1 ∧ ((c=14 ∧ j=6) ∨ (c=16 ∧ j=7)) := by
  have hNextBit : jn≤1 := by omega
  omega

private theorem narrow_k_inverse
    (k j kn kbn : Nat) (_hK : k≤18) (_hKBN : kbn≤1)
    (_hJ : j=6 ∨ j=7)
    (_hLow : 10*kn≤k ∧ k≤10*kn+9)
    (_hBack : 10≤k+kbn)
    (_hMap : j+10*(kn+1)=2*k+kbn) :
    k=13 ∧ kn=1 ∧ ((j=6 ∧ kbn=0) ∨ (j=7 ∧ kbn=1)) := by
  have hNextBit : kn≤1 := by omega
  omega

private theorem narrow_cjk_ten
    (b c j kb : Nat) (_hB : b=10)
    (_hC : (b=10 ∧ c=14) ∨ (b=14 ∧ c=16))
    (_hJ : (c=14 ∧ j=6) ∨ (c=16 ∧ j=7))
    (_hK : (j=6 ∧ kb=0) ∨ (j=7 ∧ kb=1)) :
    c=14 ∧ j=6 ∧ kb=0 := by
  omega

private theorem narrow_cjk_fourteen
    (b c j kb : Nat) (_hB : b=14)
    (_hC : (b=10 ∧ c=14) ∨ (b=14 ∧ c=16))
    (_hJ : (c=14 ∧ j=6) ∨ (c=16 ∧ j=7))
    (_hK : (j=6 ∧ kb=0) ∨ (j=7 ∧ kb=1)) :
    c=16 ∧ j=7 ∧ kb=1 := by
  omega

private theorem narrow_m_eighteen_thirteen
    (m mn mb mbn : Nat) (_hM : m≤18)
    (_hMB : mb≤1) (_hMBN : mbn≤1)
    (_hLow : 10*mn≤m+1 ∧ m+1≤10*mn+9)
    (_hBack : 10*mb≤m+mbn ∧ m+mbn≤10*mb+9)
    (_hMap : 13+10*(mn+1)=m+19+mb) :
    (m=4 ∧ mn=0 ∧ mb=0) ∨ (m=13 ∧ mn=1 ∧ mb=1) := by
  have hNextBit : mn≤1 := by omega
  omega

theorem three_growing_seven_nine_inverse
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a) (he : Admissible (N+2) e)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1) (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i) (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrev : f (i-1)=7 ∧ a (i-1)=8 ∧ e (i-1)=11)
    (hLow : carry f i=0 ∧ carry a i=0 ∧ carry e i=1)
    (hBackPrev : backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=0 ∧
      backCarry e (N+2) (i-1)=1)
    (hD : d i=9) :
    e i=16 ∧ carry e (i+1)=1 ∧ backCarry e (N+2) i=1 ∧
    ((a i=8 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0) ∨
      (a i=17 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1)) ∧
    ((f i=1 ∧ a i=8 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
      (f i=9 ∧ a i=17 ∧ carry f (i+1)=0 ∧ backCarry f N i=1 ∧ backCarry f N (i+1)=1) ∨
      (f i=10 ∧ a i=8 ∧ carry f (i+1)=1 ∧ backCarry f N i=1)) := by
  have hAi : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)
  have hEi : i<N+2 := Nat.lt_trans hAi (Nat.lt_succ_self (N+1))
  have hFC := column_constraints f N i hf hi
  have hAC := column_constraints a (N+1) i ha hAi
  have hEC := column_constraints e (N+2) i he hEi
  have hFM := growing_balance f N i hf hi0 hi hFG
  rw [hFA] at hFM
  have hAM := growing_balance a (N+1) i ha hi0 hAi hAG
  rw [hAE] at hAM
  have hEM := growing_balance e (N+2) i he hi0 hEi hEG
  rw [hED] at hEM
  have hFL : 10*carry f (i+1)≤f i ∧ f i≤10*carry f (i+1)+9 := by
    simpa only [hLow.1,Nat.add_zero] using
      And.intro hFC.2.2.2.2.2.1 hFC.2.2.2.2.2.2.1
  have hAL : 10*carry a (i+1)≤a i ∧ a i≤10*carry a (i+1)+9 := by
    simpa only [hLow.2.1,Nat.add_zero] using
      And.intro hAC.2.2.2.2.2.1 hAC.2.2.2.2.2.2.1
  have hEL : 10*carry e (i+1)≤e i+1 ∧ e i+1≤10*carry e (i+1)+9 := by
    simpa only [hLow.2.2] using
      And.intro hEC.2.2.2.2.2.1 hEC.2.2.2.2.2.2.1
  have hFR : a i+10*carry f (i+1)=f i+7+backCarry f N i := by
    simpa only [hPrev.1,hLow.1,hBackPrev.1,Nat.add_zero] using hFM
  have hAR : e i+10*carry a (i+1)=a i+8+backCarry a (N+1) i := by
    simpa only [hPrev.2.1,hLow.2.1,hBackPrev.2.1,Nat.add_zero] using hAM
  have hER : 9+10*(carry e (i+1)+1)=e i+12+backCarry e (N+2) i := by
    simpa only [hD,hPrev.2.2,hLow.2.2,hBackPrev.2.2] using hEM
  have hABound := narrow_first_seven_bounds (f i) (a i) (carry f (i+1))
    (backCarry f N i) hFC.2.2.2.1 hFL hFR
  have hELower := narrow_second_eight_lower (a i) (e i) (carry a (i+1))
    (backCarry a (N+1) i) (backCarry a (N+1) (i+1)) hABound
    hAC.2.2.2.1 hAC.2.2.2.2.1 hAL
    (And.intro hAC.2.2.2.2.2.2.2.1 hAC.2.2.2.2.2.2.2.2) hAR
  have hEN := narrow_eleven_nine_inverse (e i) (carry e (i+1))
    (backCarry e (N+2) i) (backCarry e (N+2) (i+1)) ⟨hELower,hEC.1⟩
    hEC.2.2.2.1 hEC.2.2.2.2.1 hEL
    (And.intro hEC.2.2.2.2.2.2.2.1 hEC.2.2.2.2.2.2.2.2) hER
  have hAN := narrow_eight_sixteen_inverse (a i) (carry a (i+1))
    (backCarry a (N+1) i) (backCarry a (N+1) (i+1)) hABound
    hAC.2.2.2.1 hAC.2.2.2.2.1 hAL
    (And.intro hAC.2.2.2.2.2.2.2.1 hAC.2.2.2.2.2.2.2.2)
    (by simpa only [hEN.1] using hAR)
  have hFN := narrow_seven_first_inverse (f i) (a i) (carry f (i+1))
    (backCarry f N i) (backCarry f N (i+1)) hFC.1
    (Or.elim hAN (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    hFC.2.2.2.1 hFC.2.2.2.2.1 hFL
    (And.intro hFC.2.2.2.2.2.2.2.1 hFC.2.2.2.2.2.2.2.2) hFR
  exact ⟨hEN.1,hEN.2.1,hEN.2.2,hAN,hFN⟩

theorem four_nongrowing_seven_inverse
    (k j c b f : Nat → Nat) (N i : Nat)
    (hk : Admissible N k) (hj : Admissible N j)
    (hc : Admissible N c) (hb : Admissible N b)
    (hi : i<N)
    (hKNG : carry k N=0) (hJNG : carry j N=0)
    (hCNG : carry c N=0) (hBNG : carry b N=0)
    (hKJ : nextColumns k N i=j i) (hJC : nextColumns j N i=c i)
    (hCB : nextColumns c N i=b i) (hBF : nextColumns b N i=f i)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=1)
    (hBack : backCarry k N i=1 ∧ backCarry j N i=0 ∧
      backCarry c N i=1 ∧ backCarry b N i=1)
    (hF : f i=1 ∨ f i=9 ∨ f i=10) :
    k i=13 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧
    carry c (i+1)=1 ∧ carry b (i+1)=1 ∧
    backCarry j N (i+1)=1 ∧ backCarry c N (i+1)=1 ∧
    ((f i=1 ∧ j i=6 ∧ c i=14 ∧ b i=10 ∧
        backCarry k N (i+1)=0 ∧ backCarry b N (i+1)=0) ∨
     (f i=9 ∧ j i=7 ∧ c i=16 ∧ b i=14 ∧
        backCarry k N (i+1)=1 ∧ backCarry b N (i+1)=0) ∨
     (f i=10 ∧ j i=7 ∧ c i=16 ∧ b i=14 ∧
        backCarry k N (i+1)=1 ∧ backCarry b N (i+1)=1)) := by
  have hKC := column_constraints k N i hk hi
  have hJCol := column_constraints j N i hj hi
  have hCC := column_constraints c N i hc hi
  have hBC := column_constraints b N i hb hi
  have hKM := nongrowing_balance k N i hk hi hKNG
  rw [hKJ] at hKM
  have hJM := nongrowing_balance j N i hj hi hJNG
  rw [hJC] at hJM
  have hCM := nongrowing_balance c N i hc hi hCNG
  rw [hCB] at hCM
  have hBM := nongrowing_balance b N i hb hi hBNG
  rw [hBF] at hBM
  have hB := narrow_b_inverse (b i) (f i) (carry b (i+1))
    (backCarry b N (i+1)) hBC.1 hBC.2.2.2.2.1 hF
    (by simpa only [hLow.2.2.2] using
      And.intro hBC.2.2.2.2.2.1 hBC.2.2.2.2.2.2.1)
    (by simpa only [hBack.2.2.2] using hBC.2.2.2.2.2.2.2.1)
    (by simpa only [hLow.2.2.2,hBack.2.2.2] using hBM)
  have hBChoices : b i=10 ∨ b i=14 := by
    rcases hB.2 with h | h | h
    · exact Or.inl h.2.1
    · exact Or.inr h.2.1
    · exact Or.inr h.2.1
  have hC := narrow_c_inverse (c i) (b i) (carry c (i+1))
    (backCarry c N (i+1)) hCC.1 hCC.2.2.2.2.1 hBChoices
    (by simpa only [hLow.2.2.1] using
      And.intro hCC.2.2.2.2.2.1 hCC.2.2.2.2.2.2.1)
    (by simpa only [hBack.2.2.1] using hCC.2.2.2.2.2.2.2.1)
    (by simpa only [hLow.2.2.1,hBack.2.2.1] using hCM)
  have hCChoices : c i=14 ∨ c i=16 :=
    Or.elim hC.2.2 (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have hJ := narrow_j_inverse (j i) (c i) (carry j (i+1))
    (backCarry j N (i+1)) hJCol.2.2.2.2.1 hCChoices
    (by simpa only [hLow.2.1] using
      And.intro hJCol.2.2.2.2.2.1 hJCol.2.2.2.2.2.2.1)
    (by simpa only [hBack.2.1,Nat.mul_zero,Nat.zero_add] using hJCol.2.2.2.2.2.2.2.2)
    (by simpa only [hLow.2.1,hBack.2.1,Nat.add_zero] using hJM)
  have hJChoices : j i=6 ∨ j i=7 :=
    Or.elim hJ.2.2 (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have hK := narrow_k_inverse (k i) (j i) (carry k (i+1))
    (backCarry k N (i+1)) hKC.1 hKC.2.2.2.2.1 hJChoices
    (by simpa only [hLow.1,Nat.add_zero] using
      And.intro hKC.2.2.2.2.2.1 hKC.2.2.2.2.2.2.1)
    (by simpa only [hBack.1] using hKC.2.2.2.2.2.2.2.1)
    (by simpa only [hLow.1,hBack.1,Nat.add_zero] using hKM)
  refine ⟨hK.1,hK.2.1,hJ.1,hC.1,hB.1,hJ.2.1,hC.2.1,?_⟩
  rcases hB.2 with hOne | hNine | hTen
  · have hT := narrow_cjk_ten (b i) (c i) (j i) (backCarry k N (i+1))
      hOne.2.1 hC.2.2 hJ.2.2 hK.2.2
    exact Or.inl ⟨hOne.1,hT.2.1,hT.1,hOne.2.1,hT.2.2,hOne.2.2⟩
  · have hT := narrow_cjk_fourteen (b i) (c i) (j i) (backCarry k N (i+1))
      hNine.2.1 hC.2.2 hJ.2.2 hK.2.2
    exact Or.inr (Or.inl ⟨hNine.1,hT.2.1,hT.1,hNine.2.1,hT.2.2,hNine.2.2⟩)
  · have hT := narrow_cjk_fourteen (b i) (c i) (j i) (backCarry k N (i+1))
      hTen.2.1 hC.2.2 hJ.2.2 hK.2.2
    exact Or.inr (Or.inr ⟨hTen.1,hT.2.1,hT.1,hTen.2.1,hT.2.2,hTen.2.2⟩)

theorem eighteen_thirteen_matched_predecessor
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hi0 : 0<i) (hi : i<N)
    (hMG : carry m N=1) (hMK : nextColumns m N i=k i)
    (hMPrev : m (i-1)=18) (hMLow : carry m i=1)
    (hMBackPrev : backCarry m N (i-1)=1) (hK : k i=13) :
    (m i=4 ∧ carry m (i+1)=0 ∧ backCarry m N i=0) ∨
    (m i=13 ∧ carry m (i+1)=1 ∧ backCarry m N i=1) := by
  have hMC := column_constraints m N i hm hi
  have hMM := growing_balance m N i hm hi0 hi hMG
  rw [hMK] at hMM
  apply narrow_m_eighteen_thirteen (m i) (carry m (i+1))
    (backCarry m N i) (backCarry m N (i+1))
    hMC.1 hMC.2.2.2.1 hMC.2.2.2.2.1
  · simpa only [hMLow] using
      And.intro hMC.2.2.2.2.2.1 hMC.2.2.2.2.2.2.1
  · exact And.intro hMC.2.2.2.2.2.2.2.1 hMC.2.2.2.2.2.2.2.2
  · simpa only [hK,hMPrev,hMLow,hMBackPrev] using hMM

#print axioms three_growing_seven_nine_inverse
#print axioms four_nongrowing_seven_inverse
#print axioms eighteen_thirteen_matched_predecessor
end P196.Direct196Nongrowth.SevenFourInverseProfiles
