import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Same-index four-nongrowing continuation for lower0110/reflected1001. The nine and ten coefficient implications retain exact ports. The eleven implication keeps its outgoing K-reflected-zero condition explicitly on the conclusion side; its J/C/B following reflected bits remain free. No actual196 realization, guard or global exclusion is claimed. Five private helpers are literal reviewed240 copies. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.SevenFourNextOlderProfiles

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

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

private theorem zero_back_c_nine
    (c b cn cb : Nat)
    (_hC : c=9) (_hCB : cb≤1) (_hBack : c+cb≤9)
    (_hLo : 10*cn≤c+1) (_hHi : c+1≤10*cn+9)
    (_hEq : b+10*cn=2*c+1+cb) :
    cn=1 ∧ cb=0 ∧ b=9 := by
  omega

private theorem one_back_b_nine
    (b f bn bb : Nat)
    (_hB : b=9) (_hBB : bb≤1) (_hBack : 10≤b+bb)
    (_hLo : 10*bn≤b) (_hHi : b≤10*bn+9)
    (_hEq : f+10*(bn+1)=2*b+bb) :
    bn=0 ∧ bb=1 ∧ f=9 := by
  omega

private theorem medium_one_back_emission
    (x y n b : Nat)
    (hX : 10≤x ∧ x≤14)
    (_hLo : 10*n≤x) (_hHi : x≤10*n+9)
    (_hEq : y+10*(n+1)=2*x+b) :
    n=1 ∧ y+20=2*x+b := by
  have hn : n=1 := by omega
  exact ⟨hn,by omega⟩

private theorem small_zero_back_emission
    (x y n b : Nat)
    (_hX : x≤8) (_hLo : 10*n≤x+1)
    (_hEq : y+10*n=2*x+1+b) :
    n=0 ∧ y=2*x+1+b := by
  have hn : n=0 := by omega
  exact ⟨hn,by omega⟩

private theorem ten_chain_forces_four
    (j c b jb cb bb : Nat)
    (_hJ : j≤1) (_hJB : jb≤1) (_hCB : cb≤1) (_hBB : bb≤1)
    (_hC : c=2*j+1+jb) (_hB : b=2*c+1+cb)
    (_hReflectedB : 10≤b+bb) :
    j=1 ∧ c=4 ∧ jb=1 ∧ b=9+cb := by
  have hCUpper : c≤4 := by omega
  have hBLower : 9≤b := by omega
  have hCLower : 4≤c := by omega
  have hCFour : c=4 := by omega
  have hJOne : j=1 := by omega
  have hJBOne : jb=1 := by omega
  exact ⟨hJOne,hCFour,hJBOne,by omega⟩

theorem four_nongrowing_nine_ten_eleven_profiles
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
    (hBack : backCarry k N i=1 ∧ backCarry j N i=0 ∧
      backCarry c N i=0 ∧ backCarry b N i=1) :
    (k i=9 →
      j i=9 ∧ c i=9 ∧ b i=9 ∧ f i=9 ∧
      carry k (i+1)=0 ∧ carry j (i+1)=1 ∧
      carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
      backCarry k N (i+1)=1 ∧ backCarry j N (i+1)=0 ∧
      backCarry c N (i+1)=0 ∧ backCarry b N (i+1)=1) ∧
    (k i=10 →
      j i=1 ∧ c i=4 ∧
      carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧
      backCarry k N (i+1)=1 ∧ backCarry j N (i+1)=1 ∧
      ((b i=9 ∧ f i=9 ∧ carry b (i+1)=0 ∧
          backCarry c N (i+1)=0 ∧ backCarry b N (i+1)=1) ∨
       (b i=10 ∧ carry b (i+1)=1 ∧ backCarry c N (i+1)=1 ∧
          f i=backCarry b N (i+1)))) ∧
    (k i=11 → backCarry k N (i+1)=0 →
      j i=2 ∧ c i=5+backCarry j N (i+1) ∧
      b i=11+2*backCarry j N (i+1)+backCarry c N (i+1) ∧
      f i=2+4*backCarry j N (i+1)+2*backCarry c N (i+1)+backCarry b N (i+1) ∧
      carry k (i+1)=1 ∧ carry j (i+1)=0 ∧
      carry c (i+1)=0 ∧ carry b (i+1)=1 ∧
      backCarry k N (i+1)=0 ∧ 2≤f i ∧ f i≤9) := by
  rcases hLow with ⟨hKL,hJL,hCL,hBL⟩
  rcases hBack with ⟨hKB,hJB,hCBk,hBB⟩
  have hKCol := column_constraints k N i hk hi
  have hJCol := column_constraints j N i hj hi
  have hCCol := column_constraints c N i hc hi
  have hBCol := column_constraints b N i hb hi
  have hKBn := hKCol.2.2.2.2.1
  have hJBn := hJCol.2.2.2.2.1
  have hCBn := hCCol.2.2.2.2.1
  have hBBn := hBCol.2.2.2.2.1
  have eK := nongrowing_balance k N i hk hi hKNG
  have eJ := nongrowing_balance j N i hj hi hJNG
  have eC := nongrowing_balance c N i hc hi hCNG
  have eB := nongrowing_balance b N i hb hi hBNG
  rw [hKJ,hKL,hKB] at eK
  rw [hJC,hJL,hJB] at eJ
  rw [hCB,hCL,hCBk] at eC
  rw [hBF,hBL,hBB] at eB
  have kLo : 10*carry k (i+1)≤k i := by
    simpa only [hKL,Nat.add_zero] using hKCol.2.2.2.2.2.1
  have kHi : k i≤10*carry k (i+1)+9 := by
    simpa only [hKL,Nat.add_zero] using hKCol.2.2.2.2.2.2.1
  have kBack : 10≤k i+backCarry k N (i+1) := by
    simpa only [hKB,Nat.mul_one] using hKCol.2.2.2.2.2.2.2.1
  have eK' : j i+10*(carry k (i+1)+1)=2*k i+backCarry k N (i+1) := by
    simpa only [Nat.add_zero] using eK
  have jLo : 10*carry j (i+1)≤j i+1 := by
    simpa only [hJL] using hJCol.2.2.2.2.2.1
  have jHi : j i+1≤10*carry j (i+1)+9 := by
    simpa only [hJL] using hJCol.2.2.2.2.2.2.1
  have jBack : j i+backCarry j N (i+1)≤9 := by
    simpa only [hJB,Nat.mul_zero,Nat.zero_add] using hJCol.2.2.2.2.2.2.2.2
  have eJ' : c i+10*carry j (i+1)=2*j i+1+backCarry j N (i+1) := by
    simpa only [Nat.add_zero] using eJ
  have cLo : 10*carry c (i+1)≤c i+1 := by
    simpa only [hCL] using hCCol.2.2.2.2.2.1
  have cHi : c i+1≤10*carry c (i+1)+9 := by
    simpa only [hCL] using hCCol.2.2.2.2.2.2.1
  have cBack : c i+backCarry c N (i+1)≤9 := by
    simpa only [hCBk,Nat.mul_zero,Nat.zero_add] using hCCol.2.2.2.2.2.2.2.2
  have eC' : b i+10*carry c (i+1)=2*c i+1+backCarry c N (i+1) := by
    simpa only [Nat.add_zero] using eC
  have bLo : 10*carry b (i+1)≤b i := by
    simpa only [hBL,Nat.add_zero] using hBCol.2.2.2.2.2.1
  have bHi : b i≤10*carry b (i+1)+9 := by
    simpa only [hBL,Nat.add_zero] using hBCol.2.2.2.2.2.2.1
  have bBack : 10≤b i+backCarry b N (i+1) := by
    simpa only [hBB,Nat.mul_one] using hBCol.2.2.2.2.2.2.2.1
  have eB' : f i+10*(carry b (i+1)+1)=2*b i+backCarry b N (i+1) := by
    simpa only [Nat.add_zero] using eB
  refine ⟨?_,?_,?_⟩
  · intro hNine
    have hKRow := one_back_b_nine
      (k i) (j i) (carry k (i+1)) (backCarry k N (i+1))
      hNine hKBn kBack kLo kHi eK'
    have hJRow := zero_back_c_nine
      (j i) (c i) (carry j (i+1)) (backCarry j N (i+1))
      hKRow.2.2 hJBn jBack jLo jHi eJ'
    have hCRow := zero_back_c_nine
      (c i) (b i) (carry c (i+1)) (backCarry c N (i+1))
      hJRow.2.2 hCBn cBack cLo cHi eC'
    have hBRow := one_back_b_nine
      (b i) (f i) (carry b (i+1)) (backCarry b N (i+1))
      hCRow.2.2 hBBn bBack bLo bHi eB'
    exact ⟨hKRow.2.2,hJRow.2.2,hCRow.2.2,hBRow.2.2,
      hKRow.1,hJRow.1,hCRow.1,hBRow.1,
      hKRow.2.1,hJRow.2.1,hCRow.2.1,hBRow.2.1⟩
  · intro hTen
    have hKRange : 10≤k i ∧ k i≤14 := by omega
    have hKRow := medium_one_back_emission
      (k i) (j i) (carry k (i+1)) (backCarry k N (i+1))
      hKRange kLo kHi eK'
    have hKEq := hKRow.2
    have hJBackEq : j i=backCarry k N (i+1) := by omega
    have hJBound : j i≤1 := by omega
    have hJRow := small_zero_back_emission
      (j i) (c i) (carry j (i+1)) (backCarry j N (i+1))
      (by omega) jLo eJ'
    have hCEq := hJRow.2
    have hCBound : c i≤4 := by omega
    have hCRow := small_zero_back_emission
      (c i) (b i) (carry c (i+1)) (backCarry c N (i+1))
      (by omega) cLo eC'
    have hBEq := hCRow.2
    obtain ⟨hJOne,hCFour,hJBOne,hBFormula⟩ := ten_chain_forces_four
      (j i) (c i) (b i) (backCarry j N (i+1))
      (backCarry c N (i+1)) (backCarry b N (i+1))
      hJBound hJBn hCBn hBBn hCEq hBEq bBack
    have hKBOne : backCarry k N (i+1)=1 := by omega
    refine ⟨hJOne,hCFour,hKRow.1,hJRow.1,hCRow.1,hKBOne,hJBOne,?_⟩
    have hCBits : backCarry c N (i+1)=0 ∨ backCarry c N (i+1)=1 := by omega
    rcases hCBits with hCZero | hCOne
    · have hBNine : b i=9 := by omega
      have hBRow := one_back_b_nine
        (b i) (f i) (carry b (i+1)) (backCarry b N (i+1))
        hBNine hBBn bBack bLo bHi eB'
      exact Or.inl ⟨hBNine,hBRow.2.2,hBRow.1,hCZero,hBRow.2.1⟩
    · have hBTen : b i=10 := by omega
      have hBRange : 10≤b i ∧ b i≤14 := by omega
      have hBRow := medium_one_back_emission
        (b i) (f i) (carry b (i+1)) (backCarry b N (i+1))
        hBRange bLo bHi eB'
      have hBOutput := hBRow.2
      have hF : f i=backCarry b N (i+1) := by omega
      exact Or.inr ⟨hBTen,hBRow.1,hCOne,hF⟩
  · intro hEleven hKZero
    have hKRange : 10≤k i ∧ k i≤14 := by omega
    have hKRow := medium_one_back_emission
      (k i) (j i) (carry k (i+1)) (backCarry k N (i+1))
      hKRange kLo kHi eK'
    have hKEq := hKRow.2
    have hJTwo : j i=2 := by omega
    have hJRow := small_zero_back_emission
      (j i) (c i) (carry j (i+1)) (backCarry j N (i+1))
      (by omega) jLo eJ'
    have hCEq := hJRow.2
    have hCFormula : c i=5+backCarry j N (i+1) := by omega
    have hCBound : c i≤6 := by omega
    have hCRow := small_zero_back_emission
      (c i) (b i) (carry c (i+1)) (backCarry c N (i+1))
      (by omega) cLo eC'
    have hBEq := hCRow.2
    have hBFormula : b i=11+2*backCarry j N (i+1)+backCarry c N (i+1) := by omega
    have hBRange : 10≤b i ∧ b i≤14 := by omega
    have hBRow := medium_one_back_emission
      (b i) (f i) (carry b (i+1)) (backCarry b N (i+1))
      hBRange bLo bHi eB'
    have hFEq := hBRow.2
    have hFFormula :
        f i=2+4*backCarry j N (i+1)+2*backCarry c N (i+1)+backCarry b N (i+1) := by omega
    have hFLower : 2≤f i := by omega
    have hFUpper : f i≤9 := by omega
    exact ⟨hJTwo,hCFormula,hBFormula,hFFormula,
      hKRow.1,hJRow.1,hCRow.1,hBRow.1,hKZero,hFLower,hFUpper⟩

#print axioms four_nongrowing_nine_ten_eleven_profiles
end P196.Direct196Nongrowth.SevenFourNextOlderProfiles
