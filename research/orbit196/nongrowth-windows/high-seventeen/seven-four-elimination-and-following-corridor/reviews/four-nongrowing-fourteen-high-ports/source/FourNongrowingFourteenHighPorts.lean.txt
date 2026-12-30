import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. A SAME four-nongrowing-column implication used in the seven/four continuation. K<=14, lowerKJCB1011 and current reflectedKJC111 force K14/J9/C9/B0, outgoing lower1010/reflectedKJC011, current reflectedB0 and F1/2 with its correlated outgoing reflectedB. No palindrome guard or actual196 occurrence is assumed or claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.FourNongrowingFourteenHighPorts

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

private theorem narrow_k_fourteen_high
    (k j kn kb jb : Nat)
    (_hK : k≤14) (_hKB : kb≤1) (_hJB : jb≤1)
    (_hLo : 10*kn≤k+1) (_hHi : k+1≤10*kn+9)
    (_hBackK : 10≤k+kb) (_hBackJ : 10≤j+jb)
    (_hEq : j+10*(kn+1)=2*k+1+kb) :
    k=14 ∧ kn=1 ∧ ((j=9 ∧ kb=0) ∨ (j=10 ∧ kb=1)) := by
  omega

private theorem narrow_j_high_nine
    (j c jn jb cb : Nat)
    (_hJ : j=9 ∨ j=10) (_hJB : jb≤1) (_hCB : cb≤1)
    (_hLo : 10*jn≤j) (_hHi : j≤10*jn+9)
    (_hBackJ : 10≤j+jb) (_hBackC : 10≤c+cb)
    (_hEq : c+10*(jn+1)=2*j+jb) :
    j=9 ∧ jn=0 ∧ jb=1 ∧ c=9 := by
  omega

private theorem narrow_c_nine_zero
    (c b cn cb : Nat)
    (_hC : c=9) (_hCB : cb≤1)
    (_hLo : 10*cn≤c+1) (_hHi : c+1≤10*cn+9)
    (_hBackC : 10≤c+cb)
    (_hEq : b+10*(cn+1)=2*c+1+cb) :
    cn=1 ∧ cb=1 ∧ b=0 := by
  omega

private theorem narrow_b_zero_output
    (b f bn bb bbn : Nat)
    (_hB : b=0) (_hBB : bb≤1) (_hBBN : bbn≤1)
    (_hLo : 10*bn≤b+1) (_hHi : b+1≤10*bn+9)
    (_hBackB : 10*bb≤b+bbn)
    (_hEq : f+10*(bn+bb)=2*b+1+bbn) :
    bn=0 ∧ bb=0 ∧ ((f=1 ∧ bbn=0) ∨ (f=2 ∧ bbn=1)) := by
  omega

private theorem narrow_j_nine_kback_zero
    (j kb : Nat) (_hJ : j=9)
    (_hChoice : (j=9 ∧ kb=0) ∨ (j=10 ∧ kb=1)) :
    kb=0 := by
  omega

theorem four_nongrowing_fourteen_high_ports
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
    (hLow : carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=1)
    (hBack : backCarry k N i=1 ∧ backCarry j N i=1 ∧ backCarry c N i=1)
    (hK : k i≤14) :
    k i=14 ∧ j i=9 ∧ c i=9 ∧ b i=0 ∧
    carry k (i+1)=1 ∧ carry j (i+1)=0 ∧
    carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    backCarry k N (i+1)=0 ∧ backCarry j N (i+1)=1 ∧
    backCarry c N (i+1)=1 ∧ backCarry b N i=0 ∧
    ((f i=1 ∧ backCarry b N (i+1)=0) ∨
     (f i=2 ∧ backCarry b N (i+1)=1)) := by
  rcases hLow with ⟨hKL,hJL,hCL,hBL⟩
  rcases hBack with ⟨hKB,hJB,hCBk⟩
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
  rw [hBF,hBL] at eB
  have kLo : 10*carry k (i+1)≤k i+1 := by
    simpa only [hKL] using hKCol.2.2.2.2.2.1
  have kHi : k i+1≤10*carry k (i+1)+9 := by
    simpa only [hKL] using hKCol.2.2.2.2.2.2.1
  have kBack : 10≤k i+backCarry k N (i+1) := by
    simpa only [hKB, Nat.mul_one] using hKCol.2.2.2.2.2.2.2.1
  have jBack : 10≤j i+backCarry j N (i+1) := by
    simpa only [hJB, Nat.mul_one] using hJCol.2.2.2.2.2.2.2.1
  have cBack : 10≤c i+backCarry c N (i+1) := by
    simpa only [hCBk, Nat.mul_one] using hCCol.2.2.2.2.2.2.2.1
  have kRow := narrow_k_fourteen_high
    (k i) (j i) (carry k (i+1)) (backCarry k N (i+1)) (backCarry j N (i+1))
    hK hKCol.2.2.2.2.1 hJCol.2.2.2.2.1 kLo kHi kBack jBack eK
  have jChoice : j i=9 ∨ j i=10 := by
    rcases kRow.2.2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have jLo : 10*carry j (i+1)≤j i := by
    simpa only [hJL, Nat.add_zero] using hJCol.2.2.2.2.2.1
  have jHi : j i≤10*carry j (i+1)+9 := by
    simpa only [hJL, Nat.add_zero] using hJCol.2.2.2.2.2.2.1
  have eJ' : c i+10*(carry j (i+1)+1)=2*j i+backCarry j N (i+1) := by
    simpa only [Nat.add_zero] using eJ
  have jRow := narrow_j_high_nine
    (j i) (c i) (carry j (i+1)) (backCarry j N (i+1)) (backCarry c N (i+1))
    jChoice hJCol.2.2.2.2.1 hCCol.2.2.2.2.1 jLo jHi jBack cBack eJ'
  have cLo : 10*carry c (i+1)≤c i+1 := by
    simpa only [hCL] using hCCol.2.2.2.2.2.1
  have cHi : c i+1≤10*carry c (i+1)+9 := by
    simpa only [hCL] using hCCol.2.2.2.2.2.2.1
  have cRow := narrow_c_nine_zero
    (c i) (b i) (carry c (i+1)) (backCarry c N (i+1))
    jRow.2.2.2 hCCol.2.2.2.2.1 cLo cHi cBack eC
  have bLo : 10*carry b (i+1)≤b i+1 := by
    simpa only [hBL] using hBCol.2.2.2.2.2.1
  have bHi : b i+1≤10*carry b (i+1)+9 := by
    simpa only [hBL] using hBCol.2.2.2.2.2.2.1
  have bRow := narrow_b_zero_output
    (b i) (f i) (carry b (i+1)) (backCarry b N i) (backCarry b N (i+1))
    cRow.2.2 hBCol.2.2.2.1 hBCol.2.2.2.2.1
    bLo bHi hBCol.2.2.2.2.2.2.2.1 eB
  have kBackZero := narrow_j_nine_kback_zero
    (j i) (backCarry k N (i+1)) jRow.1 kRow.2.2
  exact ⟨kRow.1,jRow.1,jRow.2.2.2,cRow.2.2,kRow.2.1,jRow.2.1,
    cRow.1,bRow.1,kBackZero,jRow.2.2.1,cRow.2.1,bRow.2.1,bRow.2.2⟩

#print axioms four_nongrowing_fourteen_high_ports
end P196.Direct196Nongrowth.FourNongrowingFourteenHighPorts
